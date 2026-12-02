import BBFM.Binary.Results
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

open MeasureTheory Set

namespace Swarm.BBFM7.IntegratedGaussian

noncomputable section

def moment (d : ℝ) (r : ℕ) : ℝ :=
  ∫ x : ℝ in Ioi 0, x ^ r * Real.exp (-d * x ^ 2)

def curvature (a b x : ℝ) : ℝ :=
  x ^ 2 * Real.exp (-(a / 2) * x ^ 2) * Real.cos (b * x)

theorem moment_integrable {d : ℝ} (hd : 0 < d) (r : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ r * Real.exp (-d * x ^ 2)) (Ioi 0) := by
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have h : (-1 : ℝ) < (r : ℝ) := by linarith only [hr]
  simpa only [Real.rpow_natCast] using integrableOn_rpow_mul_exp_neg_mul_sq hd h

/-- Exact substitution t = x²; the Gamma integral evaluates all moments. -/
theorem moment_gamma {d : ℝ} (hd : 0 < d) (r : ℕ) :
    moment d r = (1 / d) ^ (((r : ℝ) + 1) / 2) *
      Real.Gamma (((r : ℝ) + 1) / 2) / 2 := by
  let c : ℝ := ((r : ℝ) + 1) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have h := integral_comp_rpow_Ioi_of_pos
    (g := fun t : ℝ => t ^ (c - 1) * Real.exp (-(d * t)))
    (p := (2 : ℝ)) (by norm_num)
  have he : (∫ x : ℝ in Ioi 0,
      (2 * x ^ ((2 : ℝ) - 1)) •
        ((x ^ (2 : ℝ)) ^ (c - 1) * Real.exp (-(d * x ^ (2 : ℝ))))) =
      2 * moment d r := by
    rw [moment, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : 0 < x := hx
    have hc' : 2 * (c - 1) = (r : ℝ) - 1 := by dsimp [c]; ring
    have hp : x ^ (r : ℝ) = x * x ^ ((r : ℝ) - 1) := by
      calc
        x ^ (r : ℝ) = x ^ (1 + ((r : ℝ) - 1)) := by congr 1; ring
        _ = x * x ^ ((r : ℝ) - 1) := by rw [Real.rpow_add hx', Real.rpow_one]
    rw [smul_eq_mul, ← Real.rpow_mul hx'.le, hc', Real.rpow_two,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast x r, hp]
    ring
  rw [he, Real.integral_rpow_mul_exp_neg_mul_Ioi hc hd] at h
  change moment d r = (1 / d) ^ c * Real.Gamma c / 2
  linarith only [h]

theorem moment_step {d : ℝ} (hd : 0 < d) (r : ℕ) :
    moment d (r + 2) = ((r : ℝ) + 1) / (2 * d) * moment d r := by
  rw [moment_gamma hd (r+2), moment_gamma hd r]
  push_cast
  have h : ((r : ℝ) + 2 + 1) / 2 = ((r : ℝ) + 1) / 2 + 1 := by ring
  rw [h, Real.rpow_add (by positivity : 0 < (1 : ℝ) / d), Real.rpow_one,
    Real.Gamma_add_one (by positivity : ((r : ℝ) + 1) / 2 ≠ 0)]
  field_simp [hd.ne']

theorem moment_zero (d : ℝ) :
    moment d 0 = Real.sqrt (Real.pi / d) / 2 := by
  simpa [moment] using integral_gaussian_Ioi d

theorem moment_two {a : ℝ} (ha : 0 < a) :
    moment (a/2) 2 = Real.sqrt (Real.pi / (a/2)) / (2*a) := by
  have h := moment_step (d := a/2) (by positivity) 0
  rw [moment_zero] at h
  norm_num at h
  rw [h]
  field_simp [ha.ne']

theorem moment_four {a : ℝ} (ha : 0 < a) :
    moment (a/2) 4 = 3 * Real.sqrt (Real.pi / (a/2)) / (2*a^2) := by
  have h := moment_step (d := a/2) (by positivity) 2
  norm_num at h
  rw [h, moment_two ha]
  field_simp [ha.ne']

theorem curvature_integrable {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (curvature a b) (Ioi 0) := by
  apply Integrable.mono' (moment_integrable (d := a/2) (by positivity) 2)
  · unfold curvature
    fun_prop
  · apply ae_of_all
    intro x
    unfold curvature
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ x ^ 2 * Real.exp (-(a / 2) * x ^ 2))]
    have h := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (b*x))
      (show 0 ≤ x ^ 2 * Real.exp (-(a / 2) * x ^ 2) by positivity)
    simpa only [mul_one] using h

/-- A deterministic lower bound on the signed integrand. The variance and
phase averages may be correlated; the same path weights occur throughout. -/
theorem pointwise_budget {ι : Type*} (s : Finset ι)
    (w a b : ι → ℝ) (amin A B x : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (ha : ∀ i ∈ s, amin ≤ a i)
    (hA : ∑ i ∈ s, w i * a i ≤ A)
    (hB : ∑ i ∈ s, w i * (b i)^2 ≤ B) :
    x^2 * Real.exp (-(A/2)*x^2) -
      B/2 * (x^4 * Real.exp (-(amin/2)*x^2)) ≤
      ∑ i ∈ s, w i * curvature (a i) (b i) x := by
  have hj := convexOn_exp.map_sum_le (t := s) (w := w)
    (p := fun i => -(a i / 2) * x^2) hw hs
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  have he : (∑ i ∈ s, w i * (-(a i/2)*x^2)) =
      -(∑ i ∈ s, w i * a i)/2*x^2 := by
    calc
      _ = ∑ i ∈ s, (w i * a i) * (-x^2/2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [← Finset.sum_mul]; ring
  rw [he] at hj
  have harg : -(A/2)*x^2 ≤ -(∑ i ∈ s, w i*a i)/2*x^2 := by
    have hm := mul_le_mul_of_nonneg_right hA (sq_nonneg x)
    nlinarith only [hm]
  have hexp := (Real.exp_le_exp.mpr harg).trans hj
  have hsum : (∑ i ∈ s, w i *
      (x^2 * Real.exp (-(a i/2)*x^2) -
        (b i)^2/2 * (x^4 * Real.exp (-(amin/2)*x^2)))) =
      x^2 * (∑ i ∈ s, w i * Real.exp (-(a i/2)*x^2)) -
      (∑ i ∈ s, w i * (b i)^2)/2 *
        (x^4 * Real.exp (-(amin/2)*x^2)) := by
    calc
      _ = ∑ i ∈ s, (x^2 * (w i * Real.exp (-(a i/2)*x^2)) -
          (w i * (b i)^2) * (x^4 * Real.exp (-(amin/2)*x^2)/2)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
  calc
    _ ≤ x^2 * (∑ i ∈ s, w i * Real.exp (-(a i/2)*x^2)) -
        (∑ i ∈ s, w i * (b i)^2)/2 *
          (x^4 * Real.exp (-(amin/2)*x^2)) := by
      apply sub_le_sub
      · exact mul_le_mul_of_nonneg_left hexp (sq_nonneg x)
      · exact mul_le_mul_of_nonneg_right (by linarith only [hB])
          (by positivity)
    _ = _ := hsum.symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      have hp : Real.exp (-(a i/2)*x^2) ≤ Real.exp (-(amin/2)*x^2) := by
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_right (ha i hi) (sq_nonneg x)
        nlinarith only [hm]
      calc
        _ ≤ x^2 * Real.exp (-(a i/2)*x^2) -
            (b i)^2/2 * (x^4 * Real.exp (-(a i/2)*x^2)) := by
          apply sub_le_sub_left
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
        _ ≤ curvature (a i) (b i) x := by
          have hc := mul_le_mul_of_nonneg_left
            (Real.one_sub_sq_div_two_le_cos (x := b i * x))
            (show 0 ≤ x^2 * Real.exp (-(a i/2)*x^2) by positivity)
          unfold curvature
          have hexpand :
              x^2 * Real.exp (-(a i/2)*x^2) -
                (b i)^2/2 * (x^4 * Real.exp (-(a i/2)*x^2)) =
              x^2 * Real.exp (-(a i/2)*x^2) * (1-(b i*x)^2/2) := by ring
          rw [hexpand]
          exact hc

/-- The integrated Gaussian curvature bound, with the real integral on the
left of the comparison rather than an assumed Fourier evaluation. -/
theorem mixture_moment_budget {ι : Type*} (s : Finset ι)
    (w a b : ι → ℝ) (amin A B : ℝ)
    (hmin : 0 < amin) (hApos : 0 < A)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (ha : ∀ i ∈ s, amin ≤ a i)
    (hA : ∑ i ∈ s, w i * a i ≤ A)
    (hB : ∑ i ∈ s, w i * (b i)^2 ≤ B) :
    moment (A/2) 2 - B/2 * moment (amin/2) 4 ≤
      ∫ x : ℝ in Ioi 0, ∑ i ∈ s, w i * curvature (a i) (b i) x := by
  have h2 := moment_integrable (d := A/2) (by positivity) 2
  have h4 := moment_integrable (d := amin/2) (by positivity) 4
  have hi : ∀ i ∈ s, IntegrableOn
      (fun x : ℝ => w i * curvature (a i) (b i) x) (Ioi 0) := by
    intro i hi
    exact (curvature_integrable (hmin.trans_le (ha i hi)) (b i)).const_mul (w i)
  have hsum : IntegrableOn
      (fun x : ℝ => ∑ i ∈ s, w i * curvature (a i) (b i) x) (Ioi 0) :=
    integrable_finsetSum s hi
  have h := integral_mono (h2.sub (h4.const_mul (B/2))) hsum
    (fun x => pointwise_budget s w a b amin A B x hw hs ha hA hB)
  simp only [Pi.sub_apply] at h
  rw [integral_sub h2 (h4.const_mul (B/2)), integral_const_mul] at h
  exact h

/-- Exact form of the certificate payment, in terms of square roots. -/
theorem mixture_curvature_budget {ι : Type*} (s : Finset ι)
    (w a b : ι → ℝ) (amin A B : ℝ)
    (hmin : 0 < amin) (hApos : 0 < A)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (ha : ∀ i ∈ s, amin ≤ a i)
    (hA : ∑ i ∈ s, w i * a i ≤ A)
    (hB : ∑ i ∈ s, w i * (b i)^2 ≤ B) :
    Real.sqrt (Real.pi / (A/2)) / (2*A) -
      B/2 * (3 * Real.sqrt (Real.pi / (amin/2)) / (2*amin^2)) ≤
      ∫ x : ℝ in Ioi 0, ∑ i ∈ s, w i * curvature (a i) (b i) x := by
  simpa only [moment_two hApos, moment_four hmin] using
    mixture_moment_budget s w a b amin A B hmin hApos hw hs ha hA hB

end

end Swarm.BBFM7.IntegratedGaussian
