import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
Exact shifted signed Gaussian curvature. Unlike a Jensen lower bound, this
evaluates the actual signed integral, even for displacement beyond one
standard deviation. The proof uses the pinned Gaussian transform and two
integrations by parts in the integration variable; no interchange of a
parameter derivative with an integral is required.
-/

open MeasureTheory Set
open scoped BigOperators

namespace Swarm.BBFM7.ExactShiftedGaussianIntegral

noncomputable section

private def g (d x : ℝ) : ℝ := Real.exp (-d * x^2)
private def cm (d b : ℝ) (r : ℕ) (x : ℝ) : ℝ := x^r * g d x * Real.cos (b*x)
private def sm (d b : ℝ) (r : ℕ) (x : ℝ) : ℝ := x^r * g d x * Real.sin (b*x)

private theorem g_moment_integrable {d : ℝ} (hd : 0 < d) (r : ℕ) :
    Integrable (fun x : ℝ => x^r * g d x) := by
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hr : (-1 : ℝ) < (r : ℝ) := by linarith only [hr0]
  simpa only [Real.rpow_natCast, g] using integrable_rpow_mul_exp_neg_mul_sq hd hr

private theorem cm_integrable {d : ℝ} (hd : 0 < d) (b : ℝ) (r : ℕ) :
    Integrable (cm d b r) := by
  apply (g_moment_integrable hd r).mono
  · unfold cm g
    fun_prop
  · apply ae_of_all
    intro x
    unfold cm
    rw [norm_mul, Real.norm_eq_abs (Real.cos (b*x))]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (b*x))
        (norm_nonneg (x^r * g d x))

private theorem sm_integrable {d : ℝ} (hd : 0 < d) (b : ℝ) (r : ℕ) :
    Integrable (sm d b r) := by
  apply (g_moment_integrable hd r).mono
  · unfold sm g
    fun_prop
  · apply ae_of_all
    intro x
    unfold sm
    rw [norm_mul, Real.norm_eq_abs (Real.sin (b*x))]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (b*x))
        (norm_nonneg (x^r * g d x))

private theorem g_deriv (d x : ℝ) :
    HasDerivAt (g d) (-(2*d)*x*g d x) x := by
  unfold g
  have h := (((hasDerivAt_id x).pow 2).const_mul (-d)).exp
  convert h using 1
  all_goals ring

private theorem sin_deriv (b x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (b*t)) (b*Real.cos (b*x)) x := by
  have h := ((hasDerivAt_id x).const_mul b).sin
  convert h using 1
  all_goals ring

private theorem cos_deriv (b x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (b*t)) (-b*Real.sin (b*x)) x := by
  have h := ((hasDerivAt_id x).const_mul b).cos
  convert h using 1
  all_goals ring

/-- The real part of the pinned full-line Gaussian Fourier transform. -/
theorem cosine_transform {d : ℝ} (hd : 0 < d) (b : ℝ) :
    (∫ x : ℝ, g d x * Real.cos (b*x)) =
      Real.sqrt (Real.pi/d) * Real.exp (-b^2/(4*d)) := by
  let f : ℝ → ℂ := fun x => Complex.exp (Complex.I * (b:ℂ) * (x:ℂ)) *
    Complex.exp (-(d:ℂ) * (x:ℂ)^2)
  have hdC : 0 < (d:ℂ).re := by simpa using hd
  have hf : Integrable f := by
    have hi := integrable_cexp_quadratic (b := (d:ℂ)) hdC (Complex.I*(b:ℂ)) 0
    apply hi.congr
    apply ae_of_all
    intro x
    dsimp [f]
    rw [← Complex.exp_add, add_zero, add_comm]
  have hF : (∫ x : ℝ, f x) =
      ((Real.pi:ℂ)/(d:ℂ))^(1/2:ℂ) *
        Complex.exp (-(b:ℂ)^2/(4*(d:ℂ))) := fourierIntegral_gaussian hdC (b:ℂ)
  have hpow : ((Real.pi:ℂ)/(d:ℂ))^(1/2:ℂ) = (Real.sqrt (Real.pi/d):ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi/d)]
    push_cast
  have harg : -(b:ℂ)^2/(4*(d:ℂ)) = ((-b^2/(4*d):ℝ):ℂ) := by push_cast
  have hreal (x : ℝ) : (f x).re = g d x * Real.cos (b*x) := by
    dsimp [f]
    rw [← Complex.exp_add, Complex.exp_re]
    simp [g, pow_two, Complex.mul_re, Complex.mul_im]
  have hre := integral_re hf
  change (∫ x : ℝ, (f x).re) = (∫ x : ℝ, f x).re at hre
  simp_rw [hreal] at hre
  rw [hre, hF, hpow, harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Two exact integration-by-parts identities, with integrability of both
primitive and derivative establishing vanishing boundary terms. -/
private theorem signed_moment_relations {d : ℝ} (hd : 0 < d) (b : ℝ) :
    b*(∫ x : ℝ, cm d b 0 x) - 2*d*(∫ x : ℝ, sm d b 1 x) = 0 ∧
    (∫ x : ℝ, cm d b 0 x) - 2*d*(∫ x : ℝ, cm d b 2 x) -
        b*(∫ x : ℝ, sm d b 1 x) = 0 := by
  have hc0 := cm_integrable hd b 0
  have hc1 := cm_integrable hd b 1
  have hc2 := cm_integrable hd b 2
  have hs0 := sm_integrable hd b 0
  have hs1 := sm_integrable hd b 1
  constructor
  · have hder (x : ℝ) :
        HasDerivAt (sm d b 0) (b*cm d b 0 x-2*d*sm d b 1 x) x := by
      have h := (g_deriv d x).mul (sin_deriv b x)
      convert h using 1
      · ext t
        simp [sm]
      · simp only [cm, sm, pow_zero, pow_one, one_mul]
        ring
    have h := integral_eq_zero_of_hasDerivAt_of_integrable hder
      ((hc0.const_mul b).sub (hs1.const_mul (2*d))) hs0
    rw [integral_sub (hc0.const_mul b) (hs1.const_mul (2*d)),
      integral_const_mul, integral_const_mul] at h
    exact h
  · have hder (x : ℝ) :
        HasDerivAt (cm d b 1)
          (cm d b 0 x-2*d*cm d b 2 x-b*sm d b 1 x) x := by
      have h := ((hasDerivAt_id x).mul (g_deriv d x)).mul (cos_deriv b x)
      convert h using 1
      · ext t
        simp [cm]
      · simp only [cm, sm, pow_zero, pow_one, one_mul]
        ring
    have h := integral_eq_zero_of_hasDerivAt_of_integrable hder
      ((hc0.sub (hc2.const_mul (2*d))).sub (hs1.const_mul b)) hc1
    rw [integral_sub (hc0.sub (hc2.const_mul (2*d))) (hs1.const_mul b),
      integral_sub hc0 (hc2.const_mul (2*d)), integral_const_mul, integral_const_mul] at h
    exact h

/-- Whole-line second signed moment; no absolute value or phase clipping. -/
theorem full_curvature {d : ℝ} (hd : 0 < d) (b : ℝ) :
    (∫ x : ℝ, x^2 * Real.exp (-d*x^2) * Real.cos (b*x)) =
      Real.sqrt (Real.pi/d) * (1/(2*d)-b^2/(4*d^2)) * Real.exp (-b^2/(4*d)) := by
  obtain ⟨h1,h2⟩ := signed_moment_relations hd b
  let C := ∫ x : ℝ, cm d b 0 x
  let S := ∫ x : ℝ, sm d b 1 x
  let T := ∫ x : ℝ, cm d b 2 x
  change b*C-2*d*S=0 at h1
  change C-2*d*T-b*S=0 at h2
  have hn : 2*d ≠ 0 := by positivity
  have hS : S = b*C/(2*d) := (eq_div_iff hn).2 (by linarith only [h1])
  have hT : T = (C-b*S)/(2*d) := (eq_div_iff hn).2 (by linarith only [h2])
  have hC : C = Real.sqrt (Real.pi/d) * Real.exp (-b^2/(4*d)) := by
    simpa [C, cm] using cosine_transform hd b
  change T = _
  rw [hT,hS,hC]
  field_simp [hd.ne']
  ring

/-- Exact signed half-line second Gaussian moment. -/
theorem halfline_curvature {d : ℝ} (hd : 0 < d) (b : ℝ) :
    (∫ x : ℝ in Ioi 0, x^2*Real.exp (-d*x^2)*Real.cos (b*x)) =
      Real.sqrt (Real.pi/d)/2 * (1/(2*d)-b^2/(4*d^2)) * Real.exp (-b^2/(4*d)) := by
  let f := cm d b 2
  have hf : Integrable f := cm_integrable hd b 2
  have heven (x : ℝ) : f (-x) = f x := by
    simp [f, cm, g, mul_neg, Real.cos_neg, neg_sq]
  have hhalf : (∫ x : ℝ in Iic 0, f x) = ∫ x : ℝ in Ioi 0, f x := by
    calc
      _ = ∫ x : ℝ in Ioi 0, f (-x) := by
        simpa using (integral_comp_neg_Ioi 0 f).symm
      _ = _ := setIntegral_congr_fun measurableSet_Ioi fun x _ => heven x
  have hfull := integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hf
  rw [compl_Ioi, hhalf] at hfull
  have hvalue : (∫ x : ℝ, f x) =
      Real.sqrt (Real.pi/d) * (1/(2*d)-b^2/(4*d^2)) * Real.exp (-b^2/(4*d)) :=
    full_curvature hd b
  rw [hvalue] at hfull
  change (∫ x : ℝ in Ioi 0, f x) = _
  linarith only [hfull]

/-- Exact integral in the relative variance convention of #344. -/
theorem shifted_curvature {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ in Ioi 0, x^2 * Real.exp (-(a/2)*x^2) * Real.cos (b*x)) =
      Real.sqrt (Real.pi/(a/2))/(2*a) * (1-b^2/a) * Real.exp (-b^2/(2*a)) := by
  rw [halfline_curvature (show 0 < a/2 by positivity) b]
  have he : -b^2/(4*(a/2)) = -b^2/(2*a) := by
    congr 1
    ring
  rw [he]
  field_simp [ha.ne']
  ring

/-- Equivalent normalized form: r = 1/sqrt(a). This is precisely the
quantity compared with the joint affine/quadratic polynomial in #344. -/
theorem shifted_curvature_normalized {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ in Ioi 0, x^2 * Real.exp (-(a/2)*x^2) * Real.cos (b*x)) =
      Real.sqrt (Real.pi/2) * (1/Real.sqrt a)^3 *
        (1-b^2/a) * Real.exp (-b^2/(2*a)) := by
  rw [shifted_curvature ha b]
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsq : (Real.sqrt a)^2 = a := Real.sq_sqrt ha.le
  have hsqrt : Real.sqrt (Real.pi/(a/2)) * Real.sqrt a =
      2 * Real.sqrt (Real.pi/2) := by
    have hL : (Real.sqrt (Real.pi/(a/2)) * Real.sqrt a)^2 = 2*Real.pi := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.pi/(a/2)), hsq]
      field_simp [ha.ne']
      ring
    have hR : (2 * Real.sqrt (Real.pi/2))^2 = 2*Real.pi := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.pi/2)]
      ring
    have hL0 : 0 ≤ Real.sqrt (Real.pi/(a/2)) * Real.sqrt a := by positivity
    have hR0 : 0 ≤ 2 * Real.sqrt (Real.pi/2) := by positivity
    have heq := congrArg Real.sqrt (hL.trans hR.symm)
    simpa only [Real.sqrt_sq hL0, Real.sqrt_sq hR0] using heq
  have hfactor : Real.sqrt (Real.pi/(a/2))/(2*a) =
      Real.sqrt (Real.pi/2) * (1/Real.sqrt a)^3 := by
    field_simp [ha.ne', hs.ne']
    calc
      _ = (Real.sqrt (Real.pi/(a/2)) * Real.sqrt a) * (Real.sqrt a)^2 := by ring
      _ = (Real.sqrt (Real.pi/(a/2)) * Real.sqrt a) * a := by rw [hsq]
      _ = _ := by rw [hsqrt]; ring
  rw [hfactor]

/-- Exact integration of a finite mixture. The weights and both path
coordinates may be arbitrary and correlated; no independence is used. -/
theorem mixture_exact {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) :
    (∫ x : ℝ in Ioi 0, ∑ i ∈ s, w i *
      (x^2 * Real.exp (-(a i/2)*x^2) * Real.cos (b i*x))) =
      Real.sqrt (Real.pi/2) * ∑ i ∈ s, w i *
        ((1/Real.sqrt (a i))^3 * (1-(b i)^2/(a i)) *
          Real.exp (-(b i)^2/(2*a i))) := by
  have hi (i : ι) (his : i ∈ s) : IntegrableOn
      (fun x : ℝ => w i * (x^2 * Real.exp (-(a i/2)*x^2) * Real.cos (b i*x))) (Ioi 0) :=
    ((cm_integrable (d := a i/2) (by linarith only [ha i his]) (b i) 2).const_mul (w i)).integrableOn
  rw [integral_finsetSum s hi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i his
  rw [integral_const_mul, shifted_curvature_normalized (ha i his)]
  ring

end

end Swarm.BBFM7.ExactShiftedGaussianIntegral
