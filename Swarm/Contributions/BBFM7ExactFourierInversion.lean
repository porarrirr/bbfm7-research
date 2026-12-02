import BBFM.Binary.Results
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic

/-! Exact finite Fourier inversion and signed certificate integration.
No asymptotic Fourier inversion, exchange with an infinite sum, or
external numerical evaluation is used in this module. -/

open Polynomial Finset MeasureTheory
open scoped Interval

namespace Swarm.BBFM7.ExactFourier

noncomputable section

def mass (P : ℤ[X]) (z : ℝ) : ℝ :=
  P.eval₂ (Int.castRingHom ℝ) z

def weight (P : ℤ[X]) (z : ℝ) (j : ℕ) : ℝ :=
  (P.coeff j : ℝ) * z ^ j / mass P z

def phase (P : ℤ[X]) (z : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ P.support, weight P z j * Real.cos (((j : ℝ) - (k : ℝ)) * θ)

def curve (P : ℤ[X]) (z : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  2 * (1 - Real.cos θ) * phase P z k θ

/-- The phase is the real part of the *literal* tilted complex evaluation,
not an independently specified probability distribution. -/
theorem phase_eval (P : ℤ[X]) (z θ : ℝ) (k : ℕ) :
    phase P z k θ =
      (((mass P z : ℂ)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) *
        P.eval₂ (Int.castRingHom ℂ)
          ((z : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
  classical
  unfold phase
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_pow, ← Complex.exp_nat_mul]
  have he : Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
      Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) =
      Complex.exp (((((j : ℝ) - (k : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  symm
  calc
    _ = ((weight P z j : ℂ) *
          (Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)))).re := by
      congr 1
      unfold weight
      push_cast
      rw [eq_intCast]
      ring
    _ = _ := by rw [he, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma phase_continuous (P : ℤ[X]) (z : ℝ) (k : ℕ) :
    Continuous (phase P z k) := by
  unfold phase
  fun_prop

lemma curve_continuous (P : ℤ[X]) (z : ℝ) (k : ℕ) :
    Continuous (curve P z k) := by
  unfold curve
  exact (continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul
    (phase_continuous P z k)

lemma weight_nonneg (P : ℤ[X]) (z : ℝ) (hz : 0 < z)
    (hm : 0 < mass P z) (hn : ∀ j, 0 ≤ P.coeff j) (j : ℕ) :
    0 ≤ weight P z j := by
  unfold weight
  exact div_nonneg (mul_nonneg (by exact_mod_cast hn j) (pow_nonneg hz.le _)) hm.le

/-- The real integer-frequency orthogonality on the half circle, including
negative frequencies, is an exact integral. -/
lemma cosine_orthogonal (j k : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos (((j : ℝ) - (k : ℝ)) * θ)) =
      if j = k then Real.pi else 0 := by
  by_cases h : j = k
  · subst j
    simp
  · let d : ℤ := (j : ℤ) - (k : ℤ)
    have hd : d ≠ 0 := by dsimp [d]; omega
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    have he : (d : ℝ) = (j : ℝ) - (k : ℝ) := by simp [d]
    rw [← he, intervalIntegral.integral_comp_mul_left (f := Real.cos) hdR]
    simp [h, smul_eq_mul]

/-- Exact inversion, also valid if k is outside the support. -/
theorem phase_integral (P : ℤ[X]) (z : ℝ) (k : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, phase P z k θ) =
      Real.pi * weight P z k := by
  classical
  unfold phase
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, cosine_orthogonal]
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro j _ hj
      simp [hj]
    · intro hk
      have hzero := Polynomial.notMem_support_iff.mp hk
      simp [weight, hzero]
  · intro j _
    apply Continuous.intervalIntegrable
    fun_prop

/-- The finite second-difference multiplier is exact, including the
first internal coefficient k=1. -/
theorem curve_identity (P : ℤ[X]) (z : ℝ) (k : ℕ) (hk : 1 ≤ k) (θ : ℝ) :
    curve P z k θ =
      2 * phase P z k θ - phase P z (k - 1) θ - phase P z (k + 1) θ := by
  unfold curve phase
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hL : ((j : ℝ) - ((k - 1 : ℕ) : ℝ)) * θ =
      ((j : ℝ) - (k : ℝ)) * θ + θ := by
    rw [Nat.cast_sub hk]
    push_cast
    ring
  have hR : ((j : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ =
      ((j : ℝ) - (k : ℝ)) * θ - θ := by
    push_cast
    ring
  rw [hL, hR, Real.cos_add, Real.cos_sub]
  ring

theorem curve_integral (P : ℤ[X]) (z : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    (∫ θ in (0 : ℝ)..Real.pi, curve P z k θ) =
      Real.pi * (2 * weight P z k - weight P z (k - 1) - weight P z (k + 1)) := by
  simp_rw [curve_identity P z k hk]
  have hleft : IntervalIntegrable (phase P z (k - 1)) volume 0 Real.pi :=
    (phase_continuous P z (k - 1)).intervalIntegrable 0 Real.pi
  have hright : IntervalIntegrable (phase P z (k + 1)) volume 0 Real.pi :=
    (phase_continuous P z (k + 1)).intervalIntegrable 0 Real.pi
  have hm : IntervalIntegrable (fun θ => 2 * phase P z k θ) volume 0 Real.pi :=
    (continuous_const.mul (phase_continuous P z k)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hm.sub hleft) hright,
    intervalIntegral.integral_sub hm hleft, intervalIntegral.integral_const_mul,
    phase_integral, phase_integral, phase_integral]
  ring

/-- The rescaling used by the N=m*lambda certificates introduces exactly
one power of lambda for density and three for curvature. -/
theorem scaled_phase_integral (P : ℤ[X]) (z lam : ℝ) (k : ℕ) (hlam : 0 < lam) :
    lam * (∫ β in (0 : ℝ)..Real.pi / lam, phase P z k (lam * β)) =
      Real.pi * weight P z k := by
  have h := intervalIntegral.mul_integral_comp_mul_left
    (f := phase P z k) (a := 0) (b := Real.pi / lam) lam
  rw [mul_zero, (show lam * (Real.pi / lam) = Real.pi by field_simp [hlam.ne'])] at h
  exact h.trans (phase_integral P z k)

theorem scaled_curve_integral (P : ℤ[X]) (z lam : ℝ) (k : ℕ)
    (hk : 1 ≤ k) (hlam : 0 < lam) :
    lam ^ 3 * (∫ β in (0 : ℝ)..Real.pi / lam, curve P z k (lam * β) / lam ^ 2) =
      Real.pi * (2 * weight P z k - weight P z (k - 1) - weight P z (k + 1)) := by
  have h := intervalIntegral.mul_integral_comp_mul_left
    (f := curve P z k) (a := 0) (b := Real.pi / lam) lam
  rw [mul_zero, (show lam * (Real.pi / lam) = Real.pi by field_simp [hlam.ne'])] at h
  calc
    _ = lam * (∫ β in (0 : ℝ)..Real.pi / lam, curve P z k (lam * β)) := by
      rw [intervalIntegral.integral_div]
      field_simp [hlam.ne']
    _ = _ := h.trans (curve_integral P z k hk)

/-- A signed integrand lower bound must be multiplied by the lower
multiplier endpoint if positive, and the upper endpoint if negative. -/
lemma signed_cell (lo gl gu f g : ℝ) (hf : lo ≤ f)
    (hg : 0 ≤ g) (hgl : gl ≤ g) (hgu : g ≤ gu) :
    (if 0 ≤ lo then lo * gl else lo * gu) ≤ g * f := by
  have hbase := mul_le_mul_of_nonneg_right hf hg
  split_ifs with h
  · have h' := mul_le_mul_of_nonneg_left hgl h
    linarith only [hbase, h']
  · have h' := mul_le_mul_of_nonpos_left hgu (le_of_not_ge h)
    linarith only [hbase, h']

/-- A finite adjacent mesh of continuous functions, with one-sided bounds
holding on entire cells (not merely at the sampled endpoints). -/
theorem mesh_integral_lower (f : ℝ → ℝ) (hf : Continuous f)
    (x L : ℕ → ℝ) (n : ℕ) (hx : ∀ i < n, x i ≤ x (i + 1))
    (hL : ∀ i < n, ∀ t ∈ Set.Icc (x i) (x (i + 1)), L i ≤ f t) :
    (∑ i ∈ range n, (x (i + 1) - x i) * L i) ≤
      ∫ t in x 0..x n, f t := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals
    (fun i _ => hf.intervalIntegrable (μ := volume) (x i) (x (i + 1)))]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h := intervalIntegral.integral_mono_on (hx i hi')
    (continuous_const.intervalIntegrable (μ := volume) (x i) (x (i + 1)))
    (hf.intervalIntegrable (μ := volume) (x i) (x (i + 1))) (hL i hi')
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

theorem mesh_integral_upper (f : ℝ → ℝ) (hf : Continuous f)
    (x U : ℕ → ℝ) (n : ℕ) (hx : ∀ i < n, x i ≤ x (i + 1))
    (hU : ∀ i < n, ∀ t ∈ Set.Icc (x i) (x (i + 1)), f t ≤ U i) :
    (∫ t in x 0..x n, f t) ≤ ∑ i ∈ range n, (x (i + 1) - x i) * U i := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals
    (fun i _ => hf.intervalIntegrable (μ := volume) (x i) (x (i + 1)))]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h := intervalIntegral.integral_mono_on (hx i hi')
    (hf.intervalIntegrable (μ := volume) (x i) (x (i + 1)))
    (continuous_const.intervalIntegrable (μ := volume) (x i) (x (i + 1))) (hU i hi')
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

/-- Mesh and tail estimates concatenate without a sign assumption on f. -/
theorem mesh_tail_lower (f : ℝ → ℝ) (hf : Continuous f)
    (x L : ℕ → ℝ) (n : ℕ) (b T : ℝ)
    (hx : ∀ i < n, x i ≤ x (i + 1))
    (hL : ∀ i < n, ∀ t ∈ Set.Icc (x i) (x (i + 1)), L i ≤ f t)
    (ht : -T ≤ ∫ t in x n..b, f t) :
    (∑ i ∈ range n, (x (i + 1) - x i) * L i) - T ≤
      ∫ t in x 0..b, f t := by
  have h := add_le_add (mesh_integral_lower f hf x L n hx hL) ht
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (x 0) (x n)) (hf.intervalIntegrable (μ := volume) (x n) b)] at h
  simpa [sub_eq_add_neg] using h

/-- The normalized arithmetic curvature pays at least half as much
relative Turan curvature. No positivity of neighboring entries is needed
beyond nonnegativity. -/
lemma weight_margin {l c r M : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hD : 0 ≤ 2*c-l-r)
    (hpay : 2*c ≤ M*(2*c-l-r)) :
    c^2 ≤ M*(c^2-l*r) := by
  have he : c*(2*c-l-r) ≤ 2*(c^2-l*r) := by
    nlinarith only [mul_nonneg hD (add_nonneg hl hr), sq_nonneg (l-r)]
  have h1 := mul_le_mul_of_nonneg_left he hM
  have h2 := mul_le_mul_of_nonneg_right hpay hc
  nlinarith only [h1,h2]

/-- Normalization and exponential tilt cancel *exactly* in the Turan
defect for the original integer coefficients. -/
lemma detilt (P : ℤ[X]) (z M : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hz : 0 < z) (hm : 0 < mass P z)
    (h : weight P z k ^ 2 ≤ M * (weight P z k ^ 2 -
      weight P z (k-1) * weight P z (k+1))) :
    (P.coeff k : ℝ)^2 ≤ M*((P.coeff k : ℝ)^2 -
      (P.coeff (k-1) : ℝ)*(P.coeff (k+1) : ℝ)) := by
  let t := z^(k-1) / mass P z
  have ht : 0 < t := div_pos (pow_pos hz _) hm
  have hpow : z^k = z^(k-1)*z := by
    conv_lhs => rw [show k = k-1+1 by omega, pow_succ]
  have hpow' : z^(k+1) = z^(k-1)*z^2 := by rw [pow_succ, hpow, pow_two]; ring
  have hL : weight P z (k-1) = (P.coeff (k-1) : ℝ)*t := by unfold weight t; ring
  have hC : weight P z k = (P.coeff k : ℝ)*t*z := by
    unfold weight t
    rw [hpow]
    ring
  have hR : weight P z (k+1) = (P.coeff (k+1) : ℝ)*t*z^2 := by
    unfold weight t
    rw [hpow']
    ring
  rw [hL,hC,hR] at h
  have hs : (t*z)^2 * (P.coeff k : ℝ)^2 ≤
      (t*z)^2 * (M*((P.coeff k : ℝ)^2 -
        (P.coeff (k-1) : ℝ)*(P.coeff (k+1) : ℝ))) := by nlinarith only [h]
  exact le_of_mul_le_mul_left hs (pow_pos (mul_pos ht hz) 2)

/-- Direct source-level endpoint for the scaled continuous interval
certificate. For example A=.015/N^(3/2), B=2/sqrt(N), and
M=2^31*m^2 satisfy the payment when N=m*lambda >= 4.
The remaining tasks are the actual path bound and certified A/B values. -/
theorem certificate_margin (P : ℤ[X]) (z lam A B : ℝ) (M k : ℕ)
    (hk : 1 ≤ k) (hz : 0 < z) (hlam : 0 < lam) (hm : 0 < mass P z)
    (hn : ∀ j, 0 ≤ P.coeff j) (hA : 0 ≤ A)
    (hcurv : A ≤ ∫ β in (0 : ℝ)..Real.pi / lam, curve P z k (lam * β) / lam^2)
    (hden : (∫ β in (0 : ℝ)..Real.pi / lam, phase P z k (lam * β)) ≤ B)
    (hbudget : 2*B ≤ (M : ℝ)*lam^2*A) :
    P.coeff k ^ 2 ≤ (M : ℤ) * (P.coeff k ^ 2 -
      P.coeff (k-1) * P.coeff (k+1)) := by
  let c := weight P z k
  let l := weight P z (k-1)
  let r := weight P z (k+1)
  let D := 2*c-l-r
  have hM : 0 ≤ (M : ℝ) := by positivity
  have h1 : lam^3*A ≤ Real.pi*D := by
    have h := mul_le_mul_of_nonneg_left hcurv (pow_nonneg hlam.le 3)
    rwa [scaled_curve_integral P z lam k hk hlam] at h
  have h2 : Real.pi*c ≤ lam*B := by
    have h := mul_le_mul_of_nonneg_left hden hlam.le
    rwa [scaled_phase_integral P z lam k hlam] at h
  have hD : 0 ≤ D := by
    have h := (mul_nonneg (pow_nonneg hlam.le 3) hA).trans h1
    exact (mul_nonneg_iff_of_pos_left Real.pi_pos).mp h
  have h3 := mul_le_mul_of_nonneg_left hbudget hlam.le
  have h4 := mul_le_mul_of_nonneg_left h1 hM
  have h5 : Real.pi*(2*c) ≤ Real.pi*((M : ℝ)*D) := by
    linarith only [(show 2*(Real.pi*c) ≤ 2*(lam*B) by linarith only [h2]),
      (show 2*(lam*B) ≤ (M : ℝ)*(lam^3*A) by nlinarith only [h3]),
      (show (M : ℝ)*(lam^3*A) ≤ Real.pi*((M : ℝ)*D) by nlinarith only [h4])]
  have hpay := le_of_mul_le_mul_left h5 Real.pi_pos
  have hh := weight_margin (weight_nonneg P z hz hm hn (k-1))
    (weight_nonneg P z hz hm hn (k+1)) (weight_nonneg P z hz hm hn k) hM hD hpay
  exact_mod_cast detilt P z (M : ℝ) k hk hz hm hh

/-- The exact constants of #160's completed reduced-threshold interval
sweeps imply the required relative margin with M=100*m^2, for the
whole stated effective count range N=m*lambda >= 4. In particular
there is no implicit floating point comparison of the final margin. -/
theorem phase160_margin (P : ℤ[X]) (z lam : ℝ) (m k : ℕ)
    (hk : 1 ≤ k) (hz : 0 < z) (hlam : 0 < lam) (hm : 0 < mass P z)
    (hn : ∀ j, 0 ≤ P.coeff j) (hN4 : 4 ≤ (m : ℝ)*lam)
    (hcurv : (3 : ℝ)/200 ≤ ((m : ℝ)*lam)*Real.sqrt ((m : ℝ)*lam) *
      (∫ β in (0 : ℝ)..Real.pi / lam, curve P z k (lam*β) / lam^2))
    (hden : Real.sqrt ((m : ℝ)*lam) *
      (∫ β in (0 : ℝ)..Real.pi / lam, phase P z k (lam*β)) ≤ 2) :
    P.coeff k ^ 2 ≤ ((100*m^2 : ℕ) : ℤ) *
      (P.coeff k ^ 2 - P.coeff (k-1) * P.coeff (k+1)) := by
  let N : ℝ := (m : ℝ)*lam
  let S : ℝ := Real.sqrt N
  let A : ℝ := 3/(200*N*S)
  let B : ℝ := 2/S
  have hN : 0 < N := by
    change 4 ≤ N at hN4
    linarith only [hN4]
  have hS : 0 < S := Real.sqrt_pos.2 hN
  have hNS : 0 < 200*N*S := by positivity
  have hA : 0 ≤ A := by positivity
  have hAeq : A*(200*N*S) = 3 := div_mul_cancel₀ _ hNS.ne'
  have hBeq : B*S = 2 := div_mul_cancel₀ _ hS.ne'
  have hcurv' : A ≤ ∫ β in (0 : ℝ)..Real.pi / lam, curve P z k (lam*β) / lam^2 := by
    apply (div_le_iff₀ hNS).2
    change (3 : ℝ)/200 ≤ N*S *
      (∫ β in (0 : ℝ)..Real.pi / lam, curve P z k (lam*β) / lam^2) at hcurv
    nlinarith only [hcurv]
  have hden' : (∫ β in (0 : ℝ)..Real.pi / lam, phase P z k (lam*β)) ≤ B := by
    apply (le_div_iff₀ hS).2
    change S*(∫ β in (0 : ℝ)..Real.pi / lam, phase P z k (lam*β)) ≤ 2 at hden
    linarith only [hden]
  have hM : ((100*m^2 : ℕ) : ℝ)*lam^2 = 100*N^2 := by
    push_cast
    dsimp [N]
    ring
  have hbound : 800*N ≤ 300*N^2 := by
    change 4 ≤ N at hN4
    nlinarith only [mul_nonneg hN.le (sub_nonneg.mpr hN4), hN.le]
  have hbudget : 2*B ≤ ((100*m^2 : ℕ) : ℝ)*lam^2*A := by
    apply le_of_mul_le_mul_right _ hNS
    calc
      2*B*(200*N*S) = (B*S)*(400*N) := by ring
      _ = 800*N := by rw [hBeq]; ring
      _ ≤ 300*N^2 := hbound
      _ = (((100*m^2 : ℕ) : ℝ)*lam^2)*3 := by rw [hM]; ring
      _ = ((100*m^2 : ℕ) : ℝ)*lam^2*A*(200*N*S) := by
        rw [mul_assoc (((100*m^2 : ℕ) : ℝ)*lam^2) A _, hAeq]
  exact certificate_margin P z lam A B (100*m^2) k hk hz hlam hm hn hA hcurv' hden' hbudget

end
end Swarm.BBFM7.ExactFourier
