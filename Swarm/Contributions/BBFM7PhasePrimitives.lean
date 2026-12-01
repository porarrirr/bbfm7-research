import BBFM.Binary.Results
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Exact analytic primitives for the modulus-reweighted phase certificate (#160).
The parameter z is the actual exp(-t), not a numerical approximation.
Global phase clipping and fine modulus estimates complement concurrent #217. -/

namespace Swarm.BBFM7.PhasePrimitives

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

open Set

noncomputable def probability (z : ℝ) : ℝ := z / (1 + z)
noncomputable def variance (z : ℝ) : ℝ := probability z * (1 - probability z)
noncomputable def angle (z x : ℝ) : ℝ :=
  Real.arctan (z * Real.sin x / (1 + z * Real.cos x))
noncomputable def alpha (z x : ℝ) : ℝ := probability z * x - angle z x

private theorem denominator_pos (z x : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) :
    0 < 1 + z * Real.cos x := by
  have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x) hz
  linarith

theorem probability_bounds (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ probability z ∧ probability z ≤ 1/2 := by
  unfold probability
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < 1 + z)).2
    linarith

theorem variance_bounds (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ variance z ∧ variance z ≤ 1/4 := by
  obtain ⟨hp, hp1⟩ := probability_bounds z hz hz1
  unfold variance
  constructor
  · exact mul_nonneg hp (by linarith)
  · nlinarith [sq_nonneg (probability z - 1/2)]

theorem hasDerivAt_angle (z x : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) :
    HasDerivAt (angle z)
      (z * (Real.cos x + z) / (1 + 2*z*Real.cos x + z^2)) x := by
  have ha := denominator_pos z x hz hz1
  have hcircle := Real.sin_sq_add_cos_sq x
  have hden : 1 + 2*z*Real.cos x + z^2 =
      (1 + z*Real.cos x)^2 + (z*Real.sin x)^2 := by
    linear_combination -z^2 * hcircle
  have hd : 0 < 1 + 2*z*Real.cos x + z^2 := by
    rw [hden]
    positivity
  have hn : HasDerivAt (fun y : ℝ => z * Real.sin y) (z * Real.cos x) x :=
    (Real.hasDerivAt_sin x).const_mul z
  have hm : HasDerivAt (fun y : ℝ => 1 + z * Real.cos y)
      (z * (-Real.sin x)) x :=
    ((Real.hasDerivAt_cos x).const_mul z).const_add 1
  have hraw : HasDerivAt (angle z)
      (1 / (1 + (z*Real.sin x/(1+z*Real.cos x))^2) *
        ((z*Real.cos x*(1+z*Real.cos x) - z*Real.sin x*(z*(-Real.sin x))) /
          (1+z*Real.cos x)^2)) x := by
    exact (hn.div hm ha.ne').arctan
  apply hraw.congr_deriv
  have hnum : z*Real.cos x*(1+z*Real.cos x) -
      z*Real.sin x*(z*(-Real.sin x)) = z*(Real.cos x+z) := by
    linear_combination z^2 * hcircle
  have hratio : 1 + (z*Real.sin x/(1+z*Real.cos x))^2 =
      (1+2*z*Real.cos x+z^2)/(1+z*Real.cos x)^2 := by
    rw [hden]
    field_simp [ha.ne'] <;> ring
  rw [hnum, hratio]
  field_simp [ha.ne', hd.ne'] <;> ring

theorem hasDerivAt_alpha (z x : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) :
    HasDerivAt (alpha z)
      (variance z * (1 - 2 * probability z) * (1 - Real.cos x) /
        (1 - 2 * variance z * (1 - Real.cos x))) x := by
  have hzp : 0 < 1 + z := by positivity
  have h := hasDerivAt_angle z x hz hz1
  have hden : 0 < 1 + 2*z*Real.cos x + z^2 := by
    have hh := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x)
      (show 0 ≤ 2*z by positivity)
    nlinarith only [hh, pow_pos (show 0 < 1-z by linarith) 2]
  have hvar : variance z = z / (1+z)^2 := by
    unfold variance probability
    field_simp [hzp.ne'] <;> ring
  have heq : 1 - 2 * variance z * (1 - Real.cos x) =
      (1+2*z*Real.cos x+z^2)/(1+z)^2 := by
    rw [hvar]
    field_simp
    <;> ring
  have hraw : HasDerivAt (alpha z)
      (probability z - z*(Real.cos x+z)/(1+2*z*Real.cos x+z^2)) x := by
    rw [show (probability z - z*(Real.cos x+z)/(1+2*z*Real.cos x+z^2)) =
      probability z * 1 - z*(Real.cos x+z)/(1+2*z*Real.cos x+z^2) by ring]
    exact ((hasDerivAt_id x).const_mul (probability z)).sub h
  apply hraw.congr_deriv
  rw [heq, hvar]
  unfold probability
  have hD : (1:ℝ) + z*Real.cos x*2 + z^2 ≠ 0 := by
    have : (1:ℝ) + z*Real.cos x*2 + z^2 = 1 + 2*z*Real.cos x + z^2 := by ring
    rw [this]
    exact hden.ne'
  field_simp [hzp.ne', hD]
  ring

private theorem derivative_payment (f df : ℝ → ℝ) (X : ℝ) (hX : 0 ≤ X)
    (hd : ∀ y, HasDerivAt f (df y) y)
    (hs : ∀ y, 0 ≤ y → y ≤ X → 0 ≤ df y) : f 0 ≤ f X := by
  have hm : MonotoneOn f (Icc 0 X) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 X)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hy' : y ∈ Icc 0 X := interior_subset hy
        rw [(hd y).deriv]
        exact hs y hy'.1 hy'.2)
  exact hm ⟨le_rfl, hX⟩ ⟨hX, le_rfl⟩ hX

/-- The positive-part clip of alpha in the interval program is valid even
outside its Taylor interval. -/
theorem alpha_nonnegative (z x : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (hx : 0 ≤ x) : 0 ≤ alpha z x := by
  obtain ⟨hv, hv1⟩ := variance_bounds z hz hz1
  obtain ⟨_, hp1⟩ := probability_bounds z hz hz1
  have h := derivative_payment (alpha z) _ x hx
    (fun y => hasDerivAt_alpha z y hz hz1) (fun y _ _ => by
      have hcos : 0 ≤ 1-Real.cos y := sub_nonneg.mpr (Real.cos_le_one y)
      have hden : 0 ≤ 1-2*variance z*(1-Real.cos y) := by
        have hh := mul_le_mul hv1 (show 1-Real.cos y ≤ 2 by linarith [Real.neg_one_le_cos y])
          hcos (by norm_num : (0:ℝ) ≤ 1/4)
        linarith
      exact div_nonneg (mul_nonneg (mul_nonneg hv (by linarith)) hcos) hden)
  simpa [alpha, angle] using h

/-- Sound small-angle logarithmic primitive. -/
theorem log_one_sub_lower (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1/2) :
    -2*u ≤ Real.log (1-u) := by
  have hp : 0 < 1-u := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hp
  have hle : (1-u)⁻¹ ≤ 1+2*u := by
    rw [← one_div]
    apply (div_le_iff₀ hp).2
    nlinarith only [mul_nonneg hu (show 0 ≤ 1-2*u by linarith)]
  linarith

theorem fine_log_bound (v x : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1/4)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/1024) :
    -x^2 ≤ Real.log (1-4*v*Real.sin (x/2)^2) ∧
    -x^2 ≤ Real.log (1-4*v*Real.sin x^2)/2 := by
  have hxx : x^2 ≤ (1/1024 : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1/1024+x by linarith)]
  have h₁ : 4*v*Real.sin (x/2)^2 ≤ x^2/4 := by
    have hmul := mul_le_mul_of_nonneg_right (show 4*v ≤ 1 by linarith) (sq_nonneg (Real.sin (x/2)))
    nlinarith only [hmul, Real.sin_sq_le_sq (x := x/2)]
  have h₂ : 4*v*Real.sin x^2 ≤ x^2 := by
    have hmul := mul_le_mul_of_nonneg_right (show 4*v ≤ 1 by linarith) (sq_nonneg (Real.sin x))
    nlinarith only [hmul, Real.sin_sq_le_sq (x := x)]
  have ha := log_one_sub_lower (4*v*Real.sin (x/2)^2) (by positivity) (by linarith)
  have hb := log_one_sub_lower (4*v*Real.sin x^2) (by positivity) (by linarith)
  constructor <;> linarith [sq_nonneg x]

noncomputable def modulusSq (z x : ℝ) : ℝ :=
  1-4*variance z*Real.sin (x/2)^2

theorem actual_modulusSq (z x : ℝ) :
    (1-probability z+probability z*Real.cos x)^2+
      (probability z*Real.sin x)^2 = modulusSq z x := by
  have hcos : Real.cos x = 1-2*Real.sin (x/2)^2 := by
    calc
      _ = Real.cos (x/2+x/2) := congrArg Real.cos (by ring)
      _ = _ := by
        rw [Real.cos_add]
        nlinarith only [Real.sin_sq_add_cos_sq (x/2)]
  unfold modulusSq variance
  linear_combination (probability z)^2 * Real.sin_sq_add_cos_sq x +
    2*probability z*(1-probability z)*hcos

theorem modulusSq_pos (z x : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) :
    0 < modulusSq z x := by
  have hp : 0 ≤ probability z := (probability_bounds z hz hz1).1
  have hp1 : probability z < 1/2 := by
    unfold probability
    apply (div_lt_iff₀ (by positivity : 0 < 1+z)).2
    linarith
  have hre : 0 < 1-probability z+probability z*Real.cos x := by
    have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x) hp
    linarith
  rw [← actual_modulusSq]
  exact add_pos_of_pos_of_nonneg (pow_pos hre 2) (sq_nonneg _)

noncomputable def realRatio (z : ℝ) : ℝ := 1-2*variance z

noncomputable def complexRatio (z x : ℝ) : ℝ :=
  realRatio z * Real.sqrt (modulusSq (z^2) (2*x)) / modulusSq z x

/-- Uniform fine real and modulus-reweighted transition ratios, with the
actual algebraic modulus, not an interval-computed premise. -/
theorem fine_ratios (z x : ℝ) (hzlo : 31/32 ≤ z) (hz1 : z < 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/1024) :
    realRatio z ≤ 51/100 ∧ complexRatio z x ≤ 51/100 := by
  have hz : 0 ≤ z := by linarith
  have hzp : 0 < 1+z := by positivity
  obtain ⟨hv, hv1⟩ := variance_bounds z hz hz1
  have hratio : realRatio z = 1/2+(1-z)^2/(2*(1+z)^2) := by
    unfold realRatio variance probability
    field_simp [hzp.ne']
    ring
  have hsmall : (1-z)^2 ≤ (1/32 : ℝ)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1/32-(1-z) by linarith)
      (show 0 ≤ 1/32+(1-z) by linarith)]
  have hfrac : (1-z)^2/(2*(1+z)^2) ≤ 1/2048 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(1+z)^2)).2
    nlinarith only [hsmall, sq_nonneg z, hz]
  have hr : realRatio z ≤ 501/1000 := by rw [hratio]; linarith
  have hr0 : 0 ≤ realRatio z := by unfold realRatio; linarith
  have hxx : x^2 ≤ (1/1024 : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1/1024+x by linarith)]
  have hs : 4*variance z*Real.sin (x/2)^2 ≤ x^2/4 := by
    have hmul := mul_le_mul_of_nonneg_right (show 4*variance z ≤ 1 by linarith)
      (sq_nonneg (Real.sin (x/2)))
    nlinarith only [hmul, Real.sin_sq_le_sq (x := x/2)]
  have hm : 999/1000 ≤ modulusSq z x := by
    unfold modulusSq
    linarith
  have hm0 : 0 < modulusSq z x := by linarith
  have hz2 : z^2 < 1 := by
    nlinarith only [mul_pos (show 0 < 1-z by linarith) hzp]
  have hv2 := (variance_bounds (z^2) (sq_nonneg z) hz2).1
  have hm2 : modulusSq (z^2) (2*x) ≤ 1 := by
    unfold modulusSq
    have hh : 0 ≤ 4*variance (z^2)*Real.sin (2*x/2)^2 :=
      mul_nonneg (mul_nonneg (by norm_num) hv2) (sq_nonneg _)
    linarith
  have hsqrt : Real.sqrt (modulusSq (z^2) (2*x)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hm2
  constructor
  · linarith
  · unfold complexRatio
    apply (div_le_iff₀ hm0).2
    have hprod := mul_le_mul_of_nonneg_left hsqrt hr0
    linarith

theorem actual_fine_ratios (t x : ℝ) (ht : 0 < t) (ht1 : t ≤ 1/8192)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/1024) :
    realRatio (Real.exp (-t)) ≤ 51/100 ∧
    complexRatio (Real.exp (-t)) x ≤ 51/100 := by
  apply fine_ratios
  · linarith [Real.add_one_le_exp (-t)]
  · simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr ht)
  · exact hx
  · exact hx1

end Swarm.BBFM7.PhasePrimitives
