import BBFM.Binary.Results
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Exact analytic primitives for the modulus-reweighted phase certificate (#160).
The parameter z is the actual exp(-t), not a numerical approximation. -/

namespace Swarm.BBFM7.PhasePrimitives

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
  unfold angle
  convert (hn.div hm ha.ne').arctan using 1
  change z * (Real.cos x + z) / (1 + 2*z*Real.cos x + z^2) =
    1 / (1 + (z*Real.sin x/(1+z*Real.cos x))^2) *
      ((z*Real.cos x*(1+z*Real.cos x) - z*Real.sin x*(z*(-Real.sin x))) /
        (1+z*Real.cos x)^2)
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
  unfold alpha
  convert ((hasDerivAt_id x).const_mul (probability z)).sub h using 1
  rw [heq, hvar]
  unfold probability
  simp only [mul_one]
  field_simp [hzp.ne', hden.ne']
  <;> ring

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

theorem cos_upper_quartic (x : ℝ) (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x^2/2 + x^4/24 := by
  have hd (y : ℝ) :
      HasDerivAt (fun t : ℝ => 1-t^2/2+t^4/24-Real.cos t)
        (-y+y^3/6+Real.sin y) y := by
    convert (((hasDerivAt_const y (1 : ℝ)).sub
      (((hasDerivAt_id y).pow 2).div_const 2)).add
      (((hasDerivAt_id y).pow 4).div_const 24)).sub
      (Real.hasDerivAt_cos y) using 1 <;> ring
  have h := derivative_payment _ _ x hx hd (fun y hy _ => by
    linarith [Real.sin_ge_sub_cube hy])
  norm_num at h
  linarith

theorem arctan_le_argument (x : ℝ) (hx : 0 ≤ x) :
    Real.arctan x ≤ x := by
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ => t - Real.arctan t)
      (1 - 1/(1+y^2)) y :=
    (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
  have h := derivative_payment _ _ x hx hd (fun y _ _ => by
    have hpos : 0 < 1 + y^2 := by positivity
    have hle : 1/(1+y^2) ≤ 1 := (div_le_iff₀ hpos).2 (by nlinarith [sq_nonneg y])
    linarith)
  have hn : 0 ≤ x - Real.arctan x := by simpa using h
  exact sub_nonneg.mp hn

/-- The exact interval primitive in #160: no Taylor remainder is assumed. -/
theorem alpha_enclosure (z X : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (hX : 0 ≤ X) (hX1 : X ≤ 1/2) :
    variance z * (1-2*probability z) * (X^3/6-X^5/120) ≤ alpha z X ∧
    alpha z X ≤ variance z * (1-2*probability z) * X^3 /
      (6*(1-variance z*X^2)) := by
  let v := variance z
  let c := v*(1-2*probability z)
  obtain ⟨hv, hv1⟩ := variance_bounds z hz hz1
  obtain ⟨_, hp1⟩ := probability_bounds z hz hz1
  have hc : 0 ≤ c := mul_nonneg hv (by linarith)
  have hXX : X^2 ≤ 1/4 := by nlinarith [mul_nonneg (show 0 ≤ 1/2+X by linarith) (show 0 ≤ 1/2-X by linarith)]
  have hbase : 0 < 1-v*X^2 := by
    change 0 < 1 - variance z * X^2
    nlinarith only [mul_le_mul_of_nonneg_left hXX hv, hv1]
  have budget (y : ℝ) (hy : 0 ≤ y) (hyX : y ≤ X) :
      0 < 1-2*v*(1-Real.cos y) ∧
      1-v*X^2 ≤ 1-2*v*(1-Real.cos y) ∧
      1-2*v*(1-Real.cos y) ≤ 1 := by
    have hyy : y^2 ≤ X^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hyX) (show 0 ≤ X+y by linarith)]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := y)
    have hle : 2*(1-Real.cos y) ≤ X^2 := by linarith
    have hh := mul_le_mul_of_nonneg_left hle hv
    have hh' := mul_nonneg hv (sub_nonneg.mpr (Real.cos_le_one y))
    have hmid : 1-v*X^2 ≤ 1-2*v*(1-Real.cos y) := by
      change 1-variance z*X^2 ≤ 1-2*variance z*(1-Real.cos y)
      linarith
    exact ⟨lt_of_lt_of_le hbase hmid, hmid, by change 1-2*variance z*(1-Real.cos y) ≤ 1; linarith⟩
  have dl (y : ℝ) :
      HasDerivAt (fun t : ℝ => alpha z t - c*(t^3/6-t^5/120))
        (c*(1-Real.cos y)/(1-2*v*(1-Real.cos y)) - c*(y^2/2-y^4/24)) y := by
    convert (hasDerivAt_alpha z y hz hz1).sub
      (((((hasDerivAt_id y).pow 3).div_const 6).sub
      (((hasDerivAt_id y).pow 5).div_const 120)).const_mul c) using 1
    <;> dsimp [c, v] <;> ring
  have hl := derivative_payment _ _ X hX dl (fun y hy hyX => by
    obtain ⟨hd, _, hd1⟩ := budget y hy hyX
    have hnum : 0 ≤ c*(1-Real.cos y) := mul_nonneg hc (sub_nonneg.mpr (Real.cos_le_one y))
    have hle : c*(1-Real.cos y) ≤ c*(1-Real.cos y)/(1-2*v*(1-Real.cos y)) :=
      (le_div_iff₀ hd).2 (by simpa using mul_le_mul_of_nonneg_left hd1 hnum)
    have hlow := mul_le_mul_of_nonneg_left
      (show y^2/2-y^4/24 ≤ 1-Real.cos y by linarith [cos_upper_quartic y hy]) hc
    linarith)
  have du (y : ℝ) :
      HasDerivAt (fun t : ℝ => c*t^3/(6*(1-v*X^2)) - alpha z t)
        (c*y^2/(2*(1-v*X^2)) - c*(1-Real.cos y)/(1-2*v*(1-Real.cos y))) y := by
    convert (((((hasDerivAt_id y).pow 3).const_mul c).div_const (6*(1-v*X^2))).sub
      (hasDerivAt_alpha z y hz hz1)) using 1
    <;> dsimp [c, v] <;> field_simp [show 1-variance z*X^2 ≠ 0 from hbase.ne'] <;> ring
  have hu := derivative_payment _ _ X hX du (fun y hy hyX => by
    obtain ⟨hd, hd2, _⟩ := budget y hy hyX
    have hle := mul_le_mul_of_nonneg_left
      (show 1-Real.cos y ≤ y^2/2 by linarith [Real.one_sub_sq_div_two_le_cos (x := y)]) hc
    have hn : 0 ≤ c*(y^2/2) := mul_nonneg hc (by positivity)
    have hcalc : c*(1-Real.cos y)/(1-2*v*(1-Real.cos y)) ≤ c*y^2/(2*(1-v*X^2)) := by
      calc
        _ ≤ (c*(y^2/2))/(1-2*v*(1-Real.cos y)) :=
          div_le_div_of_nonneg_right hle hd.le
        _ ≤ (c*(y^2/2))/(1-v*X^2) := div_le_div_of_nonneg_left hn hbase hd2
        _ = _ := by field_simp [hbase.ne'] <;> ring
    linarith)
  have hzero : alpha z 0 = 0 := by simp [alpha, angle]
  simp [hzero] at hl hu
  constructor
  · change c*(X^3/6-X^5/120) ≤ alpha z X
    linarith
  · change alpha z X ≤ c*X^3/(6*(1-v*X^2))
    linarith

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

end Swarm.BBFM7.PhasePrimitives
