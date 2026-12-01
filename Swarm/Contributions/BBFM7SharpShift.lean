import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Swarm.BBFM7.SharpShift

/-- Exact endpoint maximum for the actual dominated displacement. -/
theorem endpoint_square (x z s : ℝ) (hx : 0 ≤ x) (hxz : x ≤ z)
    (_hs : 0 ≤ s) :
    (x-s)^2 ≤ s^2 + max 0 (z*(z-2*s)) := by
  by_cases h : x ≤ 2*s
  · have hp := mul_nonneg hx (sub_nonneg.mpr h)
    have hid : s^2-(x-s)^2 = x*(2*s-x) := by ring
    have hsq : (x-s)^2 ≤ s^2 := by
      rw [← sub_nonneg, hid]
      exact hp
    have hm : 0 ≤ max 0 (z*(z-2*s)) := le_max_left _ _
    exact hsq.trans (le_add_of_nonneg_right hm)
  · have h1 : 0 ≤ x-2*s := sub_nonneg.mpr (lt_of_not_ge h).le
    have h2 : 0 ≤ z := hx.trans hxz
    have hfactor : 0 ≤ x+z-2*s := by
      have hh : 0 ≤ (x-2*s)+z := add_nonneg h1 h2
      ring_nf at hh ⊢
      exact hh
    have hdnonneg : 0 ≤ (z-x)*(x+z-2*s) :=
      mul_nonneg (sub_nonneg.mpr hxz) hfactor
    have hid : s^2+z*(z-2*s)-(x-s)^2 = (z-x)*(x+z-2*s) := by ring
    have hsq : (x-s)^2 ≤ s^2+z*(z-2*s) := by
      rw [← sub_nonneg, hid]
      exact hdnonneg
    have hm : z*(z-2*s) ≤ max 0 (z*(z-2*s)) := le_max_right _ _
    exact hsq.trans (add_le_add_right hm _)

/-- A rational quadratic majorant, avoiding square roots and numerical
oracles. Parameter t can be chosen independently in each certificate box. -/
theorem endpoint_young (x z s t : ℝ) (hx : 0 ≤ x) (hxz : x ≤ z)
    (hs : 0 ≤ s) (ht : 0 < t) :
    (x-s)^2 ≤ s^2 + (z*(z-2*s))/2 +
      (t*z^2 + (z-2*s)^2/t)/4 := by
  have h := endpoint_square x z s hx hxz hs
  have hplus : 0 ≤ t*z^2 + (z-2*s)^2/t + 2*z*(z-2*s) := by
    have hcalc : (t*z+(z-2*s))^2 =
        t*(t*z^2 + (z-2*s)^2/t + 2*z*(z-2*s)) := by
      field_simp [ht.ne']
      ring
    have hsquare : 0 ≤ (t*z+(z-2*s))^2 := sq_nonneg _
    rw [hcalc] at hsquare
    exact nonneg_of_mul_nonneg_right hsquare ht
  have hminus : 0 ≤ t*z^2 + (z-2*s)^2/t - 2*z*(z-2*s) := by
    have hcalc : (t*z-(z-2*s))^2 =
        t*(t*z^2 + (z-2*s)^2/t - 2*z*(z-2*s)) := by
      field_simp [ht.ne']
      ring
    have hsquare : 0 ≤ (t*z-(z-2*s))^2 := sq_nonneg _
    rw [hcalc] at hsquare
    exact nonneg_of_mul_nonneg_right hsquare ht
  rcases le_total 0 (z*(z-2*s)) with hp | hp
  · rw [max_eq_right hp] at h
    linarith
  · rw [max_eq_left hp] at h
    linarith

end Swarm.BBFM7.SharpShift
