import Mathlib

namespace Swarm.BBFM7.SharpShift

/-- Exact endpoint maximum for the actual dominated displacement. -/
theorem endpoint_square (x z s : ℝ) (hx : 0 ≤ x) (hxz : x ≤ z)
    (hs : 0 ≤ s) :
    (x-s)^2 ≤ s^2 + max 0 (z*(z-2*s)) := by
  by_cases h : x ≤ 2*s
  · have hp := mul_nonneg hx (sub_nonneg.mpr h)
    have hm : 0 ≤ max 0 (z*(z-2*s)) := le_max_left _ _
    nlinarith only [hp, hm]
  · have h1 : 0 ≤ x-2*s := by linarith
    have h2 : 0 ≤ z := hx.trans hxz
    have hp := mul_nonneg (sub_nonneg.mpr hxz) h1
    have hq := mul_nonneg h2 (sub_nonneg.mpr hxz)
    have hm : z*(z-2*s) ≤ max 0 (z*(z-2*s)) := le_max_right _ _
    nlinarith only [hp,hq,hm]

/-- A rational quadratic majorant, avoiding square roots and numerical
oracles. Parameter t can be chosen independently in each certificate box. -/
theorem endpoint_young (x z s t : ℝ) (hx : 0 ≤ x) (hxz : x ≤ z)
    (hs : 0 ≤ s) (ht : 0 < t) :
    (x-s)^2 ≤ s^2 + (z*(z-2*s))/2 +
      (t*z^2 + (z-2*s)^2/t)/4 := by
  have h := endpoint_square x z s hx hxz hs
  have hplus : 0 ≤ t*z^2 + (z-2*s)^2/t + 2*z*(z-2*s) := by
    apply nonneg_of_mul_nonneg_right _ ht
    calc
      0 ≤ (t*z+(z-2*s))^2 := sq_nonneg _
      _ = (t*z^2 + (z-2*s)^2/t + 2*z*(z-2*s))*t := by field_simp; ring
  have hminus : 0 ≤ t*z^2 + (z-2*s)^2/t - 2*z*(z-2*s) := by
    apply nonneg_of_mul_nonneg_right _ ht
    calc
      0 ≤ (t*z-(z-2*s))^2 := sq_nonneg _
      _ = (t*z^2 + (z-2*s)^2/t - 2*z*(z-2*s))*t := by field_simp; ring
  rcases le_total 0 (z*(z-2*s)) with hp | hp
  · rw [max_eq_right hp] at h
    linarith
  · rw [max_eq_left hp] at h
    linarith

end Swarm.BBFM7.SharpShift
