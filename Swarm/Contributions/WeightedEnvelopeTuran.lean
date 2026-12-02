import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-! Elementary conversion of a linear weighted curvature bound to a
relative Turan margin. The analytic path and envelope hypotheses are not
formalized here. -/

namespace BBFM7.WeightedEnvelope

theorem turan_of_weighted_sum (u v t e : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (ht1 : t < 1) (he : 0 < e)
    (hs : (t ^ 2 + e) ^ 2 ≤ 2 * e)
    (h : (1 + t) * u + (1 - t) * v ≤ 2 - t ^ 2 - e) :
    e / 2 ≤ 1 - u * v := by
  let a := (1 + t) * u
  let b := (1 - t) * v
  let r := 2 - t ^ 2 - e
  have ha : 0 ≤ a := mul_nonneg (by linarith) hu
  have hb : 0 ≤ b := mul_nonneg (by linarith) hv
  have hrle : a + b ≤ r := h
  have hr : 0 ≤ r := le_trans (add_nonneg ha hb) hrle
  have hsquare : (a + b) ^ 2 ≤ r ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hrle) (add_nonneg hr (add_nonneg ha hb))
    nlinarith only [hp]
  have hab : 4 * a * b ≤ (a + b) ^ 2 := by
    nlinarith only [sq_nonneg (a - b)]
  have hprod : 4 * (1 - t ^ 2) * (u * v) ≤ (2 - t ^ 2 - e) ^ 2 := by
    calc
      _ = 4 * a * b := by dsimp [a, b]; ring
      _ ≤ (a + b) ^ 2 := hab
      _ ≤ (2 - t ^ 2 - e) ^ 2 := hsquare
  have hpay : e / 2 ≤ (1 - t ^ 2) * (1 - u * v) := by
    nlinarith only [hprod, hs]
  have hpos : 0 < 1 - t ^ 2 := by
    have hp := mul_pos (sub_pos.mpr ht1) (show 0 < 1 + t by linarith)
    nlinarith only [hp]
  have hmargin : 0 ≤ 1 - u * v := by
    by_contra! hm
    have hn := mul_neg_of_pos_of_neg hpos hm
    linarith
  nlinarith only [hpay, mul_nonneg (sq_nonneg t) hmargin]

end BBFM7.WeightedEnvelope
