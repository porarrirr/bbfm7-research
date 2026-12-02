import Mathlib.Tactic

namespace Swarm.BBFM7.GeometricSlack

def defect (p a b c : ℤ) : ℤ :=
  p*(b^2-a*c)-(b-a)*(c-b)

def denom (p a b : ℤ) : ℤ := b+(p-1)*a

/-- Exact change-of-parameter identity for quantitative concavity. -/
theorem defect_change_parameter (p q a b c : ℤ) :
    defect p a b c * denom q a b =
      defect q a b c * denom p a b + (p-q)*b*(b-a)^2 := by
  unfold defect denom
  ring

/-- Parameter slack supplies a lower bound for the margin, but a separate
ratio discrepancy bound is still needed. -/
theorem geometric_budget_of_slack (p q a b c A B : ℤ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 < b)
    (hF : 0 ≤ defect q a b c)
    (hratio : p^2*(p-1)*(a*B-A*b)^2 * denom q a b ≤
      (p-q)*b*(b-a)^2 * (denom p A B)^2) :
    p^2*(p-1)*(a*B-A*b)^2 ≤
      defect p a b c * (denom p A B)^2 := by
  have hl : 0 < denom q a b := by
    unfold denom
    exact add_pos_of_pos_of_nonneg hb (mul_nonneg (by omega) ha)
  have hp0 : 0 ≤ denom p a b := by
    unfold denom
    exact add_nonneg hb.le (mul_nonneg (by omega) ha)
  have hprod := mul_nonneg hF hp0
  have hi := defect_change_parameter p q a b c
  have hbound : (p-q)*b*(b-a)^2 ≤ defect p a b c * denom q a b := by
    linarith only [hi,hprod]
  have hs := mul_le_mul_of_nonneg_right hbound (sq_nonneg (denom p A B))
  have hfinal : p^2*(p-1)*(a*B-A*b)^2 * denom q a b ≤
      (defect p a b c * (denom p A B)^2) * denom q a b := by
    calc
      _ ≤ (p-q)*b*(b-a)^2 * (denom p A B)^2 := hratio
      _ ≤ (defect p a b c * denom q a b) * (denom p A B)^2 := hs
      _ = _ := by ring
  exact le_of_mul_le_mul_right hfinal hl

/-- Exact arithmetic for the reported residual triple n=100,k=1.
The q=p-2 margin is positive, but its slack alone does not prove the
geometric-only discrepancy budget. The original budget still holds.
This theorem certifies the arithmetic, not identification with numB. -/
theorem slack_two_insufficient :
    0 ≤ defect 96 9042 699328 28430756 ∧
    (98 : ℤ)^2*(98-1)*(9042*77814-786*699328)^2 * denom 96 9042 699328 >
      (98-96)*699328*(699328-9042)^2 * (denom 98 786 77814)^2 ∧
    (98 : ℤ)^2*(98-1)*(9042*77814-786*699328)^2 ≤
      defect 98 9042 699328 28430756 * (denom 98 786 77814)^2 := by
  norm_num [defect, denom]

end Swarm.BBFM7.GeometricSlack
