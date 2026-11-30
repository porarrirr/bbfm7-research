import Mathlib.Tactic

namespace Swarm.BBFM7.GeometricMargin

def margin (p a b c : ℤ) : ℤ :=
  p*(b^2-a*c)-(b-a)*(c-b)

def cross (p a b c A B C : ℤ) : ℤ :=
  p*(2*b*B-a*C-A*c)-(b-a)*(C-B)-(B-A)*(c-b)

theorem cross_of_left_margin (p a b c A B C : ℤ)
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hb : 0 < b) (hB : 0 < B) (hG : 0 ≤ margin p A B C)
    (hF : p^2*(p-1)*(a*B-A*b)^2 ≤
      (B+(p-1)*A)^2 * margin p a b c) :
    0 ≤ cross p a b c A B C := by
  have hl : 0 < b+(p-1)*a :=
    add_pos_of_pos_of_nonneg hb (mul_nonneg (by omega) ha)
  have hr : 0 < B+(p-1)*A :=
    add_pos_of_pos_of_nonneg hB (mul_nonneg (by omega) hA)
  have he : cross p a b c A B C * (b+(p-1)*a) * (B+(p-1)*A) =
      (B+(p-1)*A)^2 * margin p a b c +
      (b+(p-1)*a)^2 * margin p A B C -
      p^2*(p-1)*(a*B-A*b)^2 := by
    unfold cross margin
    ring
  have hnn := mul_nonneg (sq_nonneg (b+(p-1)*a)) hG
  have hprod : 0 ≤ cross p a b c A B C * (b+(p-1)*a) * (B+(p-1)*A) := by
    linarith only [he, hF, hnn]
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hprod hr) hl

/-- The reverse one-sided criterion fails on the exact residual triples
reported at n=100, k=1. This is not a counterexample to the target. -/
theorem smoothing_only_fails :
    (699328+(98-1)*9042 : ℤ)^2 * margin 98 786 77814 3843144 <
      (98 : ℤ)^2*(98-1)*(9042*77814-786*699328)^2 := by
  norm_num [margin]

end Swarm.BBFM7.GeometricMargin
