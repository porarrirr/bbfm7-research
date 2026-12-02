import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
open scoped BigOperators

namespace Swarm.Contributions.BBFM7StrideInnovation

/-- Move the two neighboring stride probabilities onto the increment of the
lag weight. The final negative boundary term is essential. -/
theorem stride_sum_by_parts (h p : ℕ → ℝ) (d : ℕ) :
    (∑ i ∈ range (d + 1), h i * (p i - p (i + 1))) =
      h 0 * p 0 + (∑ i ∈ range d, (h (i + 1) - h i) * p (i + 1)) -
        h d * p (d + 1) := by
  induction d with
  | zero => simp; ring
  | succ d ih =>
    rw [Finset.sum_range_succ (fun i => h i * (p i - p (i + 1))) (d + 1),
      Finset.sum_range_succ (fun i => (h (i + 1) - h i) * p (i + 1)) d, ih]
    ring

/-- The conditional excess moment and one carry rounding charge a variance
increment by at most the square of its stride. -/
theorem innovation_variance_charge (p e : ℝ) (hp : p ≤ 1)
    (he : p * e ≤ 1 / 2) :
    2 * p * (1 - p) * (e + 1 / 2) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2 * (1 - p) by linarith)
  nlinarith [sq_nonneg p]

/-- The weaker large-tilt integral budget still pays a positive normalized
curvature. Here g is the Gaussian integral, b the central integral and d the
second-difference integral. -/
theorem integral_payment (g b d : ℝ) (hg : 6 / 5 ≤ g)
    (hb : b ≤ g + 1 / 5) (hd : g - 41 / 40 ≤ d) :
    b / 8 ≤ d := by
  linarith

/-- Transfer an additive centered second-difference lower bound to a
multiplicative Turan gap using only positivity. -/
theorem centered_difference_payment (a b eps : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (he : 0 ≤ eps) (hgap : eps ≤ 2 - a - b) :
    eps / 2 ≤ 1 - a * b := by
  have ht : 0 ≤ 2 - a - b := le_trans he hgap
  have hm : 0 ≤ (2 - a - b) * (a + b) :=
    mul_nonneg ht (add_nonneg ha hb)
  nlinarith [sq_nonneg (a - b)]

end Swarm.Contributions.BBFM7StrideInnovation
