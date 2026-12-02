import Swarm.Contributions.BBFM7CompositionJointTransport

open Polynomial BinaryResearch
open Swarm.BBFM7.DirectSourceEdgeSlices
open Swarm.BBFM7.DirectSourceEdge (H source_coeff)
open Swarm.BBFM7.CompositionJointTransport

namespace Swarm.BBFM7.CompositionActualEdge
set_option maxHeartbeats 8000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-- Retain the exact second-moment identity rather than bounding the
variance by the centered second moment and then estimating the mean.
No positivity or lower bound for the first moment is needed here. -/
theorem square_payment (t c A J J2 W Q : ℚ)
    (ht : 0 ≤ t) (hc : 0 < c) (hA : 0 ≤ A)
    (hE : J2-2*J+A ≤ A*W)
    (hbudget : t^2 ≤ c*(t-t*W-(t+1)*Q)) :
    t*A*J2+(t+1)*A^2*Q ≤ c*J^2 := by
  have hidentity :
      c*(c*J^2-(t*A*J2+(t+1)*A^2*Q)) =
        (c*J-t*A)^2 + A^2*(c*(t-t*W-(t+1)*Q)-t^2) +
        c*t*A*(A*W-(J2-2*J+A)) := by ring
  have hp : 0 ≤ c*(c*J^2-(t*A*J2+(t+1)*A^2*Q)) := by
    rw [hidentity]
    exact add_nonneg
      (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hbudget)))
      (mul_nonneg (mul_nonneg (mul_nonneg hc.le ht) hA) (sub_nonneg.mpr hE))
  apply (mul_le_mul_iff_right₀ hc).mp
  exact sub_nonneg.mp (by simpa only [mul_sub] using hp)

def SquareBudget (k : ℕ) : Prop :=
  (k:ℚ)^2 ≤ ((k:ℚ)+1-1/32)*
    ((k:ℚ)-(k:ℚ)*Swarm.BBFM7.CompositionEdge.varianceBudget 2048 k-
      ((k:ℚ)+1)*Swarm.BBFM7.CompositionEdge.boundary 2048 k)

instance (k : ℕ) : Decidable (SquareBudget k) := by
  unfold SquareBudget
  infer_instance

set_option maxHeartbeats 0 in
/-- Exact closed checks of all 96 indices, without any mean-lower premise. -/
theorem fixed_square_budget (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 99) :
    SquareBudget k := by
  interval_cases k <;> decide +kernel

/-- Actual joint Turán margin using only the centered second moment,
the parity boundary, and the exact occupied-binomial step. -/
theorem actual_margin (M k : ℕ) (hM : 2048 ≤ M) (hk : 4 ≤ k) (hk' : k ≤ 99) :
    ((k:ℚ)+1)*coeff (H M) M (k-1)*coeff (H M) M (k+1) ≤
      ((k:ℚ)+1-1/32)*(coeff (H M) M k)^2 := by
  let eta : ℚ := 1/32
  let A := coeff (H M) M (k-1)
  let B := coeff (H M) M k
  let D := coeff (H M) M (k+1)
  let J := joint (H M) M k 1
  let J2 := joint (H M) M k 2
  let S := 2*(M : ℚ)/(k : ℚ)
  let W := Swarm.BBFM7.CompositionEdge.varianceBudget 2048 k
  let Q := Swarm.BBFM7.CompositionEdge.boundary 2048 k
  let c := (k:ℚ)+1-eta
  have hA : 0 ≤ A := coeff_nn M (k-1)
  have hB : 0 ≤ B := coeff_nn M k
  have hMq : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hkq : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hS : 0 < S := by dsimp [S]; positivity
  have hc : 0 < c := by dsimp [c,eta]; linarith
  have hJ : 0 ≤ S*J := by
    change 0 ≤ (2*(M:ℚ)/(k:ℚ))*joint (H M) M k 1
    rw [Swarm.BBFM7.DirectSourceEdgeAssembly.occupied_sum_eq M k (H M)
      (by omega) (by omega)]
    exact Finset.sum_nonneg (fun l _ => slice_nonneg _ (H_nn M) M k l)
  have hE : J2-2*J+A ≤ A*W := by
    change joint (H M) M k 2-2*joint (H M) M k 1+coeff (H M) M (k-1) ≤ _
    rw [← error_identity (H M) M k]
    exact actual_joint_error M k hM hk hk'
  have hp : (k:ℚ)^2 ≤ c*((k:ℚ)-(k:ℚ)*W-((k:ℚ)+1)*Q) :=
    fixed_square_budget k hk hk'
  have hmain : (k:ℚ)*A*J2+((k:ℚ)+1)*A^2*Q ≤ c*J^2 :=
    square_payment (k:ℚ) c A J J2 W Q hkq.le hc hA hE hp
  have hmid : S*J ≤ B := middle_bound (H M) (H_nn M) M k (by omega) (by omega)
  have hnext : D ≤ S^2*((k:ℚ)/((k:ℚ)+1))*J2+S^2*A*Q := by
    exact (next_bound (H M) (H_nn M) M k (by omega) (by omega)).trans
      (add_le_add_right (actual_boundary M k hM hk hk') _)
  have hsq : (S*J)^2 ≤ B^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmid) (add_nonneg hB hJ)]
  change ((k:ℚ)+1)*A*D ≤ c*B^2
  calc
    _ ≤ (((k:ℚ)+1)*A)*(S^2*((k:ℚ)/((k:ℚ)+1))*J2+S^2*A*Q) :=
      mul_le_mul_of_nonneg_left hnext (mul_nonneg (by positivity) hA)
    _ = S^2*((k:ℚ)*A*J2+((k:ℚ)+1)*A^2*Q) := by
      field_simp [show (k:ℚ)+1 ≠ 0 by positivity] <;> ring
    _ ≤ S^2*(c*J^2) := mul_le_mul_of_nonneg_left hmain (sq_nonneg _)
    _ = c*(S*J)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq hc.le

/-- Quantitative direct-source edge: no envelope, coefficient table,
previous-row LC, or unverified scalar comparison in the statement. -/
theorem source_margin (M k : ℕ) (hM : 2048 ≤ M) (hk : 4 ≤ k) (hk' : k ≤ 99) :
    ((numB (2*M)).coeff k)^2 ≤ 32*((k : ℤ)+1)*
      (((numB (2*M)).coeff k)^2 -
        (numB (2*M)).coeff (k-1)*(numB (2*M)).coeff (k+1)) := by
  have h := actual_margin M k hM hk hk'
  simp only [source_coeff] at h
  have hq : (((numB (2*M)).coeff k : ℚ))^2 ≤ 32*((k : ℚ)+1)*
      ((((numB (2*M)).coeff k : ℚ))^2 -
        ((numB (2*M)).coeff (k-1) : ℚ)*((numB (2*M)).coeff (k+1) : ℚ)) := by
    nlinarith only [h]
  exact_mod_cast hq

theorem source_edge (M k : ℕ) (hM : 2048 ≤ M) (hk : 1 ≤ k) (hk' : k ≤ 99) :
    (numB (2*M)).coeff (k-1)*(numB (2*M)).coeff (k+1) ≤
      ((numB (2*M)).coeff k)^2 := by
  by_cases hsmall : k ≤ 3
  · exact Swarm.BBFM7.DirectSourceEdge.source_edge M k hM hk (by omega)
  · have h := source_margin M k hM (by omega) hk'
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg
      (show 0 < 32*((k : ℤ)+1) by positivity) (sub_neg.mpr hn)
    exact (not_lt_of_ge ((sq_nonneg _).trans h)) hneg

end Swarm.BBFM7.CompositionActualEdge

#print axioms Swarm.BBFM7.CompositionActualEdge.fixed_square_budget
#print axioms Swarm.BBFM7.CompositionActualEdge.source_margin
#print axioms Swarm.BBFM7.CompositionActualEdge.source_edge
