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

/-- Actual joint Turán margin from the fixed rational budget. -/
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
  let m := Swarm.BBFM7.CompositionEdge.meanLower 2048 k
  have hA : 0 ≤ A := coeff_nn M (k-1)
  have hB : 0 ≤ B := coeff_nn M k
  have hMq : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hkq : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hm : 0 ≤ m := (Swarm.BBFM7.CompositionEdge.fixed2048 k hk hk').1.le
  have hmean : m*A ≤ J := actual_joint_mean M k hM hk hk'
  have hJ : 0 ≤ J := (mul_nonneg hm hA).trans hmean
  have hJsq : m^2*A^2 ≤ J^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmean)
      (show 0 ≤ J+m*A from add_nonneg hJ (mul_nonneg hm hA))]
  have hvar : A*J2-J^2 ≤ A^2*W := by
    calc
      _ ≤ A*error (H M) M k := centered_payment (H M) M k
      _ ≤ A*(A*W) := mul_le_mul_of_nonneg_left
        (actual_joint_error M k hM hk hk') hA
      _ = _ := by ring
  have hmid : S*J ≤ B := middle_bound (H M) (H_nn M) M k ((show 0 < M by omega)) (by omega)
  have hnext : D ≤ S^2*((k : ℚ)/((k : ℚ)+1))*J2+S^2*A*Q := by
    exact (next_bound (H M) (H_nn M) M k ((show 0 < M by omega)) (by omega)).trans
      (add_le_add_right (actual_boundary M k hM hk hk') _)
  have hpay' : (k : ℚ)*W+((k : ℚ)+1)*Q ≤ (1-eta)*m^2 := by
    dsimp [W,Q,m]
    rw [show (1-eta:ℚ)=31/32 by dsimp [eta]; norm_num]
    exact (Swarm.BBFM7.CompositionEdge.fixed2048 k hk hk').2
  have hbudget : (k : ℚ)*(A*J2-J^2)+((k : ℚ)+1)*A^2*Q ≤ (1-eta)*J^2 := by
    calc
      _ ≤ (k : ℚ)*(A^2*W)+((k : ℚ)+1)*A^2*Q :=
        add_le_add_left (mul_le_mul_of_nonneg_left hvar hkq.le) _
      _ = A^2*((k : ℚ)*W+((k : ℚ)+1)*Q) := by ring
      _ ≤ A^2*((1-eta)*m^2) := mul_le_mul_of_nonneg_left hpay' (sq_nonneg _)
      _ = (1-eta)*(m^2*A^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hJsq ((show 0 ≤ 1-eta by dsimp [eta]; norm_num))
  have hmain : (k : ℚ)*A*J2+((k : ℚ)+1)*A^2*Q ≤
      ((k : ℚ)+1-eta)*J^2 := by nlinarith only [hbudget]
  have hsq : (S*J)^2 ≤ B^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmid)
      (add_nonneg hB (mul_nonneg hS hJ))]
  have hcoef : 0 ≤ (k : ℚ)+1-eta := by dsimp [eta]; linarith
  change ((k : ℚ)+1)*A*D ≤ ((k : ℚ)+1-eta)*B^2
  calc
    _ ≤ (((k : ℚ)+1)*A)*(S^2*((k : ℚ)/((k : ℚ)+1))*J2+S^2*A*Q) :=
      mul_le_mul_of_nonneg_left hnext (mul_nonneg (by positivity) hA)
    _ = S^2*((k : ℚ)*A*J2+((k : ℚ)+1)*A^2*Q) := by field_simp
    _ ≤ S^2*(((k : ℚ)+1-eta)*J^2) := mul_le_mul_of_nonneg_left hmain (sq_nonneg _)
    _ = ((k : ℚ)+1-eta)*(S*J)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq hcoef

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

#print axioms Swarm.BBFM7.CompositionActualEdge.source_margin
#print axioms Swarm.BBFM7.CompositionActualEdge.source_edge
