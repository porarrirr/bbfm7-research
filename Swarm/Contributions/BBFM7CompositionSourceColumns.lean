import Swarm.Contributions.BBFM7DirectSourceEdge
import Swarm.Contributions.BBFM7DirectEdge2048
import Swarm.Contributions.BBFM7CompositionEdge

/-!
Literal stars-and-bars majorant for the original source blocks. This
specializes the composition-count lemma to the protected binary partition
polynomials and actual tail factors; no previous-row curvature is used.
-/

open Polynomial Finset BinaryResearch BinaryShape
open Swarm.BBFM7.UniformEdge
open Swarm.BBFM7.CompositionEdge (append_column)
open Swarm.BBFM7.DirectEdge2048

namespace Swarm.BBFM7.CompositionSourceColumns

set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

lemma uniform_column (L : ℕ) (k : ℕ) :
    0 ≤ (uniform L).coeff k ∧ (uniform L).coeff k ≤ 1 := by
  rw [uniform_coeff]
  split_ifs <;> norm_num

lemma uniform_power (L j : ℕ) :
    ∀ k, 0 ≤ ((uniform L)^j).coeff k ∧
      ((uniform L)^j).coeff k ≤ (j.multichoose k : ℤ) := by
  induction j with
  | zero =>
    intro k
    cases k with
    | zero => simp
    | succ k => simp [coeff_one]
  | succ j ih =>
    rw [pow_succ]
    exact append_column _ _ j ih (uniform_column L)

lemma completed_tail (m j : ℕ) (hj : j ≤ m) (L : ℕ) :
    ∀ k, 0 ≤ (tailHalf m j * (uniform L)^j).coeff k ∧
      (tailHalf m j * (uniform L)^j).coeff k ≤ (m.multichoose k : ℤ) := by
  induction m, hj using Nat.le_induction with
  | base =>
    simpa [tailHalf] using uniform_power L j
  | succ m hj ih =>
    have ht : tailHalf (m+1) j =
        tailHalf m j * uniform (jumpLength m) := by
      unfold tailHalf
      exact prod_Ico_succ_top hj _
    rw [ht, mul_comm (tailHalf m j) (uniform (jumpLength m)), mul_assoc,
      mul_comm (uniform (jumpLength m))]
    exact append_column _ _ m ih (uniform_column _)

/-- Multiply by the nonnegative completion with constant coefficient one,
then apply the exact m-column count. -/
theorem partition_half_bound (m j : ℕ) (hj : j ≤ m) (p : Nat.Partition j) (k : ℕ) :
    (tailHalf m j * hBPartition j p).coeff k ≤ (m.multichoose k : ℤ) := by
  let P := tailHalf m j * hBPartition j p
  let Q := complementBits j p
  have hP (i : ℕ) : 0 ≤ P.coeff i :=
    coeff_mul_nonneg _ _ (fun x => (tailHalf_bound m j x).1)
      (fun x => (partition_powBound j p x).1) i
  have hQ (i : ℕ) : 0 ≤ Q.coeff i := complement_nonneg j p i
  have he : P*Q = tailHalf m j * (uniform (2^(j+1)))^j := by
    dsimp [P,Q]
    rw [mul_assoc, complete, fullBits_eq_uniform]
  change P.coeff k ≤ _
  calc
    _ = P.coeff k * Q.coeff (k-k) := by
      rw [Nat.sub_self, show Q.coeff 0 = 1 from complement_zero j p, mul_one]
    _ ≤ (P*Q).coeff k := by
      conv_rhs => rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact Finset.single_le_sum (fun i _ => mul_nonneg (hP i) (hQ (k-i)))
        (show k ∈ range (k+1) by simp)
    _ ≤ _ := by rw [he]; exact (completed_tail m j hj (2^(j+1)) k).2

theorem literal_halfBlock_multichoose (m j : ℕ) (hj : j ≤ m) (k : ℕ) :
    (tailHalf m j * numB j).coeff k ≤ b j * (m.multichoose k : ℤ) := by
  classical
  rw [numerator_eq_sum, mul_sum, finsetSum_coeff]
  calc
    _ ≤ ∑ _p : Part j, (m.multichoose k : ℤ) :=
      sum_le_sum (fun p _ => partition_half_bound m j hj p.val k)
    _ = _ := by simp [b]

theorem source_majorant (M s l : ℕ) (hs : s ≤ M) :
    Swarm.BBFM7.DirectSourceEdge.H M s l ≤
      (M.multichoose l : ℚ)*Swarm.BBFM7.DirectSourceEdge.w s := by
  have h := literal_halfBlock_multichoose M s hs l
  have hq : (((tailHalf M s * numB s).coeff l : ℤ) : ℚ) ≤
      (M.multichoose l : ℚ) * Swarm.BBFM7.DirectSourceEdge.w s := by
    unfold Swarm.BBFM7.DirectSourceEdge.w
    have hcast : (((tailHalf M s * numB s).coeff l : ℤ) : ℚ) ≤
        ((b s * (M.multichoose l : ℤ) : ℤ) : ℚ) :=
      Int.cast_le.mpr h
    rw [Int.cast_mul, Int.cast_natCast] at hcast
    calc
      _ ≤ (b s : ℚ)*(M.multichoose l : ℚ) := hcast
      _ = _ := mul_comm _ _
  exact hq

end Swarm.BBFM7.CompositionSourceColumns

#print axioms Swarm.BBFM7.CompositionSourceColumns.literal_halfBlock_multichoose
