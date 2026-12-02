import Swarm.Contributions.BBFM7CompositionEdge
import Swarm.Contributions.BBFM7DirectEdge2048
import Swarm.Contributions.BBFM7DirectSourceEdge

/-! Literal stars-and-bars majorant, without changing the source polynomial. -/
open Polynomial Finset BinaryResearch BinaryShape
open Swarm.BBFM7.UniformEdge
open Swarm.BBFM7.CompositionEdge
open Swarm.BBFM7.DirectEdge2048

namespace Swarm.BBFM7.CompositionSourceBound
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

def Bound (P : ℤ[X]) (m : ℕ) : Prop :=
  ∀ k, 0 ≤ P.coeff k ∧ P.coeff k ≤ (m.multichoose k : ℤ)

lemma uniform_column (L k : ℕ) :
    0 ≤ (uniform L).coeff k ∧ (uniform L).coeff k ≤ 1 := by
  rw [uniform_coeff]
  split_ifs <;> norm_num

lemma one_bound : Bound 1 0 := by
  intro k
  cases k with
  | zero => simp
  | succ k => simp [coeff_one]

lemma column_prod (s : Finset ℕ) (P : ℕ → ℤ[X])
    (hp : ∀ i ∈ s, ∀ k, 0 ≤ (P i).coeff k ∧ (P i).coeff k ≤ 1) :
    Bound (∏ i ∈ s, P i) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_bound
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, mul_comm]
    exact append_column _ _ _ (ih (fun j hj => hp j (mem_insert_of_mem hj)))
      (hp i (mem_insert_self _ _))

lemma tail_with_columns (m s L : ℕ) (hs : s ≤ m) :
    Bound (tailHalf m s * (uniform L)^s) m := by
  have h := column_prod (Ico s m) (fun i => uniform (jumpLength i))
    (fun i _ => uniform_column (jumpLength i))
  have ht : Bound (tailHalf m s) (m-s) := by
    simpa only [tailHalf, Nat.card_Ico] using h
  have hpow : ∀ e : ℕ, Bound (tailHalf m s * (uniform L)^e) (m-s+e) := by
    intro e
    induction e with
    | zero => simpa using ht
    | succ e ih =>
      rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
      exact append_column _ _ _ ih (uniform_column L)
  simpa only [Nat.sub_add_cancel hs] using hpow s

/-- Multiplication by a nonnegative polynomial of constant term one
cannot decrease any coefficient. Keep the factors abstract when expanding
the convolution so that the rewrite cannot expand a nested product. -/
lemma coeff_le_completed (P Q : ℤ[X]) (hp : ∀ i, 0 ≤ P.coeff i)
    (hq : ∀ i, 0 ≤ Q.coeff i) (hz : Q.coeff 0 = 1) (k : ℕ) :
    P.coeff k ≤ (P * Q).coeff k := by
  calc
    P.coeff k = P.coeff k * Q.coeff (k-k) := by
      rw [Nat.sub_self, hz, mul_one]
    _ ≤ ∑ i ∈ range (k+1), P.coeff i * Q.coeff (k-i) :=
      single_le_sum (fun i _ => mul_nonneg (hp i) (hq (k-i)))
        (show k ∈ range (k+1) by simp)
    _ = (P * Q).coeff k := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma partition_block (m s : ℕ) (hs : s ≤ m) (p : Nat.Partition s) (k : ℕ) :
    (tailHalf m s * hBPartition s p).coeff k ≤ (m.multichoose k : ℤ) := by
  let P := tailHalf m s * hBPartition s p
  let Q := complementBits s p
  have hp : ∀ i, 0 ≤ P.coeff i := fun i =>
    coeff_mul_nonneg _ _ (fun j => (tailHalf_bound m s j).1)
      (fun j => (partition_powBound s p j).1) i
  have hq : ∀ i, 0 ≤ Q.coeff i := complement_nonneg s p
  have hz : Q.coeff 0 = 1 := complement_zero s p
  have he : P*Q = tailHalf m s * (uniform (2^(s+1)))^s := by
    dsimp [P,Q]
    rw [mul_assoc, complete, fullBits_eq_uniform]
  change P.coeff k ≤ (m.multichoose k : ℤ)
  calc
    P.coeff k ≤ (P*Q).coeff k := coeff_le_completed P Q hp hq hz k
    _ ≤ _ := by
      rw [he]
      exact (tail_with_columns m s (2^(s+1)) hs k).2

/-- The actual source half-block, not an arbitrary polynomial satisfying a
geometric bound, has at most m composition columns. -/
theorem halfBlock_multichoose (m s k : ℕ) (hs : s ≤ m) :
    (tailHalf m s * numB s).coeff k ≤ b s * (m.multichoose k : ℤ) := by
  classical
  rw [numerator_eq_sum, Finset.mul_sum, finsetSum_coeff]
  calc
    (∑ p : Part s, (tailHalf m s * hBPartition s p.val).coeff k) ≤
        ∑ _p : Part s, (m.multichoose k : ℤ) :=
      sum_le_sum (fun p _ => partition_block m s hs p.val k)
    _ = _ := by simp [b]

end Swarm.BBFM7.CompositionSourceBound

#print axioms Swarm.BBFM7.CompositionSourceBound.halfBlock_multichoose
