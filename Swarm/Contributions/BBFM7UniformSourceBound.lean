import BBFM.Binary.Blocks
import BBFM.Binary.SourceEdge
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Polynomial Finset BinaryResearch

namespace Swarm.BBFM7.UniformEdge

/-- Coefficientwise majorant by a geometric sequence with integral base. -/
def PowBound (P : ℤ[X]) (t : ℕ) : Prop :=
  ∀ k : ℕ, 0 ≤ P.coeff k ∧ P.coeff k ≤ (t : ℤ) ^ k

theorem powBound_one : PowBound 1 0 := by
  intro k
  cases k with
  | zero => norm_num
  | succ k => simp [coeff_one, pow_succ]

theorem powBound_mono {P : ℤ[X]} {t u : ℕ} (h : PowBound P t)
    (htu : t ≤ u) : PowBound P u := by
  intro k
  refine ⟨(h k).1, (h k).2.trans ?_⟩
  gcongr

/-- Multiplying polynomials adds the bases of their geometric majorants. -/
theorem powBound_mul {P Q : ℤ[X]} {t u : ℕ}
    (hP : PowBound P t) (hQ : PowBound Q u) :
    PowBound (P * Q) (t + u) := by
  intro k
  refine ⟨coeff_mul_nonneg P Q (fun j => (hP j).1) (fun j => (hQ j).1) k, ?_⟩
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_add]
  calc
    (∑ i ∈ range (k + 1), P.coeff i * Q.coeff (k - i))
        ≤ ∑ i ∈ range (k + 1), (t : ℤ)^i * (u : ℤ)^(k - i) := by
          apply sum_le_sum
          intro i hi
          exact mul_le_mul (hP i).2 (hQ (k-i)).2 (hQ (k-i)).1 (by positivity)
    _ ≤ ∑ i ∈ range (k + 1), (t : ℤ)^i * (u : ℤ)^(k-i) * (k.choose i : ℤ) := by
          apply sum_le_sum
          intro i hi
          have hci : 1 ≤ (k.choose i : ℤ) := by
            exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hi))
          have hh := mul_le_mul_of_nonneg_left hci
            (show 0 ≤ (t : ℤ)^i * (u : ℤ)^(k-i) by positivity)
          simpa only [mul_one] using hh
    _ = ((t : ℤ) + (u : ℤ))^k := by
          simpa only [mul_comm, mul_left_comm, mul_assoc] using
            (add_pow (t : ℤ) (u : ℤ) k).symm

theorem powBound_pow {P : ℤ[X]} {t : ℕ} (h : PowBound P t) (e : ℕ) :
    PowBound (P ^ e) (t * e) := by
  induction e with
  | zero => simpa using powBound_one
  | succ e ih =>
    rw [pow_succ, Nat.mul_succ]
    exact powBound_mul ih h

theorem powBound_prod {ι : Type*} (s : Finset ι) (P : ι → ℤ[X]) (t : ι → ℕ)
    (h : ∀ i ∈ s, PowBound (P i) (t i)) :
    PowBound (∏ i ∈ s, P i) (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powBound_one
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact powBound_mul (h i (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem powBound_one_add_X_pow (d : ℕ) (hd : 0 < d) :
    PowBound (1 + (X : ℤ[X])^d) 1 := by
  intro k
  simp only [Nat.cast_one, one_pow, coeff_add, coeff_one, coeff_X_pow]
  split_ifs <;> omega

/-- A finite sum of the dyadic floor counts is no larger than twice n. -/
lemma dyadic_floor_sum_le (L n : ℕ) :
    (∑ j ∈ range L, n / 2^j) ≤ 2*n := by
  induction L generalizing n with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    have he : (∑ j ∈ range L, n / 2^(j+1)) =
        ∑ j ∈ range L, (n/2) / 2^j := by
      apply sum_congr rfl
      intro j hj
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
    rw [he]
    have h := ih (n/2)
    omega

/-- Uniform coefficient bound for every original partition summand. -/
theorem partition_powBound (n : ℕ) (p : Nat.Partition n) :
    PowBound (hBPartition n p) (2*n) := by
  unfold hBPartition
  have hfactor (j : ℕ) :
      PowBound ((1 + (X : ℤ[X])^(2^j))^(n/2^j-p.parts.count (2^j)))
        (n/2^j-p.parts.count (2^j)) := by
    simpa only [one_mul] using powBound_pow
      (powBound_one_add_X_pow (2^j) (by positivity)) (n/2^j-p.parts.count (2^j))
  have hp := powBound_prod (range (n+1)) _ _ (fun j _ => hfactor j)
  apply powBound_mono hp
  calc
    (∑ j ∈ range (n+1), (n/2^j - p.parts.count (2^j))) ≤
        ∑ j ∈ range (n+1), n/2^j := by
      exact sum_le_sum (fun j hj => Nat.sub_le _ _)
    _ ≤ 2*n := dyadic_floor_sum_le (n+1) n

/-- The actual numerator has a uniform geometric coefficient majorant. -/
theorem source_coeff_bound (n k : ℕ) :
    (numB n).coeff k ≤ b n * ((2*n : ℕ) : ℤ)^k := by
  classical
  rw [numerator_eq_sum, finsetSum_coeff]
  calc
    (∑ p : Part n, (hBPartition n p.val).coeff k) ≤
        ∑ _p : Part n, ((2*n : ℕ) : ℤ)^k := by
      exact sum_le_sum (fun p _ => (partition_powBound n p.val k).2)
    _ = _ := by simp [b]

end Swarm.BBFM7.UniformEdge

#print axioms Swarm.BBFM7.UniformEdge.source_coeff_bound
