import Swarm.Contributions.BBFM7UniformBlockBound

/-! Sharper literal source majorant: complete every binary level to the
same multiplicity. Each resulting column is one ordinary uniform. -/

open Polynomial Finset BinaryResearch BinaryShape
open Swarm.BBFM7.UniformEdge

namespace Swarm.BBFM7.DirectEdge2048

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

noncomputable def fullBits (L : ℕ) : ℤ[X] :=
  ∏ i ∈ range L, (1 + X^(2^i))

lemma fullBits_eq_uniform (L : ℕ) : fullBits L = uniform (2^L) := by
  unfold fullBits uniform
  apply mul_right_cancel₀ (b := ((X : ℤ[X])-1))
  · intro h
    have hc := congrArg (fun P : ℤ[X] => P.coeff 0) h
    norm_num [coeff_sub] at hc
  · rw [binary_product_telescopes]
    exact (geom_sum_mul (X : ℤ[X]) (2^L)).symm

noncomputable def complementBits (n : ℕ) (p : Nat.Partition n) : ℤ[X] :=
  ∏ i ∈ range (n+1), (1+X^(2^i))^(n-(n/2^i-p.parts.count (2^i)))

lemma complete (n : ℕ) (p : Nat.Partition n) :
    hBPartition n p * complementBits n p = (fullBits (n+1))^n := by
  unfold hBPartition complementBits fullBits
  rw [← Finset.prod_mul_distrib]
  calc
    _ = ∏ i ∈ range (n+1), (1+(X : ℤ[X])^(2^i))^n := by
      apply prod_congr rfl
      intro i _
      rw [← pow_add]
      have hi : n/2^i ≤ n := Nat.div_le_self _ _
      congr 1
      omega
    _ = _ := by first | rw [Finset.prod_pow] | rw [← Finset.prod_pow]

lemma complement_zero (n : ℕ) (p : Nat.Partition n) :
    (complementBits n p).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, complementBits, eval_prod]
  apply prod_eq_one
  intro i _
  simp [eval_pow, zero_pow (show (2:ℕ)^i ≠ 0 by positivity)]

lemma complement_nonneg (n : ℕ) (p : Nat.Partition n) :
    ∀ k, 0 ≤ (complementBits n p).coeff k := by
  unfold complementBits
  have hfactor (i : ℕ) :
      PowBound ((1+(X : ℤ[X])^(2^i))^(n-(n/2^i-p.parts.count (2^i))))
        (n-(n/2^i-p.parts.count (2^i))) := by
    simpa only [one_mul] using powBound_pow
      (powBound_one_add_X_pow (2^i) (by positivity))
      (n-(n/2^i-p.parts.count (2^i)))
  have h := powBound_prod (range (n+1)) _ _ (fun i _ => hfactor i)
  exact fun k => (h k).1

theorem partition_powBound_sharp (n : ℕ) (p : Nat.Partition n) :
    PowBound (hBPartition n p) n := by
  intro k
  have hP := partition_powBound n p
  refine ⟨(hP k).1, ?_⟩
  have hB : PowBound ((fullBits (n+1))^n) n := by
    rw [fullBits_eq_uniform]
    simpa only [one_mul] using powBound_pow (uniform_bound (2^(n+1))) n
  calc
    _ = (hBPartition n p).coeff k * (complementBits n p).coeff (k-k) := by
      rw [Nat.sub_self, complement_zero, mul_one]
    _ ≤ (hBPartition n p * complementBits n p).coeff k := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact single_le_sum
        (fun i _ => mul_nonneg (hP i).1 (complement_nonneg n p (k-i)))
        (show k ∈ range (k+1) by simp)
    _ ≤ _ := by rw [complete]; exact (hB k).2

theorem source_coeff_bound_sharp (n k : ℕ) :
    (numB n).coeff k ≤ b n * (n : ℤ)^k := by
  classical
  rw [numerator_eq_sum, finsetSum_coeff]
  calc
    (∑ p : Part n, (hBPartition n p.val).coeff k) ≤
        ∑ _p : Part n, (n : ℤ)^k := by
      exact sum_le_sum (fun p _ => (partition_powBound_sharp n p.val k).2)
    _ = _ := by simp [b]

/-- Actual source blocks now cost m uniform columns rather than 2m. -/
theorem halfBlock_bound_sharp (m j : ℕ) (hj : j ≤ m) (k : ℕ) :
    (tailHalf m j * numB j).coeff k ≤ b j * (m : ℤ)^k := by
  have h := scaled_mul_bound (tailHalf m j) (numB j) (m-j) j (b j)
    (tailHalf_bound m j) (b_nonneg j) (numB_nonneg j) (source_coeff_bound_sharp j) k
  rw [show m-j+j=m by omega] at h
  exact h

end Swarm.BBFM7.DirectEdge2048

#print axioms Swarm.BBFM7.DirectEdge2048.halfBlock_bound_sharp
