import Swarm.Contributions.BBFM7MarkedPairKernels
import BBFM.Binary.PrefixBudget

open Polynomial Finset BinaryResearch

namespace Swarm.BBFM7.MarkedPairs

noncomputable section
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- All source jumps have a common first binary factor, and the remaining
factors are exactly the jumps at half the parameter. -/
theorem tailFactor_twoLevel (m j : ℕ) (hj : j ≤ m) :
    tailFactor m j = Y^(m-j) * (tailFactor (m/2) (j/2)).comp (X^2) := by
  induction m, hj using Nat.le_induction with
  | base => simp [tailFactor_self]
  | succ m hm ih =>
      rw [tailFactor_top_step m j hm, ih, show m+1-j=m-j+1 by omega, pow_succ]
      rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
      · rw [hr, jump_even_index, show (2*r+1)/2=(2*r)/2 by omega]
        unfold Y
        ring
      · rw [hr, jump_odd_index, show (2*r+1)/2=r by omega,
          show (2*r+1+1)/2=r+1 by omega,
          tailFactor_top_step r (j/2) (by omega), mul_comp]
        unfold Y
        ring

theorem sourceBlock_twoLevel (m j : ℕ) (hj : j ≤ m) :
    sourceBlock m j =
      Z^j*Y^(m-j)*(prefixNumerator (m/2) (j/2)).comp (X^2) := by
  rw [sourceBlock, tailFactor_twoLevel m j hj, prefixNumerator, mul_comp,
    ← numB_even_part j]
  unfold Z
  rw [← pow_mul]
  ring

/-- A second, right-oriented recurrence for the same positive kernel. -/
lemma pairSum_reverse_step (s : ℕ) : pairSum (s+1)=Y*pairSum s+Z^(s+1) := by
  induction s with
  | zero => simp [pairSum, add_comm]
  | succ s ih =>
      calc
        _ = Z*(Y*pairSum s+Z^(s+1))+Y^(s+1+1) := by
          change Z*pairSum (s+1)+Y^(s+1+1)=_
          rw [ih]
        _ = _ := by
          change _=Y*(Z*pairSum s+Y^(s+1))+Z^(s+1+1)
          rw [pow_succ Y (s+1), pow_succ Z (s+1)]
          ring

lemma kernel_reverse_step (a s : ℕ) :
    kernel a (s+1)=Y*kernel a s+Z^(a+s+1) := by
  unfold kernel
  rw [pairSum_reverse_step, show a+s+1=a+(s+1) by omega, pow_add]
  ring

lemma kernel_forward_step (a s : ℕ) :
    kernel a (s+1)=Z*kernel a s+Z^a*Y^(s+1) := by
  unfold kernel
  change Z^a*(Z*pairSum s+Y^(s+1))=_
  ring

/-- Group all original blocks with the same half-index threshold. -/
theorem suffix_kernel (m a : ℕ) (ha : a ≤ m) :
    (∑ j ∈ range (m+1), if a≤j then Z^j*Y^(m-j) else 0) =
      kernel a (m-a) := by
  induction m, ha using Nat.le_induction with
  | base =>
      rw [sum_range_succ, if_pos le_rfl, Nat.sub_self, pow_zero, mul_one]
      have hz : (∑ j ∈ range a, if a≤j then Z^j*Y^(a-j) else 0)=0 := by
        apply sum_eq_zero
        intro j hj
        rw [if_neg (by have := mem_range.mp hj; omega)]
      rw [hz, zero_add]
      simp [kernel, pairSum]
  | succ m hm ih =>
      rw [sum_range_succ, if_pos (by omega : a≤m+1), Nat.sub_self, pow_zero, mul_one]
      have he : (∑ j ∈ range (m+1), if a≤j then Z^j*Y^(m+1-j) else 0) =
          Y*(∑ j ∈ range (m+1), if a≤j then Z^j*Y^(m-j) else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        by_cases haj : a≤j
        · rw [if_pos haj, if_pos haj,
            show m+1-j=(m-j)+1 by have := mem_range.mp hj; omega, pow_succ]
          ring
        · simp [haj]
      rw [he, ih, show m+1-a=m-a+1 by omega, kernel_reverse_step,
        show a+(m-a)+1=m+1 by omega]

def liftBlock (h r : ℕ) : ℤ[X] := (sourceBlock h r).comp (X^2)

lemma liftBlock_nonneg (h r k : ℕ) : 0 ≤ (liftBlock h r).coeff k :=
  nonneg_comp_X_pow _ 2 (by decide) (sourceBlock_nonneg h r) k

lemma halfRange_filter (m j : ℕ) (hj : j≤m) :
    (range (m/2+1)).filter (fun r => 2*r≤j) = range (j/2+1) := by
  ext r
  simp only [mem_filter, mem_range]
  omega

/-- Exact two-level decomposition of the literal source. Unlike the
one-level unrolling, EVERY outer kernel belongs to the same uniformly
synchronized family of degree 2m. The lower blocks are not replaced
by an independently chosen approximation. -/
theorem source_twoLevel (m : ℕ) :
    numB (2*m) =
      ∑ r ∈ range (m/2+1), kernel (2*r) (m-2*r)*liftBlock (m/2) r := by
  rw [numB_unrolled]
  calc
    _ = ∑ j ∈ range (m+1), ∑ r ∈ range (m/2+1),
        if 2*r≤j then Z^j*Y^(m-j)*liftBlock (m/2) r else 0 := by
      apply sum_congr rfl
      intro j hj
      have hjm : j≤m := by have := mem_range.mp hj; omega
      rw [sourceBlock_twoLevel m j hjm,
        prefixNumerator_eq_blocks (m/2) (j/2) (by omega), Polynomial.sum_comp,
        mul_sum]
      change (∑ r ∈ range (j/2+1), Z^j*Y^(m-j)*liftBlock (m/2) r)=_
      rw [← halfRange_filter m j hjm, sum_filter]
    _ = ∑ r ∈ range (m/2+1), ∑ j ∈ range (m+1),
        if 2*r≤j then Z^j*Y^(m-j)*liftBlock (m/2) r else 0 := by
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro r hr
      have hrm : 2*r≤m := by have := mem_range.mp hr; omega
      rw [← suffix_kernel m (2*r) hrm, sum_mul]
      apply sum_congr rfl
      intro j hj
      by_cases hrj : 2*r≤j
      · simp [hrj]
      · simp [hrj]

/-- The same lower blocks occur in the exact final smoothing term. -/
theorem smoothing_twoLevel (m : ℕ) :
    Z^m*(numB m).comp (X^2) =
      ∑ r ∈ range (m/2+1), Z^m*liftBlock (m/2) r := by
  rw [numB_even_part m, numB_unrolled, Polynomial.sum_comp, mul_sum] <;> rfl

/-- The pre-fill geometric part divided by the common first binary factor.
It is defined by an explicit positive sum, not by division. -/
def lowerGeom (m : ℕ) : ℤ[X] :=
  ∑ r ∈ range (m/2+1),
    if 2*r<m then kernel (2*r) (m-1-2*r)*liftBlock (m/2) r else 0

lemma lowerGeom_nonneg (m k : ℕ) : 0 ≤ (lowerGeom m).coeff k := by
  unfold lowerGeom
  rw [finsetSum_coeff]
  apply sum_nonneg
  intro r hr
  split_ifs
  · exact coeff_mul_nonneg _ _ (kernel_nonneg _ _) (liftBlock_nonneg _ _) _
  · simp

lemma kernel_minus_top (m a : ℕ) (ha : a≤m) :
    kernel a (m-a)-Z^m =
      if a<m then Y*kernel a (m-1-a) else 0 := by
  by_cases h : a<m
  · rw [if_pos h, show m-a=m-1-a+1 by omega, kernel_reverse_step,
      show a+(m-1-a)+1=m by omega]
    ring
  · have he : a=m := by omega
    subst a
    simp [kernel, pairSum]

/-- Exact joint decomposition of the source and its two recurrence
summands in terms of the SAME lower source blocks. -/
theorem source_minus_smoothing (m : ℕ) :
    numB (2*m)-Z^m*(numB m).comp (X^2)=Y*lowerGeom m := by
  rw [source_twoLevel, smoothing_twoLevel, ← sum_sub_distrib, lowerGeom, mul_sum]
  apply sum_congr rfl
  intro r hr
  have hrm : 2*r≤m := by have := mem_range.mp hr; omega
  rw [← sub_mul, kernel_minus_top m (2*r) hrm]
  split_ifs <;> simp [mul_assoc]

theorem geometric_twoLevel (m : ℕ) (hm : 1≤m) :
    jump (m-1)*numB (2*(m-1))=Y*lowerGeom m := by
  have h := numB_even_recurrence (m-1)
  rw [show 2*(m-1)+2=2*m by omega, show m-1+1=m by omega] at h
  have he : (1+X)^(2*m : ℕ)=Z^m := by rw [Z, ← pow_mul]
  rw [he] at h
  calc
    _ = numB (2*m)-Z^m*(numB m).comp (X^2) := by rw [h]; ring
    _ = _ := source_minus_smoothing m

def firstRemainder (m : ℕ) : ℤ[X] := numB (2*m)-Z*lowerGeom m

lemma kernel_minus_front (m a : ℕ) (ha : a≤m) :
    kernel a (m-a) - (if a<m then Z*kernel a (m-1-a) else 0) =
      Z^a*Y^(m-a) := by
  by_cases h : a<m
  · rw [if_pos h, show m-a=m-1-a+1 by omega, kernel_forward_step]
    ring
  · have he : a=m := by omega
    subst a
    simp [kernel, pairSum]

/-- The full positive remainder of the first fill has its own exact
two-level expansion. No coefficientwise inequality or residual shape
hypothesis is needed to establish this identity. -/
theorem firstRemainder_twoLevel (m : ℕ) :
    firstRemainder m =
      ∑ r ∈ range (m/2+1), Z^(2*r)*Y^(m-2*r)*liftBlock (m/2) r := by
  rw [firstRemainder, source_twoLevel, lowerGeom, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r hr
  have hrm : 2*r≤m := by have := mem_range.mp hr; omega
  have he : Z*(if 2*r<m then kernel (2*r) (m-1-2*r)*liftBlock (m/2) r else 0)=
      (if 2*r<m then Z*kernel (2*r) (m-1-2*r) else 0)*liftBlock (m/2) r := by
    split_ifs <;> simp [mul_assoc]
  rw [he, ← sub_mul, kernel_minus_front m (2*r) hrm]

theorem firstRemainder_nonneg (m k : ℕ) : 0 ≤ (firstRemainder m).coeff k := by
  rw [firstRemainder_twoLevel, finsetSum_coeff]
  apply sum_nonneg
  intro r hr
  apply coeff_mul_nonneg
  · exact coeff_mul_nonneg _ _ (coeff_pow_nonneg _ Z_nonneg _) (coeff_pow_nonneg _ Y_nonneg _)
  · exact liftBlock_nonneg _ _

lemma liftBlock_expansion (h r : ℕ) :
    liftBlock h r = (tailFactor h r).comp (X^2)*Y^(2*r)*(numB r).comp (X^4) := by
  unfold liftBlock sourceBlock Y
  simp only [mul_comp, pow_comp, add_comp, one_comp, X_comp, comp_assoc, ← pow_mul] <;> norm_num

/-- A large exact common factor in the first filled remainder. This
descends the sparse part of the recurrence by a whole dyadic level. -/
theorem firstRemainder_factor (m : ℕ) :
    firstRemainder m = Y^m *
      (∑ r ∈ range (m/2+1), Z^(2*r)*(tailFactor (m/2) r).comp (X^2)*
        (numB r).comp (X^4)) := by
  rw [firstRemainder_twoLevel, mul_sum]
  apply sum_congr rfl
  intro r hr
  have hrm : 2*r≤m := by have := mem_range.mp hr; omega
  rw [liftBlock_expansion]
  calc
    _ = (Y^(m-2*r)*Y^(2*r))*
          (Z^(2*r)*(tailFactor (m/2) r).comp (X^2)*(numB r).comp (X^4)) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hrm]

theorem source_filled_identity (m : ℕ) :
    numB (2*m)=Z*lowerGeom m+firstRemainder m := by
  unfold firstRemainder
  ring

/-- The identical outer-degree cross bound applies to all source blocks
before the lower-index shifts are inserted. This is the exact part of
the mixed problem discharged by the marked-pair ratio sandwich. -/
theorem source_kernel_cross (m r t i j : ℕ) (hr : 2*r ≤ m) (ht : 2*t ≤ m)
    (hi : 1 ≤ i) (hij : i ≤ j) :
    (kernel (2*r) (m-2*r)).coeff (i-1)*(kernel (2*t) (m-2*t)).coeff (j+1) ≤
      (kernel (2*r) (m-2*r)).coeff i*(kernel (2*t) (m-2*t)).coeff j :=
  kernel_cross _ _ _ _ i j (by omega) hi hij

end
end Swarm.BBFM7.MarkedPairs

#print axioms Swarm.BBFM7.MarkedPairs.source_twoLevel
#print axioms Swarm.BBFM7.MarkedPairs.geometric_twoLevel
#print axioms Swarm.BBFM7.MarkedPairs.firstRemainder_factor
#print axioms Swarm.BBFM7.MarkedPairs.source_kernel_cross
