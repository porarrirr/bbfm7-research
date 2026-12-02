import Swarm.Contributions.BBFM7MarkedPairSource

open Polynomial Finset BinaryResearch

namespace Swarm.BBFM7.MarkedPairs

noncomputable section

/-- For a fixed lower coefficient index, the exact source weights give
a nonnegative mixture of equal-degree outer kernels. -/
def slice (m u : ℕ) : ℤ[X] :=
  ∑ r ∈ range (m/2+1),
    C ((sourceBlock (m/2) r).coeff u)*kernel (2*r) (m-2*r)

theorem slice_nonneg (m u k : ℕ) : 0 ≤ (slice m u).coeff k := by
  unfold slice
  rw [finsetSum_coeff]
  apply sum_nonneg
  intro r hr
  rw [coeff_C_mul]
  exact mul_nonneg (sourceBlock_nonneg _ _ _) (kernel_nonneg _ _ _)

/-- All unshifted source slices are strongly synchronized, for all lower
indices simultaneously; no LC assumption on the lower blocks is used. -/
theorem slice_cross (m u v i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    (slice m u).coeff (i-1)*(slice m v).coeff (j+1) ≤
      (slice m u).coeff i*(slice m v).coeff j := by
  unfold slice
  simp only [finsetSum_coeff, coeff_C_mul]
  simp_rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro r hr
  apply sum_le_sum
  intro t ht
  have hrm : 2*r ≤ m := by have := mem_range.mp hr; omega
  have htm : 2*t ≤ m := by have := mem_range.mp ht; omega
  have h := source_kernel_cross m r t i j hrm htm hi hij
  have hw := mul_nonneg (sourceBlock_nonneg (m/2) r u)
    (sourceBlock_nonneg (m/2) t v)
  have hs := mul_le_mul_of_nonneg_left h hw
  nlinarith only [hs]

theorem slice_logconcave (m u : ℕ) : CoeffLogConcave (slice m u) := by
  intro k hk
  simpa only [pow_two] using slice_cross m u u k k hk le_rfl

/-- In the actual shifted source, the orientation in which the left
factor has the larger lower shift is always controlled, away from the
left support boundary. The opposite orientation is not asserted. -/
theorem shifted_slice_one_sided (m k u v : ℕ) (huv : u ≤ v) (hk : 2*v < k) :
    (slice m v).coeff (k-2*v-1)*(slice m u).coeff (k-2*u+1) ≤
      (slice m v).coeff (k-2*v)*(slice m u).coeff (k-2*u) :=
  slice_cross m v u (k-2*v) (k-2*u) (by omega) (by omega)

/-- Exact algebraic relation between the original source, smoothing
summand, and the positive first-fill remainder. -/
theorem source_marked_identity (m : ℕ) :
    C (2 : ℤ)*X*numB (2*m) =
      Z*(Z^m*(numB m).comp (X^2))-Y*firstRemainder m := by
  have hs : Z^m*(numB m).comp (X^2)=numB (2*m)-Y*lowerGeom m := by
    calc
      _ = numB (2*m)-(numB (2*m)-Z^m*(numB m).comp (X^2)) := by ring
      _ = _ := by rw [source_minus_smoothing]
  rw [← Z_sub_Y, hs, firstRemainder]
  ring

end
end Swarm.BBFM7.MarkedPairs

#print axioms Swarm.BBFM7.MarkedPairs.slice_cross
#print axioms Swarm.BBFM7.MarkedPairs.shifted_slice_one_sided
#print axioms Swarm.BBFM7.MarkedPairs.source_marked_identity
