import Swarm.Contributions.BBFM7MarkedPairSource

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.MarkedPairs

namespace Swarm.BBFM7.PairedKernelSlope

set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false

/-- A lower coefficient-growth envelope which allows a nonnegative
convolution factor of arbitrary support and degree. -/
def Lower (d : ℤ) (P : ℤ[X]) : Prop :=
  ∀ k : ℕ, (d-(k : ℤ))*P.coeff k ≤ ((k : ℤ)+2)*P.coeff (k+1)

theorem lower_mul (d : ℤ) (P Q : ℤ[X])
    (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k)
    (h : Lower d P) : Lower d (P*Q) := by
  intro k
  rw [mul_comm P Q]
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ i ∈ range (k+1), (d-(k : ℤ))*(Q.coeff i*P.coeff (k-i)) :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ range (k+1), ((k : ℤ)+2)*(Q.coeff i*P.coeff (k+1-i)) := by
      apply sum_le_sum
      intro i hi
      have hik : i ≤ k := by have := mem_range.mp hi; omega
      have hc : ((k-i : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.sub_le k i
      have hl := mul_le_mul_of_nonneg_right
        (show d-(k : ℤ) ≤ d-((k-i : ℕ) : ℤ) by linarith) (hP (k-i))
      have hm := h (k-i)
      rw [show k-i+1=k+1-i by omega] at hm
      have hr := mul_le_mul_of_nonneg_right
        (show ((k-i : ℕ) : ℤ)+2 ≤ (k : ℤ)+2 by linarith) (hP (k+1-i))
      have ht := mul_le_mul_of_nonneg_left ((hl.trans hm).trans hr) (hQ i)
      convert ht using 1 <;> ring
    _ ≤ ∑ i ∈ range (k+1+1), ((k : ℤ)+2)*(Q.coeff i*P.coeff (k+1-i)) := by
      calc
        _ ≤ (∑ i ∈ range (k+1), ((k : ℤ)+2)*(Q.coeff i*P.coeff (k+1-i))) +
            ((k : ℤ)+2)*(Q.coeff (k+1)*P.coeff (k+1-(k+1))) :=
          le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg (hQ _) (hP _)))
        _ = _ := (sum_range_succ _ _).symm
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem kernel_lower (a s : ℕ) : Lower (2*((a : ℤ)+(s : ℤ))) (kernel a s) :=
  fun k => (kernel_ratio_sandwich a s k).1

/-- The lower geometric part consists exclusively of kernels of the
same outer degree. Neither log-concavity nor the induction hypothesis
is needed for the lower envelope. -/
theorem lowerGeom_lower (m : ℕ) : Lower (2*(m : ℤ)-2) (lowerGeom m) := by
  intro k
  unfold lowerGeom
  simp only [finsetSum_coeff, Finset.mul_sum]
  apply sum_le_sum
  intro r hr
  by_cases h : 2*r<m
  · simp only [if_pos h]
    have hd : ((2*r : ℕ) : ℤ)+((m-1-2*r : ℕ) : ℤ)=(m : ℤ)-1 := by omega
    have hk := kernel_lower (2*r) (m-1-2*r)
    have hk' : Lower (2*(m : ℤ)-2) (kernel (2*r) (m-1-2*r)) := by
      rw [hd] at hk
      convert hk using 1 <;> ring
    exact lower_mul _ _ _ (kernel_nonneg _ _) (liftBlock_nonneg _ _) hk' k
  · simp [h]

/-- Unconditional all-index ratio lower bound for the literal geometric
summand in the terminal slope obstruction. -/
theorem geometric_lower (m : ℕ) (hm : 1 ≤ m) :
    Lower (2*(m : ℤ)-2) (jump (m-1)*numB (2*(m-1))) := by
  rw [geometric_twoLevel m hm, mul_comm Y (lowerGeom m)]
  exact lower_mul _ _ _ (lowerGeom_nonneg m) Y_nonneg (lowerGeom_lower m)

theorem geometric_lower_adjacent (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    let A := jump (m-1)*numB (2*(m-1))
    (2*(m : ℤ)-(k : ℤ)-1)*A.coeff (k-1) ≤ ((k : ℤ)+1)*A.coeff k := by
  have h := geometric_lower m hm (k-1)
  rw [Nat.sub_add_cancel hk, Nat.cast_sub hk, Nat.cast_one] at h
  convert h using 1 <;> ring

end Swarm.BBFM7.PairedKernelSlope

#print axioms Swarm.BBFM7.PairedKernelSlope.geometric_lower
#print axioms Swarm.BBFM7.PairedKernelSlope.geometric_lower_adjacent
