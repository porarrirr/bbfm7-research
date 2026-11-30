import Swarm.Contributions.BBFM7SourceGrowth
import Swarm.Contributions.BBFM7DoublePCStructure

/-!
# Aggregate lower ratio envelope from the genuine block lag

This module combines the pointwise binomial-mask lower ratios with the
weighted lag estimate.  It is the coefficient-level input to the growing
slope-proximity region; it does not yet assemble the real-valued ratio
bound or the terminal slope inequality.
-/

open Polynomial Finset BinaryResearch BinaryShape
open Swarm.BBFM7.BlockLag Swarm.BBFM7.SourceGrowth

namespace Swarm.BBFM7.AggregateLagEnvelope

/-- Pointwise binomial lower ratios, summed over all lower source blocks. -/
theorem lower_ratio_sum (m t : ℕ) (ht : 1 ≤ t) :
    (∑ i ∈ range m, (2*(i : ℤ)-((t : ℤ)-1))*(sourceBlock m i).coeff (t-1)) ≤
      (t : ℤ)*(∑ i ∈ range m, (sourceBlock m i).coeff t) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hblk := block_lower m i (t-1)
  have ht1 : t-1+1 = t := by omega
  have hcast : (((t-1 : ℕ) : ℤ)) = (t : ℤ)-1 := by omega
  rw [ht1,hcast] at hblk
  have hcast2 : (t : ℤ)-1+1 = (t : ℤ) := by ring
  rw [hcast2] at hblk
  exact hblk

/-- The same sum written as a binomial-scale term minus twice the lag moment. -/
theorem lower_ratio_sum_eq (m t : ℕ) :
    (∑ i ∈ range m, (2*(i : ℤ)-((t : ℤ)-1))*(sourceBlock m i).coeff (t-1)) =
      (2*(m : ℤ)-(t : ℤ)+1)*(∑ i ∈ range m, (sourceBlock m i).coeff (t-1)) -
        2*(∑ i ∈ range m, ((m : ℤ)-(i : ℤ))*(sourceBlock m i).coeff (t-1)) := by
  calc
    (∑ i ∈ range m, (2*(i : ℤ)-((t : ℤ)-1))*(sourceBlock m i).coeff (t-1))
        = ∑ i ∈ range m,
          ((2*(m : ℤ)-(t : ℤ)+1)*(sourceBlock m i).coeff (t-1) -
            2*(((m : ℤ)-(i : ℤ))*(sourceBlock m i).coeff (t-1))) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (2*(m : ℤ)-(t : ℤ)+1)*(∑ i ∈ range m, (sourceBlock m i).coeff (t-1)) -
        2*(∑ i ∈ range m, ((m : ℤ)-(i : ℤ))*(sourceBlock m i).coeff (t-1)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Quantitative lower envelope of the aggregate ratio.  In ratio form this is
`t*A_t/A_(t-1) ≥ 2m-t+1-4m/(t-1)-16`, but the statement avoids division and
coefficient positivity. -/
theorem aggregate_lower_envelope (m t : ℕ) (ht : 2 ≤ t)
    (htc : t-1 ≤ center (2*m))
    (hpc : ∀ i : ℕ, 6 ≤ i → i < m → Even i →
      PowerConcave (2*(i : ℤ)-1) (numB i)) :
    (((t : ℤ)-1)*(2*(m : ℤ)-(t : ℤ)+1) -
        2*(2*(m : ℤ)+8*((t : ℤ)-1))) *
        (∑ i ∈ range m, (sourceBlock m i).coeff (t-1)) ≤
      ((t : ℤ)-1)*(t : ℤ)*(∑ i ∈ range m, (sourceBlock m i).coeff t) := by
  let A : ℤ := ∑ i ∈ range m, (sourceBlock m i).coeff (t-1)
  let M : ℤ := ∑ i ∈ range m, ((m : ℤ)-(i : ℤ))*(sourceBlock m i).coeff (t-1)
  let T : ℤ := ∑ i ∈ range m, (sourceBlock m i).coeff t
  have hsum := lower_ratio_sum m t (by omega)
  rw [lower_ratio_sum_eq m t] at hsum
  change (2*(m : ℤ)-(t : ℤ)+1)*A - 2*M ≤ (t : ℤ)*T at hsum
  have hz : 0 ≤ (t : ℤ)-1 := by omega
  have hscaled := mul_le_mul_of_nonneg_left hsum hz
  have hlag := source_block_lag m (t-1) (by omega) htc hpc
  have hcast : (((t-1 : ℕ) : ℤ)) = (t : ℤ)-1 := by omega
  rw [hcast] at hlag
  change ((t : ℤ)-1)*M ≤ (2*(m : ℤ)+8*((t : ℤ)-1))*A at hlag
  nlinarith only [hscaled,hlag]

#print axioms aggregate_lower_envelope

end Swarm.BBFM7.AggregateLagEnvelope
