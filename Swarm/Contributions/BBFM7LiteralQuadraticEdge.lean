import Swarm.Contributions.BBFM7JointEdgeAssembly
import Swarm.Contributions.BBFM7SmallCoreEdge

/-! The joint edge budget applied to the actual positive core, with the
exact coefficient equality and all block-envelope hypotheses proved. -/

open Finset Polynomial BinaryResearch BinaryShape
open Swarm.BBFM7.PositiveCore (core core_nn)
open Swarm.BBFM7.UniformEdge (tailHalf tailHalf_bound halfBlock_bound sum_even_range)

namespace Swarm.BBFM7.LiteralQuadraticEdge
open Swarm.BBFM7.LiteralEdgeMoments (C sourceWeight)
open Swarm.BBFM7.JointEdgeLeading (T)
open Swarm.BBFM7.JointEdgeAssembly (BlockEnvelope)

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable def H (M s l : ℕ) : ℚ :=
  ((tailHalf (M+1) (s+1) * numB (s+1)).coeff l : ℤ)

lemma half_zero (m j : ℕ) : (tailHalf m j).coeff 0 = 1 := by
  unfold tailHalf
  rw [coeff_zero_eq_eval_zero, eval_prod]
  apply prod_eq_one
  intro i hi
  rw [← coeff_zero_eq_eval_zero, uniform_coeff]
  simp [jumpLength_pos i]

theorem envelope (M : ℕ) : BlockEnvelope M sourceWeight (H M) := by
  constructor
  · intro s l
    unfold H
    exact_mod_cast (coeff_mul_nonneg _ _
      (fun z => (tailHalf_bound (M+1) (s+1) z).1)
      (numB_nonneg (s+1)) l)
  · intro s
    unfold H sourceWeight
    rw [mul_coeff_zero, half_zero, one_mul, numB_coeff_zero]
  · intro s hs l
    unfold H T sourceWeight
    have h := halfBlock_bound (M+1) (s+1) (by omega) l
    have hq : (((tailHalf (M+1) (s+1) * numB (s+1)).coeff l : ℤ) : ℚ) ≤
        (b (s+1) : ℚ) * ((2*(M+1) : ℕ) : ℚ)^l := by
      exact_mod_cast h
    push_cast at hq
    simpa only [mul_comm] using hq

/-- The literal equality, not just the one-sided block majorant. -/
theorem block_coeff (M s r : ℕ) :
    (SmallCoreEdge.block (M+1) s).coeff r =
      ∑ l ∈ range (r/2+1),
        (tailHalf (M+1) (s+1) * numB (s+1)).coeff l *
          ((2*s).choose (r-2*l) : ℤ) := by
  calc
    _ = ∑ i ∈ range (r+1), if 2 ∣ i then
        (tailHalf (M+1) (s+1) * numB (s+1)).coeff (i/2) *
          ((2*s).choose (r-i) : ℤ) else 0 := by
      rw [SmallCoreEdge.block_half, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply sum_congr rfl
      intro i hi
      rw [comp_square_coeff, coeff_one_add_X_pow]
      by_cases hd : 2 ∣ i <;> simp [hd]
    _ = _ := by
      rw [← sum_even_range r (fun l =>
        (tailHalf (M+1) (s+1) * numB (s+1)).coeff l *
          ((2*s).choose (r-2*l) : ℤ))]
      apply sum_congr rfl
      intro i hi
      by_cases hd : 2 ∣ i
      · simp [hd, show 2*(i/2)=i by omega]
      · simp [hd]

theorem core_coeff (M r : ℕ) :
    JointEdgeSlices.coeff (H M) M r = ((core (M+1)).coeff r : ℚ) := by
  unfold JointEdgeSlices.coeff JointEdgeSlices.slice H LiteralEdgeMoments.C
  rw [SmallCoreEdge.core_unrolled, finsetSum_coeff]
  push_cast
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  exact_mod_cast (block_coeff M s r).symm

/-- No envelope or previous-row hypothesis remains: the exact core has
relative Turan margin at least 1/(32(k+1)) throughout the quadratic edge. -/
theorem core_margin_exact (M k : ℕ) (hk : 11 ≤ k) (hM : 4*(k+2)^2 ≤ M) :
    ((core (M+1)).coeff k)^2 ≤
      32*((k : ℤ)+1)*(((core (M+1)).coeff k)^2 -
        (core (M+1)).coeff (k-1)*(core (M+1)).coeff (k+1)) := by
  have h := JointEdgeAssembly.literal_edge_margin M k hk hM (H M) (envelope M)
  simp only [core_coeff] at h
  have hq : (((core (M+1)).coeff k : ℚ))^2 ≤
      32*((k : ℚ)+1)*((((core (M+1)).coeff k : ℚ))^2 -
        ((core (M+1)).coeff (k-1) : ℚ)*((core (M+1)).coeff (k+1) : ℚ)) := by
    nlinarith only [h]
  exact_mod_cast hq

/-- A direct instance of the target global positive-core margin constant.
The domain grows with the source row; there is no finite row cutoff. -/
theorem core_margin_global_constant (M k : ℕ) (hk : 11 ≤ k)
    (hM : 4*(k+2)^2 ≤ M) :
    ((core (M+1)).coeff k)^2 ≤
      (2:ℤ)^31*((M : ℤ)+1)^2*(((core (M+1)).coeff k)^2 -
        (core (M+1)).coeff (k-1)*(core (M+1)).coeff (k+1)) := by
  let d := ((core (M+1)).coeff k)^2 -
    (core (M+1)).coeff (k-1)*(core (M+1)).coeff (k+1)
  have h : ((core (M+1)).coeff k)^2 ≤ 32*((k : ℤ)+1)*d :=
    core_margin_exact M k hk hM
  have hd : 0 ≤ d := by
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg
      (show 0 < 32*((k : ℤ)+1) by positivity) hn
    exact (not_lt_of_ge ((sq_nonneg _).trans h)) hneg
  have hMi : 4*((k : ℤ)+2)^2 ≤ (M : ℤ) := by exact_mod_cast hM
  have hkM : (k : ℤ)+1 ≤ (M : ℤ)+1 := by
    nlinarith only [hMi, sq_nonneg (k : ℤ), show 0 ≤ (k : ℤ) by positivity]
  have hscale : 32*((k : ℤ)+1) ≤ (2:ℤ)^31*((M : ℤ)+1)^2 := by
    norm_num
    nlinarith only [hkM, sq_nonneg (M : ℤ), show 0 ≤ (M : ℤ) by positivity]
  exact h.trans (mul_le_mul_of_nonneg_right hscale hd)

end Swarm.BBFM7.LiteralQuadraticEdge

#print axioms Swarm.BBFM7.LiteralQuadraticEdge.core_margin_exact
#print axioms Swarm.BBFM7.LiteralQuadraticEdge.core_margin_global_constant
