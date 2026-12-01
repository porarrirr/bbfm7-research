import Swarm.Contributions.BBFM7DirectSourceEdgeAssembly
import Swarm.Contributions.BBFM7CubicEdge

open Finset Polynomial BinaryResearch BinaryShape
open Swarm.BBFM7.UniformEdge (tailHalf tailHalf_bound halfBlock_bound sourceBlock_half sum_even_range)

namespace Swarm.BBFM7.DirectSourceEdge
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Swarm.BBFM7.LiteralEdgeMoments (C)
open Swarm.BBFM7.DirectSourceEdgeBudget (T)
open Swarm.BBFM7.DirectSourceEdgeAssembly (BlockEnvelope)

noncomputable def w (s : ℕ) : ℚ := b s

lemma w_nonneg (s : ℕ) : 0 ≤ w s := by
  unfold w
  exact_mod_cast b_nonneg s

lemma w_mono : Monotone w := by
  intro i j hij
  unfold w
  exact_mod_cast b_mono hij

noncomputable def H (M s l : ℕ) : ℚ :=
  ((tailHalf M s * numB s).coeff l : ℤ)

lemma half_zero (M s : ℕ) : (tailHalf M s).coeff 0 = 1 := by
  unfold tailHalf
  rw [coeff_zero_eq_eval_zero, eval_prod]
  apply prod_eq_one
  intro i hi
  rw [← coeff_zero_eq_eval_zero, uniform_coeff]
  simp [jumpLength_pos i]

theorem envelope (M : ℕ) : BlockEnvelope M w (H M) := by
  constructor
  · intro s l
    unfold H
    exact_mod_cast (coeff_mul_nonneg _ _
      (fun z => (tailHalf_bound M s z).1) (numB_nonneg s) l)
  · intro s
    unfold H w
    rw [mul_coeff_zero, half_zero, one_mul, numB_coeff_zero]
  · intro s hs l
    unfold H w T
    have h := halfBlock_bound M s hs l
    have hq : (((tailHalf M s * numB s).coeff l : ℤ) : ℚ) ≤
        (b s : ℚ) * ((2*M : ℕ) : ℚ)^l := by
      exact_mod_cast h
    push_cast at hq
    simpa only [mul_comm] using hq

theorem block_coeff (M s r : ℕ) :
    (sourceBlock M s).coeff r =
      ∑ l ∈ range (r/2+1), (tailHalf M s * numB s).coeff l *
        ((2*s).choose (r-2*l) : ℤ) := by
  calc
    _ = ∑ i ∈ range (r+1), if 2 ∣ i then
        (tailHalf M s * numB s).coeff (i/2) * ((2*s).choose (r-i) : ℤ)
        else 0 := by
      rw [sourceBlock_half, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply sum_congr rfl
      intro i hi
      rw [comp_square_coeff, coeff_one_add_X_pow]
      by_cases hd : 2 ∣ i <;> simp [hd]
    _ = _ := by
      rw [← sum_even_range r (fun l =>
        (tailHalf M s * numB s).coeff l * ((2*s).choose (r-2*l) : ℤ))]
      apply sum_congr rfl
      intro i hi
      by_cases hd : 2 ∣ i
      · simp [hd, show 2*(i/2)=i by omega]
      · simp [hd]

theorem source_coeff (M r : ℕ) :
    DirectSourceEdgeSlices.coeff (H M) M r = ((numB (2*M)).coeff r : ℚ) := by
  unfold DirectSourceEdgeSlices.coeff DirectSourceEdgeSlices.slice H LiteralEdgeMoments.C
  rw [numB_unrolled, finsetSum_coeff]
  push_cast
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  exact_mod_cast (block_coeff M s r).symm

/-- Quantitative edge inequality for the original, unmodified source polynomial. -/
theorem source_margin (M k : ℕ) (hM : 2048 ≤ M) (hk : 4 ≤ k) (hk' : k ≤ 31) :
    ((numB (2*M)).coeff k)^2 ≤ 20*((k : ℤ)+1)*
      (((numB (2*M)).coeff k)^2 -
        (numB (2*M)).coeff (k-1)*(numB (2*M)).coeff (k+1)) := by
  have h := DirectSourceEdgeAssembly.edge_margin_2048 M k hk hM hk' w w_nonneg w_mono (H M) (envelope M)
  simp only [source_coeff] at h
  have hq : (((numB (2*M)).coeff k : ℚ))^2 ≤ 20*((k : ℚ)+1)*
      ((((numB (2*M)).coeff k : ℚ))^2 -
        ((numB (2*M)).coeff (k-1) : ℚ)*((numB (2*M)).coeff (k+1) : ℚ)) := by
    nlinarith only [h]
  exact_mod_cast hq

/-- All positive indices through 31 in every original row M ≥ 2048. -/
theorem source_edge (M k : ℕ) (hM : 2048 ≤ M) (hk : 1 ≤ k) (hk' : k ≤ 31) :
    (numB (2*M)).coeff (k-1)*(numB (2*M)).coeff (k+1) ≤
      ((numB (2*M)).coeff k)^2 := by
  by_cases hsmall : k ≤ 3
  · have hpow : 8*(k+2)^3 ≤ 2048 := by
      interval_cases k <;> norm_num
    exact (Swarm.BBFM7.UniformEdge.cubic_edge_even M k hk (hpow.trans hM)).le
  · have h := source_margin M k hM (by omega) hk'
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg
      (show 0 < 20*((k : ℤ)+1) by positivity) (sub_neg.mpr hn)
    exact (not_lt_of_ge ((sq_nonneg _).trans h)) hneg

end Swarm.BBFM7.DirectSourceEdge

#print axioms Swarm.BBFM7.DirectSourceEdge.source_margin
#print axioms Swarm.BBFM7.DirectSourceEdge.source_edge
