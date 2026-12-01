import Swarm.Contributions.BBFM7CompositionEdgeMoments

/-! Source-level edge through k=99, the exact endpoint needed by the
shift-four coverage in #348. All row parameters are unbounded above.
Only the already verified 96 rational budget cases from #297 enter. -/

open Finset
open Swarm.BBFM7.LiteralEdgeMoments
open Swarm.BBFM7.DirectSourceEdgeBudget
open Swarm.BBFM7.DirectSourceEdgeSlices
open Swarm.BBFM7.DirectSourceEdgeAssembly (BlockEnvelope leading_upper_step coeff_nonneg)
open Swarm.BBFM7.CompositionEdge (weight)
open Swarm.BBFM7.CompositionSliceTransport
open Swarm.BBFM7.CompositionEdgeMoments

namespace Swarm.BBFM7.CompositionSourceEdge99

set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem parity_boundary99 (M k : ℕ) (hk : 4 ≤ k) (hM : 2048 ≤ M) (hk' : k ≤ 99)
    (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hmono : Monotone w)
    (H : ℕ → ℕ → ℚ) (env : BlockEnvelope M w H)
    (hmajor : ∀ s ≤ M, ∀ l, H s l ≤ multi M l*w s) :
    slice H M (k+1) (count k) ≤
      (2*(M : ℚ)/(k : ℚ))^2*coeff H M (k-1)*CompositionEdge.boundary 2048 k := by
  let S := 2*(M : ℚ)/(k : ℚ)
  have hkq : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hMq : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have he : count k=(k+1)/2 := by unfold count; omega
  have hs := leading_upper_step M (k-1) w hw
  rw [show k-1+1=k by omega, Nat.cast_sub (show 1 ≤ k by omega)] at hs
  have hs' : leading w M k ≤ S*leading w M (k-1) := by
    convert hs using 1
    · dsimp [S]
      ring
  have ht := leading_upper_step M k w hw
  have hscale : 2*(M : ℚ)/((k : ℚ)+1) ≤ S := by
    dsimp [S]
    apply (div_le_div_iff₀ (by positivity) hkq).2
    nlinarith only [hMq.le]
  have hL := leading_le_coeff M (k-1) w H env
  have hnext : leading w M (k+1) ≤ S^2*coeff H M (k-1) := by
    calc
      _ ≤ (2*(M : ℚ)/((k : ℚ)+1))*leading w M k := ht
      _ ≤ S*leading w M k := mul_le_mul_of_nonneg_right hscale (leading_nonneg w hw M k)
      _ ≤ S*(S*leading w M (k-1)) := mul_le_mul_of_nonneg_left hs' hS
      _ = S^2*leading w M (k-1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (sq_nonneg _)
  have hwt : 0 ≤ weight 2048 (k+1) (count k) :=
    weight_nonneg (k+1) (count k) (by omega) (by rw [he]; omega)
  calc
    _ ≤ multi M (count k)*leading w M (k+1-2*count k) :=
      slice_comp_upper M (k+1) (count k) w H hmajor
    _ ≤ weight 2048 (k+1) (count k)*leading w M (k+1) :=
      composition_drop w hw hmono M (k+1) (count k) hM (by omega)
        (by rw [he]; omega)
    _ ≤ weight 2048 (k+1) (count k)*(S^2*coeff H M (k-1)) :=
      mul_le_mul_of_nonneg_left hnext hwt
    _ = _ := by unfold CompositionEdge.boundary; rw [he]; ring


theorem edge_margin99 (M k : ℕ) (hk : 4 ≤ k) (hM : 2048 ≤ M) (hk' : k ≤ 99)
    (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hmono : Monotone w)
    (H : ℕ → ℕ → ℚ) (env : BlockEnvelope M w H)
    (hmajor : ∀ s ≤ M, ∀ l, H s l ≤ multi M l*w s) :
    ((k : ℚ)+1)*coeff H M (k-1)*coeff H M (k+1) ≤
      ((k : ℚ)+1-1/32)*(coeff H M k)^2 := by
  let A := coeff H M (k-1)
  let B := coeff H M k
  let D := coeff H M (k+1)
  let J := joint H M k 1
  let J2 := joint H M k 2
  let S := 2*(M : ℚ)/(k : ℚ)
  let W := CompositionEdge.varianceBudget 2048 k
  let Q := CompositionEdge.boundary 2048 k
  let m := CompositionEdge.meanLower 2048 k
  have hfixed := CompositionEdge.fixed2048 k hk hk'
  have hm : 0 ≤ m := hfixed.1.le
  have hpay : (k : ℚ)*W+((k : ℚ)+1)*Q ≤ (1-1/32)*m^2 := by
    dsimp [W,Q,m]
    convert hfixed.2 using 1
    ring
  have hA : 0 ≤ A := coeff_nonneg M (k-1) H env.nonneg
  have hB : 0 ≤ B := coeff_nonneg M k H env.nonneg
  have hMq : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hkq : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hmean : m*A ≤ J := joint_mean_lower99 M k hM hk hk' w hw hmono H env hmajor
  have hJ : 0 ≤ J := (mul_nonneg hm hA).trans hmean
  have hJsq : m^2*A^2 ≤ J^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmean)
      (show 0 ≤ J+m*A from add_nonneg hJ (mul_nonneg hm hA))]
  have hvar : A*J2-J^2 ≤ A^2*W := by
    calc
      _ ≤ A*error H M k := centered_payment H M k
      _ ≤ A*(A*W) := mul_le_mul_of_nonneg_left
        (joint_error99 M k hM hk hk' w hw hmono H env hmajor) hA
      _ = _ := by ring
  have hmid : S*J ≤ B := middle_bound H env.nonneg M k ((show 0 < M by omega)) (by omega)
  have hnext : D ≤ S^2*((k : ℚ)/((k : ℚ)+1))*J2+S^2*A*Q := by
    exact (next_bound H env.nonneg M k ((show 0 < M by omega)) (by omega)).trans
      (add_le_add_right (parity_boundary99 M k hk hM hk' w hw hmono H env hmajor) _)
  have hbudget : (k : ℚ)*(A*J2-J^2)+((k : ℚ)+1)*A^2*Q ≤ (1-1/32)*J^2 := by
    calc
      _ ≤ (k : ℚ)*(A^2*W)+((k : ℚ)+1)*A^2*Q :=
        add_le_add_left (mul_le_mul_of_nonneg_left hvar hkq.le) _
      _ = A^2*((k : ℚ)*W+((k : ℚ)+1)*Q) := by ring
      _ ≤ A^2*((1-1/32)*m^2) := mul_le_mul_of_nonneg_left hpay (sq_nonneg _)
      _ = (1-1/32)*(m^2*A^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hJsq (by norm_num)
  have hmain : (k : ℚ)*A*J2+((k : ℚ)+1)*A^2*Q ≤
      ((k : ℚ)+1-1/32)*J^2 := by nlinarith only [hbudget]
  have hsq : (S*J)^2 ≤ B^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmid)
      (add_nonneg hB (mul_nonneg hS hJ))]
  have hcoef : 0 ≤ (k : ℚ)+1-1/32 := by linarith
  change ((k : ℚ)+1)*A*D ≤ ((k : ℚ)+1-1/32)*B^2
  calc
    _ ≤ (((k : ℚ)+1)*A)*(S^2*((k : ℚ)/((k : ℚ)+1))*J2+S^2*A*Q) :=
      mul_le_mul_of_nonneg_left hnext (mul_nonneg (by positivity) hA)
    _ = S^2*((k : ℚ)*A*J2+((k : ℚ)+1)*A^2*Q) := by field_simp
    _ ≤ S^2*(((k : ℚ)+1-1/32)*J^2) := mul_le_mul_of_nonneg_left hmain (sq_nonneg _)
    _ = ((k : ℚ)+1-1/32)*(S*J)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq hcoef


open Polynomial BinaryResearch
open Swarm.BBFM7.DirectSourceEdge (w w_nonneg w_mono H envelope source_coeff)

theorem source_margin99 (M k : ℕ) (hM : 2048 ≤ M) (hk : 4 ≤ k) (hk' : k ≤ 99) :
    ((numB (2*M)).coeff k)^2 ≤ 32*((k : ℤ)+1)*
      (((numB (2*M)).coeff k)^2 -
        (numB (2*M)).coeff (k-1)*(numB (2*M)).coeff (k+1)) := by
  have h := edge_margin99 M k hk hM hk' w w_nonneg w_mono (H M) (envelope M)
    (fun s hs l => CompositionSourceColumns.source_majorant M s l hs)
  simp only [source_coeff] at h
  have hq : (((numB (2*M)).coeff k : ℚ))^2 ≤ 32*((k : ℚ)+1)*
      ((((numB (2*M)).coeff k : ℚ))^2 -
        ((numB (2*M)).coeff (k-1) : ℚ)*((numB (2*M)).coeff (k+1) : ℚ)) := by
    nlinarith only [h]
  exact_mod_cast hq

/-- Direct original numerator, all m>=2048 and every k=1,...,99.
The endpoint is the low-row edge hypothesis of #348, not an assertion
about the remaining central or outer Fourier domains. -/
theorem source_edge99 (M k : ℕ) (hM : 2048 ≤ M) (hk : 1 ≤ k) (hk' : k ≤ 99) :
    (numB (2*M)).coeff (k-1)*(numB (2*M)).coeff (k+1) ≤
      ((numB (2*M)).coeff k)^2 := by
  by_cases hs : k ≤ 3
  · exact DirectSourceEdge.source_edge M k hM hk (by omega)
  · have h := source_margin99 M k hM (by omega) hk'
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg
      (show 0 < 32*((k : ℤ)+1) by positivity) (sub_neg.mpr hn)
    exact (not_lt_of_ge ((sq_nonneg _).trans h)) hneg

end Swarm.BBFM7.CompositionSourceEdge99

#print axioms Swarm.BBFM7.CompositionSourceEdge99.source_margin99
#print axioms Swarm.BBFM7.CompositionSourceEdge99.source_edge99
