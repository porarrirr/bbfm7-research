import Swarm.Contributions.BBFM7CompositionJointTransport

open Polynomial BinaryResearch
open Swarm.BBFM7.DirectSourceEdgeSlices
open Swarm.BBFM7.DirectSourceEdge (H source_coeff)
open Swarm.BBFM7.CompositionJointTransport

namespace Swarm.BBFM7.CompositionActualEdge
set_option maxHeartbeats 8000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-- The exact row-centered square identity eliminates the first-moment bound.
This generalizes the unit-center square payment of #405. -/
theorem centered_square_payment (t d c A J J2 W Q : ℚ)
    (ht : 0 ≤ t) (hd : 0 < d) (hA : 0 ≤ A)
    (hE : J2-2*c*J+c^2*A ≤ A*W)
    (hbudget : d*(t*W+(t+1)*Q) ≤ t*(d-t)*c^2) :
    t*A*J2+(t+1)*A^2*Q ≤ d*J^2 := by
  have hidentity :
      d*(d*J^2-(t*A*J2+(t+1)*A^2*Q)) =
        (d*J-t*c*A)^2 +
        A^2*(t*(d-t)*c^2-d*(t*W+(t+1)*Q)) +
        d*t*A*(A*W-(J2-2*c*J+c^2*A)) := by ring
  have hp : 0 ≤ d*(d*J^2-(t*A*J2+(t+1)*A^2*Q)) := by
    rw [hidentity]
    exact add_nonneg
      (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hbudget)))
      (mul_nonneg (mul_nonneg (mul_nonneg hd.le ht) hA) (sub_nonneg.mpr hE))
  apply (mul_le_mul_iff_left₀ hd).mp
  exact sub_nonneg.mp (by simpa only [mul_sub] using hp)

theorem actual_margin (M k : ℕ) (hM : 2048 ≤ M) (hk : 4 ≤ k) (hk' : k ≤ 99) :
    ((k:ℚ)+1)*coeff (H M) M (k-1)*coeff (H M) M (k+1) ≤
      ((k:ℚ)+3/5)*(coeff (H M) M k)^2 := by
  let A := coeff (H M) M (k-1)
  let B := coeff (H M) M k
  let D := coeff (H M) M (k+1)
  let J := joint (H M) M k 1
  let J2 := joint (H M) M k 2
  let S := 2*(M : ℚ)/(k : ℚ)
  let W := centerBudget k
  let Q := Swarm.BBFM7.CompositionSliceTransport.boundary k
  let d : ℚ := (k:ℚ)+3/5
  let c := rowCenter M k
  have hA : 0 ≤ A := coeff_nn M (k-1)
  have hB : 0 ≤ B := coeff_nn M k
  have hMq : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hMq' : (2048:ℚ) ≤ M := by exact_mod_cast hM
  have hkq : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hkq' : (k:ℚ) ≤ 99 := by exact_mod_cast hk'
  have hkq4 : (4:ℚ) ≤ k := by exact_mod_cast hk
  have hd : 0 < d := by dsimp [d]; positivity
  have hc0 : 0 ≤ rowCenter 2048 k := by
    norm_num [rowCenter] <;> linarith
  have hc : rowCenter 2048 k ≤ c := by
    dsimp [c,rowCenter]
    have hh : ((k:ℚ)-1)/(2*(M:ℚ)) ≤ ((k:ℚ)-1)/(2*(2048:ℚ)) := by
      apply (div_le_div_iff₀ (show 0 < 2*(M:ℚ) by positivity)
        (show 0 < 2*(2048:ℚ) by norm_num)).2
      nlinarith only [mul_nonneg (show 0 ≤ (k:ℚ)-1 by linarith)
        (show 0 ≤ 2*(M:ℚ)-2*2048 by linarith)]
    linarith only [hh]
  have hcSq : (rowCenter 2048 k)^2 ≤ c^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc)
      (add_nonneg (hc0.trans hc) hc0)]
  have hbudget : d*((k:ℚ)*W+((k:ℚ)+1)*Q) ≤ (k:ℚ)*(d-(k:ℚ))*c^2 := by
    calc
      _ ≤ (k:ℚ)*(3/5)*(rowCenter 2048 k)^2 := fixed_centered k hk hk'
      _ ≤ (k:ℚ)*(3/5)*c^2 := mul_le_mul_of_nonneg_left hcSq (by positivity)
      _ = _ := by dsimp [d]; ring
  have hJ : 0 ≤ S*J := by
    change 0 ≤ (2*(M:ℚ)/(k:ℚ))*joint (H M) M k 1
    rw [Swarm.BBFM7.DirectSourceEdgeAssembly.occupied_sum_eq M k (H M)
      (by omega) (by omega)]
    exact Finset.sum_nonneg (fun l _ => slice_nonneg _ (H_nn M) M k l)
  have hE : J2-2*c*J+c^2*A ≤ A*W := by
    change joint (H M) M k 2-2*rowCenter M k*joint (H M) M k 1+
      (rowCenter M k)^2*coeff (H M) M (k-1) ≤ _
    rw [← centered_error_identity (H M) M k]
    exact actual_joint_error M k hM hk hk'
  have hmain : (k:ℚ)*A*J2+((k:ℚ)+1)*A^2*Q ≤ d*J^2 :=
    centered_square_payment (k:ℚ) d c A J J2 W Q hkq.le hd hA hE hbudget
  have hmid : S*J ≤ B := middle_bound (H M) (H_nn M) M k (by omega) (by omega)
  have hnext : D ≤ S^2*((k:ℚ)/((k:ℚ)+1))*J2+S^2*A*Q := by
    exact (next_bound (H M) (H_nn M) M k (by omega) (by omega)).trans
      (add_le_add_right (actual_boundary M k hM hk hk') _)
  have hsq : (S*J)^2 ≤ B^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmid) (add_nonneg hB hJ)]
  change ((k:ℚ)+1)*A*D ≤ d*B^2
  calc
    _ ≤ (((k:ℚ)+1)*A)*(S^2*((k:ℚ)/((k:ℚ)+1))*J2+S^2*A*Q) :=
      mul_le_mul_of_nonneg_left hnext (mul_nonneg (by positivity) hA)
    _ = S^2*((k:ℚ)*A*J2+((k:ℚ)+1)*A^2*Q) := by
      field_simp [show (k:ℚ)+1 ≠ 0 by positivity] <;> ring
    _ ≤ S^2*(d*J^2) := mul_le_mul_of_nonneg_left hmain (sq_nonneg _)
    _ = d*(S*J)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq hd.le

/-- Quantitative direct-source edge: no envelope, coefficient table,
previous-row LC, or unverified scalar comparison in the statement. -/
theorem source_margin (M k : ℕ) (hM : 2048 ≤ M) (hk : 4 ≤ k) (hk' : k ≤ 99) :
    2*((numB (2*M)).coeff k)^2 ≤ 5*((k : ℤ)+1)*
      (((numB (2*M)).coeff k)^2 -
        (numB (2*M)).coeff (k-1)*(numB (2*M)).coeff (k+1)) := by
  have h := actual_margin M k hM hk hk'
  simp only [source_coeff] at h
  have hq : 2*(((numB (2*M)).coeff k : ℚ))^2 ≤ 5*((k : ℚ)+1)*
      ((((numB (2*M)).coeff k : ℚ))^2 -
        ((numB (2*M)).coeff (k-1) : ℚ)*((numB (2*M)).coeff (k+1) : ℚ)) := by
    nlinarith only [h]
  exact_mod_cast hq

theorem source_edge (M k : ℕ) (hM : 2048 ≤ M) (hk : 1 ≤ k) (hk' : k ≤ 99) :
    (numB (2*M)).coeff (k-1)*(numB (2*M)).coeff (k+1) ≤
      ((numB (2*M)).coeff k)^2 := by
  by_cases hsmall : k ≤ 3
  · exact Swarm.BBFM7.DirectSourceEdge.source_edge M k hM hk (by omega)
  · have h := source_margin M k hM (by omega) hk'
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg
      (show 0 < 5*((k : ℤ)+1) by positivity) (sub_neg.mpr hn)
    exact (not_lt_of_ge ((mul_nonneg (by norm_num : (0:ℤ) ≤ 2) (sq_nonneg _)).trans h)) hneg

end Swarm.BBFM7.CompositionActualEdge

#print axioms Swarm.BBFM7.CompositionActualEdge.source_margin
#print axioms Swarm.BBFM7.CompositionActualEdge.source_edge
