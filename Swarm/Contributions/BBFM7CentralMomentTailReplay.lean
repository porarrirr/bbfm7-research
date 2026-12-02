import Swarm.Contributions.BBFM7CentralUnconditionalCurvature

/-!
# Generating-function tail compression for actual central envelopes

The signed curvature inequality outside a finite central window can be
certified at two scalar evaluations of the *same* tilted polynomial.
Neither log-concavity nor coefficient monotonicity is assumed. Interior
comparisons use raw weight/mass intervals, with no normalized division.
See the companion note for the full external replay; this module is the
mathematical bridge, not an assertion that the finite checks have run in Lean.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.CentralUnconditionalCurvature
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss
open scoped BigOperators

namespace Swarm.BBFM7.CentralMomentTailReplay

noncomputable section

lemma coeffZ_nn (A : ℝ[X]) (hA : ∀ n, 0 ≤ A.coeff n) (j : ℤ) :
    0 ≤ coeffZ A j := by
  unfold coeffZ
  split_ifs
  · exact hA _
  · exact le_rfl

private lemma coeffZ_indicator (A : ℝ[X]) (j : ℤ) :
    coeffZ A j = ∑ i ∈ A.support, if (i : ℤ) = j then A.coeff i else 0 := by
  classical
  by_cases hj : 0 ≤ j
  · rw [coeffZ, ite_eq_left hj]
    have heq (i : ℕ) : ((i : ℤ) = j) ↔ i = j.toNat := by omega
    simp_rw [heq]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · exact Polynomial.notMem_support_iff.mp hm
  · rw [coeffZ, ite_eq_right hj]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hi : (i : ℤ) ≠ j := by omega
    simp [hi]

/-- The two neighboring masses are disjoint: no factor two is lost. -/
lemma weighted_pair_le_eval (A : ℝ[X]) (hA : ∀ n, 0 ≤ A.coeff n)
    (r c : ℝ) (hr : 0 ≤ r) (i j : ℤ) (hij : i ≠ j)
    (hi : 0 ≤ i → c ≤ r ^ i.toNat) (hj : 0 ≤ j → c ≤ r ^ j.toNat) :
    c * (coeffZ A i + coeffZ A j) ≤ A.eval r := by
  classical
  rw [coeffZ_indicator A i, coeffZ_indicator A j, ← Finset.sum_add_distrib,
    Finset.mul_sum, Polynomial.eval_eq_sum, Polynomial.sum_def]
  apply Finset.sum_le_sum
  intro n _
  by_cases hni : (n : ℤ) = i
  · have hnj : (n : ℤ) ≠ j := fun h => hij (hni.symm.trans h)
    rw [ite_eq_left hni, ite_eq_right hnj, add_zero]
    have hp := hi (by omega)
    have hn : i.toNat = n := by omega
    rw [hn] at hp
    calc
      c * A.coeff n ≤ r ^ n * A.coeff n :=
        mul_le_mul_of_nonneg_right hp (hA n)
      _ = A.coeff n * r ^ n := mul_comm _ _
  · by_cases hnj : (n : ℤ) = j
    · rw [ite_eq_right hni, ite_eq_left hnj, zero_add]
      have hp := hj (by omega)
      have hn : j.toNat = n := by omega
      rw [hn] at hp
      calc
        c * A.coeff n ≤ r ^ n * A.coeff n :=
          mul_le_mul_of_nonneg_right hp (hA n)
        _ = A.coeff n * r ^ n := mul_comm _ _
    · simp only [ite_eq_right hni, ite_eq_right hnj, add_zero, mul_zero]
      exact mul_nonneg (hA n) (pow_nonneg hr _)

lemma eval_tilted_at (P : ℤ[X]) (y r : ℝ) :
    (tiltedPoly P y).eval r = polyMass (tiltedPoly P (y * r)) := by
  simp [tiltedPoly, polyMass, Polynomial.eval_comp]

/-- One exact generating-function evaluation certifies the whole left tail. -/
theorem left_tail (A : ℝ[X]) (hA : ∀ n, 0 ≤ A.coeff n)
    (r B R2 xi : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hB : 0 ≤ B) (hm : 0 ≤ polyMass A) (L : ℤ) (hL : (L : ℝ) ≤ xi)
    (hpay : A.eval r ≤ r ^ (L + 1).toNat *
      (polyMass A * B * (((L : ℝ) - xi) ^ 2 - R2)))
    (j : ℤ) (hj : j ≤ L) :
    polyMass A * B * (R2 - ((j : ℝ) - xi) ^ 2) ≤ second (coeffZ A) j := by
  have hp := weighted_pair_le_eval A hA r (r ^ (L + 1).toNat) hr.le
    (j - 1) (j + 1) (by omega)
    (fun _ => pow_le_pow_of_le_one hr.le hr1 (by omega))
    (fun _ => pow_le_pow_of_le_one hr.le hr1 (by omega))
  have hpair := (mul_le_mul_iff_of_pos_left (pow_pos hr (L + 1).toNat)).mp
    (hp.trans hpay)
  have hj' : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hj
  have hsq : ((L : ℝ) - xi) ^ 2 ≤ ((j : ℝ) - xi) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hj')
      (show 0 ≤ 2 * xi - (L : ℝ) - (j : ℝ) by linarith)]
  calc
    polyMass A * B * (R2 - ((j : ℝ) - xi) ^ 2) ≤
        polyMass A * B * (R2 - ((L : ℝ) - xi) ^ 2) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hsq R2) (mul_nonneg hm hB)
    _ = -(polyMass A * B * (((L : ℝ) - xi) ^ 2 - R2)) := by ring
    _ ≤ -(coeffZ A (j - 1) + coeffZ A (j + 1)) := neg_le_neg hpair
    _ ≤ second (coeffZ A) j := by
      unfold second
      linarith [coeffZ_nn A hA j]

/-- One exact generating-function evaluation certifies the whole right tail. -/
theorem right_tail (A : ℝ[X]) (hA : ∀ n, 0 ≤ A.coeff n)
    (r B R2 xi : ℝ) (hr : 1 ≤ r)
    (hB : 0 ≤ B) (hm : 0 ≤ polyMass A) (U : ℤ) (hU : xi ≤ (U : ℝ))
    (hpay : A.eval r ≤ r ^ (U - 1).toNat *
      (polyMass A * B * (((U : ℝ) - xi) ^ 2 - R2)))
    (j : ℤ) (hj : U ≤ j) :
    polyMass A * B * (R2 - ((j : ℝ) - xi) ^ 2) ≤ second (coeffZ A) j := by
  have hr0 : 0 < r := by linarith
  have hp := weighted_pair_le_eval A hA r (r ^ (U - 1).toNat) hr0.le
    (j - 1) (j + 1) (by omega)
    (fun _ => pow_le_pow_right₀ hr (by omega))
    (fun _ => pow_le_pow_right₀ hr (by omega))
  have hpair := (mul_le_mul_iff_of_pos_left (pow_pos hr0 (U - 1).toNat)).mp
    (hp.trans hpay)
  have hj' : (U : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hsq : ((U : ℝ) - xi) ^ 2 ≤ ((j : ℝ) - xi) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hj')
      (show 0 ≤ (U : ℝ) + (j : ℝ) - 2 * xi by linarith)]
  calc
    polyMass A * B * (R2 - ((j : ℝ) - xi) ^ 2) ≤
        polyMass A * B * (R2 - ((U : ℝ) - xi) ^ 2) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hsq R2) (mul_nonneg hm hB)
    _ = -(polyMass A * B * (((U : ℝ) - xi) ^ 2 - R2)) := by ring
    _ ≤ -(coeffZ A (j - 1) + coeffZ A (j + 1)) := neg_le_neg hpair
    _ ≤ second (coeffZ A) j := by
      unfold second
      linarith [coeffZ_nn A hA j]

/-- Exact signed point comparison using raw coefficient intervals, without
a per-coordinate probability division. Positive and negative target
curvatures use opposite endpoints of the mass interval. -/
theorem raw_point (T H p c n lo hi pl cu nu : ℝ)
    (htl : lo ≤ T) (htu : T ≤ hi)
    (hp : p ≤ pl) (hc : cu ≤ c) (hn : n ≤ nu)
    (hcheck : if 0 ≤ H then hi * H + pl + nu ≤ 2 * cu
      else pl + nu ≤ 2 * cu + lo * (-H)) :
    T * H ≤ 2 * c - p - n := by
  split_ifs at hcheck with h
  · have ht := mul_le_mul_of_nonneg_right htu h
    linarith
  · have ht := mul_le_mul_of_nonneg_right htl (show 0 ≤ -H by linarith)
    linarith

/-- A middle window and two generating-function inequalities imply exactly
the all-integer envelope required by the central transport theorem. -/
theorem window_global (A : ℝ[X]) (hA : ∀ n, 0 ≤ A.coeff n)
    (rL rU B R2 xi : ℝ) (L U : ℤ)
    (hrL : 0 < rL) (hrL1 : rL ≤ 1) (hrU : 1 ≤ rU)
    (hB : 0 ≤ B) (hm : 0 ≤ polyMass A)
    (hL : (L : ℝ) ≤ xi) (hU : xi ≤ (U : ℝ))
    (hleft : A.eval rL ≤ rL ^ (L + 1).toNat *
      (polyMass A * B * (((L : ℝ) - xi) ^ 2 - R2)))
    (hright : A.eval rU ≤ rU ^ (U - 1).toNat *
      (polyMass A * B * (((U : ℝ) - xi) ^ 2 - R2)))
    (hmid : ∀ j : ℤ, L < j → j < U →
      polyMass A * B * (R2 - ((j : ℝ) - xi) ^ 2) ≤ second (coeffZ A) j)
    (j : ℤ) :
    polyMass A * B * (R2 - ((j : ℝ) - xi) ^ 2) ≤ second (coeffZ A) j := by
  by_cases hjL : j ≤ L
  · exact left_tail A hA rL B R2 xi hrL hrL1 hB hm L hL hleft j hjL
  · by_cases hjU : U ≤ j
    · exact right_tail A hA rU B R2 xi hrU hB hm U hU hright j hjU
    · exact hmid j (by omega) (by omega)

/-- The exact prefix polynomial version: the two generating-function values
are evaluations of the protected prefix at two rationally shifted tilts. -/
theorem actual_prefix_window (M a : ℕ) (y rL rU B R2 xi : ℝ) (L U : ℤ)
    (hy : 0 ≤ y) (hrL : 0 < rL) (hrL1 : rL ≤ 1) (hrU : 1 ≤ rU)
    (hB : 0 ≤ B)
    (hL : (L : ℝ) ≤ xi) (hU : xi ≤ (U : ℝ))
    (hleft : polyMass (tiltedPoly (prefixNumerator M a) (y * rL)) ≤
      rL ^ (L + 1).toNat * (polyMass (tiltedPoly (prefixNumerator M a) y) *
        B * (((L : ℝ) - xi) ^ 2 - R2)))
    (hright : polyMass (tiltedPoly (prefixNumerator M a) (y * rU)) ≤
      rU ^ (U - 1).toNat * (polyMass (tiltedPoly (prefixNumerator M a) y) *
        B * (((U : ℝ) - xi) ^ 2 - R2)))
    (hmid : ∀ j : ℤ, L < j → j < U →
      polyMass (tiltedPoly (prefixNumerator M a) y) * B *
        (R2 - ((j : ℝ) - xi) ^ 2) ≤
      second (coeffZ (tiltedPoly (prefixNumerator M a) y)) j)
    (j : ℤ) :
    polyMass (tiltedPoly (prefixNumerator M a) y) * B *
      (R2 - ((j : ℝ) - xi) ^ 2) ≤
    second (coeffZ (tiltedPoly (prefixNumerator M a) y)) j := by
  let A := tiltedPoly (prefixNumerator M a) y
  have hA : ∀ n, 0 ≤ A.coeff n :=
    tiltedPoly_nonneg _ (prefixNumerator_nonnegative M a) y hy
  have hm : 0 ≤ polyMass A := by
    unfold polyMass
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hA i) (by norm_num)
  have hl : A.eval rL ≤ rL ^ (L + 1).toNat *
      (polyMass A * B * (((L : ℝ) - xi) ^ 2 - R2)) := by
    dsimp [A]
    rw [eval_tilted_at]
    exact hleft
  have hu : A.eval rU ≤ rU ^ (U - 1).toNat *
      (polyMass A * B * (((U : ℝ) - xi) ^ 2 - R2)) := by
    dsimp [A]
    rw [eval_tilted_at]
    exact hright
  exact window_global A hA rL rU B R2 xi L U hrL hrL1 hrU hB hm hL hU hl hu hmid j

end

#print axioms weighted_pair_le_eval
#print axioms left_tail
#print axioms right_tail
#print axioms raw_point
#print axioms actual_prefix_window

end Swarm.BBFM7.CentralMomentTailReplay
