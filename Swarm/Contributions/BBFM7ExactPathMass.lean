import Swarm.Contributions.BBFM7ExactPathCut
import Mathlib.Algebra.Polynomial.Eval.Algebra

/-! Connect the finite lag normalizers to the literal source polynomials,
and identify the deleted-path expansion with the positive-core recurrence. -/

open Polynomial Finset BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.ExactPathCut

noncomputable section

lemma level_mass (m j : ℕ) (z : ℝ) (hj : j ≤ m) (hz : 0 ≤ z) :
    (1+z)^(2*j)*(1+z^2)^(m-j) =
      (1+z)^(2*m)*lagRatio z^(m-j) := by
  have hn : 1+z ≠ 0 := by positivity
  unfold lagRatio
  rw [div_pow, ← pow_mul, show 2*m = 2*j+2*(m-j) by omega, pow_add]
  field_simp [pow_ne_zero _ hn] <;> ring

/-- The weights appearing in the analytic path-law argument are precisely
the evaluations of the full source path expansion, divided by a single
reference factor independent of the prefix cutoff. -/
theorem full_mass (d m a : ℕ) (z : ℝ) (ha : a ≤ m) (hz : 0 ≤ z) :
    (expand (fun _ _ => 1) d m a).eval₂ (algebraMap ℤ ℝ) z =
      referenceMass d m z * lagWeight d m a z := by
  induction d generalizing m a z with
  | zero => simp [expand, referenceMass, lagWeight]
  | succ d ih =>
      simp only [expand, referenceMass, lagWeight, eval₂_finsetSum,
        eval₂_mul, eval₂_pow, eval₂_add, eval₂_one, eval₂_X, eval₂_comp']
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j hj
      have hjm : j ≤ m := by have := mem_range.mp hj; omega
      rw [ih (m/2) (j/2) (z^2) (by omega) (sq_nonneg z),
        level_mass m j z hjm hz]
      ring

lemma referenceMass_pos (d m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 < referenceMass d m z := by
  induction d generalizing m z with
  | zero => simp [referenceMass]
  | succ d ih =>
      rw [referenceMass]
      exact mul_pos (pow_pos (by positivity : 0 < 1+z) _)
        (ih _ _ (sq_nonneg z))

theorem prefix_mass (d m a : ℕ) (z : ℝ) (ha : a ≤ m)
    (hd : m < 2^d) (hz : 0 ≤ z) :
    (prefixNumerator m a).eval₂ (algebraMap ℤ ℝ) z =
      referenceMass d m z * lagWeight d m a z := by
  rw [← full_prefix d m a ha hd]
  exact full_mass d m a z ha hz

/-- This is the actual normalized conditional suffix tail estimate for
the protected numerator, not an independently assumed path law.
The common fine-prefix weight cancels when conditioning. -/
theorem actual_prefix_tail (d m a h : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (ha : a+h ≤ m) (hd : m < 2^(d+1)) :
    (prefixNumerator m a).eval₂ (algebraMap ℤ ℝ) z /
      (prefixNumerator m (a+h)).eval₂ (algebraMap ℤ ℝ) z ≤ lagRatio z^h := by
  rw [prefix_mass (d+1) m a z (by omega) hd hz,
      prefix_mass (d+1) m (a+h) z ha hd hz]
  have hp := referenceMass_pos (d+1) m z hz
  have hq := lagWeight_pos (d+1) m (a+h) z hz
  apply (div_le_iff₀ (mul_pos hp hq)).2
  calc
    _ ≤ referenceMass (d+1) m z *
        (lagRatio z^h * lagWeight (d+1) m (a+h) z) :=
      mul_le_mul_of_nonneg_left (lagWeight_shift d m a h z hz ha) hp.le
    _ = _ := by ring

theorem core_cut_zero (d : ℕ) : coreCut prefixNumerator d 0 = 0 := by
  simp [coreCut]

/-- The exact two-deleted-bit cut obeys the very same recurrence as
PositiveCore.core in PR #86, without importing that unmerged PR. -/
theorem core_cut_step (d m : ℕ) :
    coreCut prefixNumerator d (m+1) =
      jump m * coreCut prefixNumerator d m +
        (1+X)^(2*m)*(numB (m+1)).comp (X^2) := by
  have h := source_core_cut d (m+1)
  rw [show 2*(m+1)=2*m+2 by omega, numB_even_recurrence,
      source_core_cut d m, prefixNumerator_top_step m 0 (by omega),
      show 2*m+2=2+2*m by omega, pow_add] at h
  have he :
      (1+X : ℤ[X])^2 * coreCut prefixNumerator d (m+1) =
        (1+X)^2*(jump m * coreCut prefixNumerator d m +
          (1+X)^(2*m)*(numB (m+1)).comp (X^2)) := by
    linear_combination -h
  have hn : (1+X : ℤ[X])^2 ≠ 0 := by
    intro hz
    have hc := congrArg (fun P : ℤ[X] => P.coeff 0) hz
    norm_num [coeff_one_add_X_pow] at hc
  exact mul_left_cancel₀ hn he

end

#print axioms full_mass
#print axioms prefix_mass
#print axioms actual_prefix_tail
#print axioms core_cut_step

end Swarm.BBFM7.ExactPathCut
