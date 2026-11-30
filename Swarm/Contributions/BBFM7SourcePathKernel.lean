import BBFM.Binary.Results
import BBFM.Binary.PrefixBudget
import BBFM.Binary.Positivity
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Tactic

/-! Exact source path identification, with no smaller-row log-concavity
premise. All depth truncations below use the actual prefix numerator.
The analytic curvature and interval certificates are separate obligations.
-/

open Polynomial Finset BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.SourcePathKernel

/-- All dyadic carry factors split simultaneously at the next scale. -/
theorem tail_split (m j : ℕ) (hj : j ≤ m) :
    tailFactor m j =
      (1 + X ^ 2) ^ (m - j) * (tailFactor (m / 2) (j / 2)).comp (X ^ 2) := by
  induction m, hj using Nat.le_induction with
  | base => simp [tailFactor_self]
  | succ m hj ih =>
    rw [tailFactor_top_step m j hj, ih,
      show m + 1 - j = (m - j) + 1 by omega, pow_succ (1 + X ^ 2 : ℤ[X]) (m - j)]
    rcases Nat.even_or_odd' m with ⟨t, ht | ht⟩
    · have hd : (m + 1) / 2 = m / 2 := by omega
      have hJ : jump m = 1 + X ^ 2 := by rw [ht, jump_even_index]
      rw [hd, hJ]
      ring
    · have hd : (m + 1) / 2 = m / 2 + 1 := by omega
      have hJ : jump m = (1 + X ^ 2) * (jump (m / 2)).comp (X ^ 2) := by
        have ht' : m / 2 = t := by omega
        rw [ht', ht, jump_odd_index]
      rw [hd, hJ, tailFactor_top_step (m / 2) (j / 2) (by omega), Polynomial.mul_comp]
      ring

theorem source_block_two_level (m j : ℕ) (hj : j ≤ m) :
    sourceBlock m j =
      (1 + X) ^ (2 * j) * (1 + X ^ 2) ^ (m - j) *
        (prefixNumerator (m / 2) (j / 2)).comp (X ^ 2) := by
  have hpar : numB j = numB (2 * (j / 2)) := by
    exact numB_even_part j
  rw [sourceBlock, tail_split m j hj, prefixNumerator, Polynomial.mul_comp, ← hpar]
  ring

/-- An exact finite-depth nested path expansion. At depth zero only the
empty path is permitted; the theorem requires the depth to exhaust m. -/
noncomputable def paths : ℕ → ℕ → ℕ → ℤ[X]
  | 0, _, _ => 1
  | d + 1, m, a =>
      ∑ j ∈ range (a + 1),
        (1 + X) ^ (2 * j) * (1 + X ^ 2) ^ (m - j) *
          (paths d (m / 2) (j / 2)).comp (X ^ 2)

theorem paths_eq_prefix (d m a : ℕ) (hm : m < 2 ^ d) (ha : a ≤ m) :
    paths d m a = prefixNumerator m a := by
  induction d generalizing m a with
  | zero =>
    have hm0 : m = 0 := by
      have hm1 : m < 1 := by simpa using hm
      omega
    have ha0 : a = 0 := by omega
    subst m
    subst a
    simp [paths, prefixNumerator, tailFactor_self, numB_zero]
  | succ d ih =>
    rw [paths, prefixNumerator_eq_blocks m a ha]
    have hhalf : m / 2 < 2 ^ d := by
      rw [pow_succ] at hm
      omega
    apply Finset.sum_congr rfl
    intro j hj
    have hja : j ≤ a := by have := Finset.mem_range.mp hj; omega
    have hjm : j ≤ m := hja.trans ha
    rw [ih (m / 2) (j / 2) hhalf (by omega), source_block_two_level m j hjm]

theorem paths_eq_source (d m : ℕ) (hm : m < 2 ^ d) :
    paths d m m = numB (2 * m) := by
  rw [paths_eq_prefix d m m hm le_rfl, prefixNumerator, tailFactor_self, one_mul]

/-- Restrict the initial block index to be positive and remove exactly two
unit factors. This is the positive double core, with all later paths
unchanged. -/
noncomputable def corePrefix (m a : ℕ) : ℤ[X] :=
  ∑ j ∈ range a,
    tailFactor m (j + 1) * (1 + X) ^ (2 * j) *
      (numB (j + 1)).comp (X ^ 2)

theorem prefix_core_decomposition (m a : ℕ) (ha : a ≤ m) :
    prefixNumerator m a = tailFactor m 0 + (1 + X) ^ 2 * corePrefix m a := by
  rw [prefixNumerator_eq_blocks m a ha, Finset.sum_range_succ', corePrefix,
    Finset.mul_sum]
  have hzero : sourceBlock m 0 = tailFactor m 0 := by
    simp [sourceBlock, numB_zero]
  rw [hzero, add_comm (∑ j ∈ range a, sourceBlock m (j + 1)), add_left_cancel_iff]
  apply Finset.sum_congr rfl
  intro j hj
  rw [sourceBlock, show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
  ring

theorem corePrefix_top (m a : ℕ) (ha : a ≤ m) :
    corePrefix (m + 1) a = jump m * corePrefix m a := by
  unfold corePrefix
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j + 1 ≤ m := by have := Finset.mem_range.mp hj; omega
  rw [tailFactor_top_step m (j + 1) hjm]
  ring

theorem diagonal_core_recurrence (m : ℕ) :
    corePrefix (m + 1) (m + 1) =
      jump m * corePrefix m m +
      (1 + X) ^ (2 * m) * (numB (m + 1)).comp (X ^ 2) := by
  calc
    _ = corePrefix (m + 1) m +
        tailFactor (m + 1) (m + 1) * (1 + X) ^ (2 * m) *
          (numB (m + 1)).comp (X ^ 2) := by
      simp only [corePrefix, Finset.sum_range_succ]
    _ = _ := by rw [corePrefix_top m m le_rfl, tailFactor_self, one_mul]

theorem corePrefix_nonnegative (m a k : ℕ) :
    0 ≤ (corePrefix m a).coeff k := by
  rw [corePrefix, finsetSum_coeff]
  apply Finset.sum_nonneg
  intro j hj
  exact coeff_mul_nonneg _ _
    (coeff_mul_nonneg _ _ (tailFactor_nonneg m (j + 1)) (binomial_coeff_nonneg _))
    (nonneg_comp_X_pow _ 2 (by decide) (numB_nonneg _)) k

/-- Real evaluation as a ring homomorphism; no probability API is needed. -/
noncomputable def mass (z : ℝ) : ℤ[X] →+* ℝ :=
  Polynomial.eval₂RingHom (algebraMap ℤ ℝ) z

lemma mass_nonnegative (z : ℝ) (hz : 0 ≤ z) (P : ℤ[X])
    (hP : ∀ k, 0 ≤ P.coeff k) : 0 ≤ mass z P := by
  change 0 ≤ P.eval₂ (algebraMap ℤ ℝ) z
  rw [Polynomial.eval₂_eq_sum]
  unfold Polynomial.sum
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg
  · change 0 ≤ (P.coeff i : ℝ)
    exact_mod_cast hP i
  · exact pow_nonneg hz i

lemma mass_X (z : ℝ) : mass z (X : ℤ[X]) = z := by
  change (X : ℤ[X]).eval₂ (algebraMap ℤ ℝ) z = z
  exact Polynomial.eval₂_X _ _

lemma mass_comp_square (z : ℝ) (P : ℤ[X]) :
    mass z (P.comp (X ^ 2)) = mass (z ^ 2) P := by
  change (P.comp (X ^ 2)).eval₂ (algebraMap ℤ ℝ) z =
    P.eval₂ (algebraMap ℤ ℝ) (z ^ 2)
  rw [Polynomial.eval₂_comp', Polynomial.eval₂_pow', Polynomial.eval₂_X]

lemma mass_prefix_mono (m a b : ℕ) (hab : a ≤ b) (hb : b ≤ m)
    (z : ℝ) (hz : 0 ≤ z) :
    mass z (prefixNumerator m a) ≤ mass z (prefixNumerator m b) := by
  rw [prefixNumerator_eq_blocks m a (hab.trans hb), prefixNumerator_eq_blocks m b hb,
    map_sum, map_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_subset_range.mpr (by omega)
  · intro j hj hja
    exact mass_nonnegative z hz _ (sourceBlock_nonneg m j)

theorem mass_block (m j : ℕ) (hj : j ≤ m) (z : ℝ) :
    mass z (sourceBlock m j) =
      (1 + z) ^ (2 * j) * (1 + z ^ 2) ^ (m - j) *
        mass (z ^ 2) (prefixNumerator (m / 2) (j / 2)) := by
  rw [source_block_two_level m j hj]
  simp only [map_mul, map_pow, map_add, map_one, mass_X, mass_comp_square]

/-- The actual evaluated source-block likelihood ratio. No arbitrary
distribution or monotonicity conjecture is substituted for the source. -/
theorem source_block_ratio (m j : ℕ) (hj : j < m) (z : ℝ) (hz : 0 ≤ z) :
    (1 + z) ^ 2 * mass z (sourceBlock m j) ≤
      (1 + z ^ 2) * mass z (sourceBlock m (j + 1)) := by
  let C : ℝ := (1 + z)^2 * (1 + z)^(2*j) *
    (1 + z^2)^(m-(j+1)) * (1 + z^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hco := mass_prefix_mono (m / 2) (j / 2) ((j + 1) / 2)
    (by omega) (by omega) (z ^ 2) (sq_nonneg z)
  calc
    _ = C * mass (z^2) (prefixNumerator (m/2) (j/2)) := by
      rw [mass_block m j (by omega), show m - j = m - (j + 1) + 1 by omega,
        pow_succ (1+z^2) (m-(j+1))]
      dsimp [C]
      ring
    _ ≤ C * mass (z^2) (prefixNumerator (m/2) ((j+1)/2)) :=
      mul_le_mul_of_nonneg_left hco hC
    _ = _ := by
      rw [mass_block m (j+1) (by omega), show 2*(j+1)=2*j+2 by omega, pow_add (1+z) (2*j) 2]
      dsimp [C]
      ring

noncomputable def rho (z : ℝ) : ℝ := (1 + z ^ 2) / (1 + z) ^ 2

lemma rho_nonneg (z : ℝ) : 0 ≤ rho z := by unfold rho; positivity

lemma rho_lt_one (z : ℝ) (hz : 0 < z) : rho z < 1 := by
  unfold rho
  apply (div_lt_iff₀ (show 0 < (1+z)^2 by positivity)).2
  nlinarith

/-- Conditional excess above the smallest permitted lag, with lower block
cutoff b. Use b=0 for source and subsequent levels, b=1 for the positive
core's initial level. Zero padding makes the finite shift estimates exact. -/
noncomputable def excessWeight (m a b : ℕ) (z : ℝ) (e : ℕ) : ℝ :=
  if e ≤ a - b then mass z (sourceBlock m (a - e)) else 0

lemma excessWeight_nonneg (m a b : ℕ) (z : ℝ) (hz : 0 ≤ z) (e : ℕ) :
    0 ≤ excessWeight m a b z e := by
  unfold excessWeight
  split_ifs
  · exact mass_nonnegative z hz _ (sourceBlock_nonneg m (a-e))
  · exact le_rfl

theorem excessWeight_step (m a b : ℕ) (ha : a ≤ m)
    (z : ℝ) (hz : 0 < z) (e : ℕ) :
    excessWeight m a b z (e+1) ≤ rho z * excessWeight m a b z e := by
  by_cases he : e + 1 ≤ a - b
  · have he' : e ≤ a - b := by omega
    have hj : a - (e+1) < m := by omega
    have h := source_block_ratio m (a - (e+1)) hj z hz.le
    rw [show a - (e+1) + 1 = a - e by omega] at h
    simp only [excessWeight, ite_eq_left he, ite_eq_left he']
    have hden : 0 < (1+z)^2 := by positivity
    calc
      _ ≤ ((1+z^2) * mass z (sourceBlock m (a-e))) / (1+z)^2 :=
        (le_div_iff₀ hden).2 (by simpa only [mul_comm] using h)
      _ = _ := by unfold rho; ring
  · rw [excessWeight, ite_eq_right he]
    exact mul_nonneg (rho_nonneg z) (excessWeight_nonneg m a b z hz.le e)


lemma mass_positive_of_constant (z : ℝ) (hz : 0 ≤ z) (P : ℤ[X])
    (hP : ∀ k, 0 ≤ P.coeff k) (h0 : 0 < P.coeff 0) : 0 < mass z P := by
  have hmem : 0 ∈ P.support := Polynomial.mem_support_iff.mpr (ne_of_gt h0)
  have hterm : 0 < (algebraMap ℤ ℝ) (P.coeff 0) * z^0 := by
    rw [pow_zero, mul_one]
    change 0 < (P.coeff 0 : ℝ)
    exact_mod_cast h0
  change 0 < P.eval₂ (algebraMap ℤ ℝ) z
  rw [Polynomial.eval₂_eq_sum]
  unfold Polynomial.sum
  refine lt_of_lt_of_le hterm (Finset.single_le_sum (s:=P.support)
    (f:=fun n => (algebraMap ℤ ℝ) (P.coeff n) * z ^ n) ?_ hmem)
  intro i hi
  apply mul_nonneg
  · change 0 ≤ (P.coeff i : ℝ)
    exact_mod_cast hP i
  · exact pow_nonneg hz i

lemma mass_prefix_positive (m a : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z) :
    0 < mass z (prefixNumerator m a) := by
  apply mass_positive_of_constant z hz
  · exact coeff_mul_nonneg _ _ (tailFactor_nonneg m a) (numB_nonneg (2*a))
  · rw [(prefixNumerator_low_coefficients m a ha).1]
    exact b_pos _

lemma mass_block_positive (m j : ℕ) (hj : j ≤ m) (z : ℝ) (hz : 0 ≤ z) :
    0 < mass z (sourceBlock m j) := by
  rw [mass_block m j hj]
  have h := mass_prefix_positive (m/2) (j/2) (by omega) (z^2) (sq_nonneg z)
  positivity

/-- Exact normalizing denominator for the conditional source law. -/
theorem excess_total_source (m a : ℕ) (ha : a ≤ m) (z : ℝ) :
    (∑ e ∈ range (a + 1), excessWeight m a 0 z e) =
      mass z (prefixNumerator m a) := by
  rw [prefixNumerator_eq_blocks m a ha, map_sum]
  calc
    _ = ∑ e ∈ range (a+1), mass z (sourceBlock m (a-e)) := by
      apply Finset.sum_congr rfl
      intro e he
      have hea : e ≤ a := by have := Finset.mem_range.mp he; omega
      simp [excessWeight, hea]
    _ = _ := by
      simpa only [Nat.add_sub_cancel] using
        (Finset.sum_range_reflect (fun j => mass z (sourceBlock m j)) (a+1))

/-- The top law of the double core has the same weights, restricted to
positive j. Its normalizer differs by exactly the common deleted factors. -/
theorem excess_total_core (m a : ℕ) (ha : 1 ≤ a) (z : ℝ) :
    (∑ e ∈ range a, excessWeight m a 1 z e) =
      (1+z)^2 * mass z (corePrefix m a) := by
  have hpoly : (1 + X : ℤ[X])^2 * corePrefix m a =
      ∑ j ∈ range a, sourceBlock m (j+1) := by
    rw [corePrefix, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [sourceBlock, show 2*(j+1)=2*j+2 by omega, pow_add]
    ring
  have heq := congrArg (fun P : ℤ[X] => mass z P) hpoly
  simp only [map_mul, map_pow, map_add, map_one, mass_X, map_sum] at heq
  calc
    _ = ∑ e ∈ range a, mass z (sourceBlock m ((a-1-e)+1)) := by
      apply Finset.sum_congr rfl
      intro e he
      have hea : e ≤ a-1 := by have := Finset.mem_range.mp he; omega
      rw [excessWeight, ite_eq_left hea, show a-e = (a-1-e)+1 by omega]
    _ = ∑ j ∈ range a, mass z (sourceBlock m (j+1)) :=
      Finset.sum_range_reflect (fun j => mass z (sourceBlock m (j+1))) a
    _ = _ := heq.symm

/-- The finite normalizer is strictly positive for every legitimate
conditional cap; including b=1 when a is positive. -/
theorem excess_total_positive (m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z) :
    0 < ∑ e ∈ range (a-b+1), excessWeight m a b z e := by
  have h0 : 0 < excessWeight m a b z 0 := by
    simpa [excessWeight] using mass_block_positive m a ha z hz
  exact lt_of_lt_of_le h0 (Finset.single_le_sum
    (fun e _ => excessWeight_nonneg m a b z hz e)
    (show 0 ∈ range (a-b+1) by simp))

#print axioms paths_eq_source
#print axioms diagonal_core_recurrence
#print axioms excessWeight_step

end Swarm.BBFM7.SourcePathKernel
