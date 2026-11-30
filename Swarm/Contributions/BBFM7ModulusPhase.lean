import BBFM.Binary.Results
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
The pointwise and finite weighted inequalities used by the exact
modulus-reweighted phase approach. This does NOT establish the
source path-law, interval certificate, or the conjecture.
See research/BBFM7/notes/modulus-reweighted-phase-48.md.
-/

open scoped BigOperators

namespace Swarm.BBFM7.ModulusPhase

theorem clamp_phase_square (h y z : ℝ) (hy : 0 ≤ y) (hz : y ≤ z) :
    (h - y)^2 ≤ h^2 + (z - h)^2 := by
  by_cases h1 : y ≤ 2 * h
  · have hnon := mul_nonneg hy (sub_nonneg.mpr h1)
    nlinarith only [hnon, sq_nonneg (z - h)]
  · have h2 : 0 ≤ z + y - 2 * h := by linarith
    have hnon := mul_nonneg (sub_nonneg.mpr hz) h2
    nlinarith only [hnon, sq_nonneg h]

theorem weighted_cosine {ι : Type*} (s : Finset ι) (w phase : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i) - (∑ i ∈ s, w i * (phase i)^2) / 2 ≤
      ∑ i ∈ s, w i * Real.cos (phase i) := by
  calc
    _ = ∑ i ∈ s, w i * (1 - (phase i)^2 / 2) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib,
        div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        Real.one_sub_sq_div_two_le_cos (hw i hi)

theorem curvature_to_turan (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (ht2 : t ≤ 2) (hs : a + b = 2 - t) :
    t / 2 ≤ 1 - a * b := by
  have hab : 0 ≤ (a - b)^2 := sq_nonneg _
  have hsum : (a + b)^2 = (2 - t)^2 :=
    congrArg (fun x : ℝ => x^2) hs
  have htprod : 0 ≤ t * (2 - t) := mul_nonneg ht (sub_nonneg.mpr ht2)
  nlinarith only [hab, hsum, htprod]

end Swarm.BBFM7.ModulusPhase

#print axioms Swarm.BBFM7.ModulusPhase.clamp_phase_square
#print axioms Swarm.BBFM7.ModulusPhase.weighted_cosine
#print axioms Swarm.BBFM7.ModulusPhase.curvature_to_turan
