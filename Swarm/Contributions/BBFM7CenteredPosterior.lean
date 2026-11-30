import Swarm.Contributions.BBFM7PosteriorMoments

/-! Centered-posterior proof components.
The source-level proof candidate is in linear-residual-centered-transport-20261130.md.
No source-level theorem or terminal result is asserted here. -/

namespace Swarm.BBFM7.CenteredPosterior

open Finset

/-- The exact ratio form of local PC produces a quantitative contraction
whenever the inner ratio is at least 2. -/
theorem pc_ratio_drop (p R S : ℝ)
    (hpc : (R - 1) * (S - 1) ≤ p * (R - S)) :
    (R - 1) ^ 2 ≤ (p + R - 1) * (R - S) := by
  nlinarith only [hpc]

/-- Core contraction for ratios in the top square-lift posterior. The
hypothesis m² ≤ 2 k² R follows when the posterior ratio is ≥ 1/2 and the
binomial ratio is ≤ (k/m)². -/
theorem top_ratio_contraction (m k p R S : ℝ)
    (hm : 0 < m) (hk : 0 < k) (hkm : m ≤ k ^ 2)
    (hsmall : 4 * k ^ 2 ≤ m ^ 2)
    (hp : 1 ≤ p) (hp2 : p ≤ 2 * m)
    (hR : m ^ 2 ≤ 2 * k ^ 2 * R)
    (hpc : (R - 1) * (S - 1) ≤ p * (R - S)) :
    m * R ≤ 32 * k ^ 2 * (R - S) := by
  have hR2 : 2 ≤ R := by
    by_contra! hn
    have hlt := mul_lt_mul_of_pos_left hn (show 0 < 2 * k ^ 2 by positivity)
    nlinarith only [hlt, hsmall, hR]
  have hR0 : 0 ≤ R := by linarith
  have hD : 0 < p + R - 1 := by linarith
  have hsq : R ^ 2 ≤ 4 * (R - 1) ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ R - 2 by linarith)
      (show 0 ≤ 3 * R - 2 by linarith)]
  have hdrop := pc_ratio_drop p R S hpc
  have hdrop' : R ^ 2 ≤ 4 * (p + R - 1) * (R - S) := by
    nlinarith only [hsq, hdrop]
  have hpM := mul_le_mul_of_nonneg_left hp2 hm.le
  have hMR := mul_le_mul_of_nonneg_right hkm hR0
  have hbound : m * (p + R - 1) ≤ 8 * k ^ 2 * R := by
    nlinarith only [hpM, hMR, hR, hm.le, mul_nonneg hR0 (sq_nonneg k)]
  have h1 := mul_le_mul_of_nonneg_left hdrop' (show 0 ≤ 8 * k ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hbound hR0
  have h3 : (p + R - 1) * (m * R) ≤
      (p + R - 1) * (32 * k ^ 2 * (R - S)) := by
    nlinarith only [h1, h2]
  by_contra! hn
  exact (not_lt_of_ge h3) (mul_lt_mul_of_pos_left hn hD)

/-- Finite square-completion identity for the dominated moment estimate.
This avoids division by the mass of a slice. -/
theorem weighted_square_completion {ι : Type*} (I : Finset ι)
    (w v : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ i ∈ I, w i * v i) ^ 2 ≤
      (∑ i ∈ I, w i) * (∑ i ∈ I, w i * (v i) ^ 2) := by
  classical
  have hn : 0 ≤ ∑ i ∈ I, ∑ j ∈ I,
      w i * w j * (v i - v j) ^ 2 := by
    apply sum_nonneg
    intro i hi
    apply sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have he : (∑ i ∈ I, ∑ j ∈ I, w i * w j * (v i - v j) ^ 2) =
      2 * ((∑ i ∈ I, w i) * (∑ i ∈ I, w i * (v i) ^ 2) -
        (∑ i ∈ I, w i * v i) ^ 2) := by
    calc
      _ = ∑ i ∈ I, ∑ j ∈ I,
          ((w i * (v i)^2) * w j + w i * (w j * (v j)^2) -
            2 * (w i * v i) * (w j * v j)) := by
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
        ring
  rw [he] at hn
  linarith

/-- A subprobability dominated pointwise by a reference measure inherits a
second moment from the fourth reference moment, with a square-root mass
factor. This is the key estimate used before summing over the lag. -/
theorem dominated_second_moment {ι : Type*} (I : Finset ι)
    (μ q v : ι → ℝ) (hμ : ∀ i ∈ I, 0 ≤ μ i)
    (hdom : ∀ i ∈ I, μ i ≤ q i) :
    (∑ i ∈ I, μ i * (v i)^2) ^ 2 ≤
      (∑ i ∈ I, μ i) * (∑ i ∈ I, q i * (v i)^4) := by
  have h := weighted_square_completion I μ (fun i => (v i)^2) hμ
  have hM : 0 ≤ ∑ i ∈ I, μ i := sum_nonneg hμ
  have h4 : (∑ i ∈ I, μ i * ((v i)^2)^2) ≤
      ∑ i ∈ I, q i * (v i)^4 := by
    apply sum_le_sum
    intro i hi
    rw [show ((v i)^2)^2 = (v i)^4 by ring]
    exact mul_le_mul_of_nonneg_right (hdom i hi) (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_left h4 hM)

end Swarm.BBFM7.CenteredPosterior

#print axioms Swarm.BBFM7.CenteredPosterior.top_ratio_contraction
#print axioms Swarm.BBFM7.CenteredPosterior.dominated_second_moment
