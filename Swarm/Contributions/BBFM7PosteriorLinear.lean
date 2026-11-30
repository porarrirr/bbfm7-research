import BBFM.Binary.Results
import Mathlib.Tactic

/-!
Scalar and weighted-transport helpers for the mathematical proof in
research/BBFM7/notes/weighted-deletion-posterior-linear-edge.md.
These are candidates for kernel checking; they do not claim the source theorem.
-/

open scoped BigOperators
open Finset

namespace Swarm.BBFM7.PosteriorLinear

/-- A bounded outgoing/incoming weighted map transfers a coefficientwise
comparison. The weights may split each source object between several targets. -/
theorem weighted_mass_transport {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → κ → ℝ) (x : ι → ℝ) (y : κ → ℝ) (s t C : ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ j, 0 ≤ y j) (hC : 0 ≤ C)
    (hrow : ∀ i, s ≤ ∑ j, w i j)
    (hcol : ∀ j, ∑ i, w i j ≤ t)
    (hpair : ∀ i j, 0 < w i j → x i ≤ C * y j) :
    s * (∑ i, x i) ≤ C * t * (∑ j, y j) := by
  classical
  calc
    s * (∑ i, x i) = ∑ i, s * x i := by rw [Finset.mul_sum]
    _ ≤ ∑ i, (∑ j, w i j) * x i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hrow i) (hx i)
    _ = ∑ i, ∑ j, w i j * x i := by
      simp only [Finset.sum_mul]
    _ ≤ ∑ i, ∑ j, w i j * (C * y j) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      by_cases h : 0 < w i j
      · exact mul_le_mul_of_nonneg_left (hpair i j h) (hw i j)
      · have hz : w i j = 0 := le_antisymm (le_of_not_gt h) (hw i j)
        simp [hz]
    _ = ∑ j, ∑ i, w i j * (C * y j) := by
      rw [Finset.sum_comm]
    _ = ∑ j, (∑ i, w i j) * (C * y j) := by
      simp only [Finset.sum_mul]
    _ ≤ ∑ j, t * (C * y j) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (hcol j) (mul_nonneg hC (hy j))
    _ = C * t * (∑ j, y j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- The quantitative adjacent posterior ratio contraction furnished by PC
when the underlying adjacent ratio is at least two. -/
theorem posterior_ratio_contraction (p r s lam : ℝ)
    (hp : 0 < p) (hs : 2 ≤ s) (hsr : s ≤ r)
    (hpc : p * (r - s) ≥ (r - 1) * (s - 1))
    (hlarge : 4 * p * lam ≤ s) :
    (1 + lam) * s ≤ r := by
  have h₁ : 0 ≤ (r - s) * (s - 1) :=
    mul_nonneg (sub_nonneg.mpr hsr) (by linarith)
  have h₂ : 0 ≤ (s - 2) * (3 * s - 2) :=
    mul_nonneg (by linarith) (by linarith)
  have h₃ : s * s ≤ 4 * ((r - 1) * (s - 1)) := by
    nlinarith only [h₁, h₂]
  have h₄ := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ s by linarith)
  have hh : p * ((1 + lam) * s) ≤ p * r := by
    nlinarith only [hpc, h₃, h₄]
  by_contra hn
  have hpos := mul_pos hp (sub_pos.mpr (lt_of_not_ge hn))
  nlinarith only [hh, hpos]

/-- Closing budget after the posterior estimates at two consecutive
indices. The hypotheses are stated without roots or divisions. -/
theorem linear_budget (m k a d0 d1 b : ℝ)
    (hm : 0 < m) (hk : 0 < k) (ha : 0 < a)
    (hA : k + 1 ≤ 3 * m * a)
    (hB : 1 ≤ 8 * m * b)
    (hsize : 5000000 * k ≤ m)
    (herr : m ^ 3 * (d0 * d1) ≤ 304 ^ 2 * k * (k + 1)) :
    2 * d0 * d1 ≤ a * b := by
  have hC : 48 * 304 ^ 2 * k ≤ m := by linarith
  have hD := mul_le_mul_of_nonneg_right hC (show 0 ≤ k + 1 by linarith)
  have hE : k + 1 ≤ 24 * m ^ 2 * a * b := calc
    k + 1 ≤ 3 * m * a := hA
    _ ≤ (3 * m * a) * (8 * m * b) := by
      have hh := mul_nonneg (show 0 ≤ 3 * m * a by positivity)
        (sub_nonneg.mpr hB)
      nlinarith only [hh]
    _ = 24 * m ^ 2 * a * b := by ring
  have hF := mul_le_mul_of_nonneg_left hE hm.le
  have hG : m ^ 3 * (2 * d0 * d1) ≤ m ^ 3 * (a * b) := by
    nlinarith only [herr, hD, hF]
  by_contra hn
  have hp := mul_pos (show 0 < m ^ 3 by positivity)
    (sub_pos.mpr (lt_of_not_ge hn))
  nlinarith only [hG, hp]

/-- Exact conversion of reciprocal-slope budget to the literal mixed-slope
inequality required by the terminal induction. -/
theorem reciprocal_slope_clear (a0 a1 a2 b0 b1 b2 : ℝ)
    (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hb1 : 0 < b1) (hb2 : 0 < b2)
    (h : 2 * (a0/a1-b0/b1) * (a1/a2-b1/b2)
      ≤ (a1/a2) * (b1/b2-b0/b1)) :
    2 * (a0*b1-b0*a1) * (b2*a1-a2*b1)
      ≤ a1^2 * (b1^2-b0*b2) := by
  have hs := mul_le_mul_of_nonneg_right h
    (show 0 ≤ a1*a2*b1*b2 by positivity)
  have hl : (2 * (a0/a1-b0/b1) * (a1/a2-b1/b2)) *
      (a1*a2*b1*b2) = 2 * (a0*b1-b0*a1) * (b2*a1-a2*b1) := by
    field_simp [ne_of_gt ha1, ne_of_gt ha2, ne_of_gt hb1, ne_of_gt hb2] <;> ring
  have hr : ((a1/a2) * (b1/b2-b0/b1)) * (a1*a2*b1*b2) =
      a1^2 * (b1^2-b0*b2) := by
    field_simp [ne_of_gt ha1, ne_of_gt ha2, ne_of_gt hb1, ne_of_gt hb2] <;> ring
  rw [hl, hr] at hs
  exact hs

end Swarm.BBFM7.PosteriorLinear
