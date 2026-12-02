import Swarm.Contributions.BBFM7ReverseBernoulli

open Finset

/-!
# Two-path switching and central-scale stability

The finite row estimates here are ingredients of the all-depth weighted
switching argument in the research note. They do not assert the analytic
central curvature margin or a terminal result.
-/

namespace Swarm.BBFM7.PathSwitching

set_option linter.deprecated false

/-- The two crossed transitions are admissible when the ordering reverses.
The cut bit is the same for both paths. -/
theorem crossing_swappable (a b a' b' bit : ℕ)
    (ha : a ≤ 2*a' + bit) (hab : b ≤ a) (hnext : a' ≤ b') :
    a ≤ 2*b' + bit ∧ b ≤ 2*a' + bit := by omega

/-- Potential for paths which remain strictly positive. -/
noncomputable def potential (a : ℕ) : ℝ := if a ≤ 3 then 1 else 1/2

noncomputable def weight (a : ℕ) : ℝ :=
  if a = 0 then 0 else (1/2 : ℝ)^a * potential a

noncomputable def noOneWeight (a : ℕ) : ℝ :=
  if a = 1 then 0 else weight a

lemma weight_nonneg (a : ℕ) : 0 ≤ weight a := by
  unfold weight potential
  split_ifs <;> positivity

lemma noOneWeight_nonneg (a : ℕ) : 0 ≤ noOneWeight a := by
  unfold noOneWeight
  split_ifs
  · norm_num
  · exact weight_nonneg a

/-- Exact geometric tail of the potential-weighted positive states. -/
theorem weight_prefix (N : ℕ) :
    (∑ a ∈ range (N+4), weight a) =
      15/16 - (1/2 : ℝ)^(N+4) := by
  induction N with
  | zero => norm_num [Finset.sum_range_succ, weight, potential]
  | succ N ih =>
    rw [show N.succ + 4 = N + 4 + 1 by omega, Finset.sum_range_succ, ih]
    simp only [weight, if_neg (show N+4 ≠ 0 by omega), potential,
      if_neg (show ¬ N+4 ≤ 3 by omega)]
    rw [pow_succ (1/2 : ℝ) (N+4)]
    ring

theorem noOneWeight_prefix (N : ℕ) :
    (∑ a ∈ range (N+4), noOneWeight a) =
      7/16 - (1/2 : ℝ)^(N+4) := by
  induction N with
  | zero => norm_num [Finset.sum_range_succ, noOneWeight, weight, potential]
  | succ N ih =>
    rw [show N.succ + 4 = N + 4 + 1 by omega, Finset.sum_range_succ, ih]
    simp only [noOneWeight, if_neg (show N+4 ≠ 1 by omega), weight,
      if_neg (show N+4 ≠ 0 by omega), potential, if_neg (show ¬ N+4 ≤ 3 by omega)]
    rw [pow_succ (1/2 : ℝ) (N+4)]
    ring

/-- Each admissible positive transition contracts the potential by 15/16,
uniformly in the finite capacity and in the next binary digit. -/
theorem positive_row_budget (N a bit : ℕ) (hbit : bit ≤ 1) (_ha : 1 ≤ a) :
    (∑ t ∈ range N, if a ≤ 2*t+bit then weight t else 0) ≤
      (15/16 : ℝ) * potential a := by
  have hsub : range N ⊆ range (N+4) := range_mono (by omega)
  have hrow (t : ℕ) : 0 ≤ (if a ≤ 2*t+bit then weight t else 0) := by
    split_ifs
    · exact weight_nonneg t
    · norm_num
  have hbig :
      (∑ t ∈ range N, if a ≤ 2*t+bit then weight t else 0) ≤
        ∑ t ∈ range (N+4), if a ≤ 2*t+bit then weight t else 0 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hrow t)
  by_cases hsmall : a ≤ 3
  · have hcomp :
        (∑ t ∈ range (N+4), if a ≤ 2*t+bit then weight t else 0) ≤
          ∑ t ∈ range (N+4), weight t := by
      apply Finset.sum_le_sum
      intro t ht
      split_ifs
      · rfl
      · exact weight_nonneg t
    rw [potential, if_pos hsmall]
    have hp : 0 ≤ (1/2 : ℝ)^(N+4) := by positivity
    linarith only [hbig, hcomp, weight_prefix N, hp]
  · have hcomp :
        (∑ t ∈ range (N+4), if a ≤ 2*t+bit then weight t else 0) ≤
          ∑ t ∈ range (N+4), noOneWeight t := by
      apply Finset.sum_le_sum
      intro t ht
      by_cases he : t = 1
      · subst t
        have hn : ¬ a ≤ 2*1+bit := by omega
        simp [hn, noOneWeight]
      · rw [noOneWeight, if_neg he]
        split_ifs
        · rfl
        · exact weight_nonneg t
    rw [potential, if_neg hsmall]
    have hp : 0 ≤ (1/2 : ℝ)^(N+4) := by positivity
    linarith only [hbig, hcomp, noOneWeight_prefix N, hp]

/-- A tilted second difference remains positive after removing the tilt
when the first and second relative variations are sufficiently small. -/
theorem detilt_convex (z x y w : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hx : 0 ≤ x)
    (h1 : |x-y| ≤ (1-z)*x/8)
    (h2 : |x-2*y+w| ≤ (1-z)^2*x/4) :
    (1-z)^2*x/2 ≤ x-2*z*y+z^2*w := by
  have hz' : 0 ≤ 1-z := by linarith
  have hL := mul_le_mul_of_nonneg_left (abs_le.mp h1).1
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hz0) hz')
  have hQ := mul_le_mul_of_nonneg_left (abs_le.mp h2).1 (sq_nonneg z)
  have hM : 0 ≤ (1-z)^2*x := mul_nonneg (sq_nonneg _) hx
  have hz2 : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz0 hz', hz1]
  have hzM := mul_le_mul_of_nonneg_right hz1 hM
  have hz2M := mul_le_mul_of_nonneg_right hz2 hM
  nlinarith only [hL, hQ, hzM, hz2M]

#print axioms crossing_swappable
#print axioms weight_prefix
#print axioms noOneWeight_prefix
#print axioms positive_row_budget
#print axioms detilt_convex

end Swarm.BBFM7.PathSwitching
