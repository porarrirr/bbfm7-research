import BBFM.Binary.Results
import Mathlib.Tactic

/-! Finite factorial-moment transport and the scalar curvature margin.
See research/BBFM7/notes/residual-posterior-moments-20261130.md.
These are proof components; this module does not assert the source-level result. -/

open Finset

namespace Swarm.BBFM7.PosteriorMoments

noncomputable section

def falling : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | r + 1, i + 1 => ((i : ℝ) + 1) * falling r i

lemma falling_nonneg (r i : ℕ) : 0 ≤ falling r i := by
  induction r generalizing i with
  | zero => simp [falling]
  | succ r ih =>
    cases i with
    | zero => simp [falling]
    | succ i =>
      rw [falling]
      exact mul_nonneg (by positivity) (ih i)

def moment (w : ℕ → ℝ) (N r : ℕ) : ℝ :=
  ∑ i ∈ range N, falling r i * w i

lemma moment_succ (w : ℕ → ℝ) (N r : ℕ) :
    moment w (N + 1) r = moment w N r + falling r N * w N := by
  simp only [moment, sum_range_succ]

theorem moment_shift (w : ℕ → ℝ) (lam : ℝ) (N r : ℕ)
    (hstep : ∀ i : ℕ, ((i : ℝ) + 1) * w (i + 1) ≤ lam * w i) :
    moment w (N + 1) (r + 1) ≤ lam * moment w N r := by
  induction N with
  | zero => simp [moment, falling]
  | succ N ih =>
    have hlast := mul_le_mul_of_nonneg_right (hstep N) (falling_nonneg r N)
    have hterm : falling (r + 1) (N + 1) * w (N + 1) ≤
        lam * (falling r N * w N) := by
      rw [falling]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hlast
    change moment w (N + 1 + 1) (r + 1) ≤ lam * moment w (N + 1) r
    rw [moment_succ w (N + 1) (r + 1), moment_succ w N r]
    nlinarith only [ih, hterm]

lemma moment_mono_succ (w : ℕ → ℝ) (N r : ℕ) (hw : ∀ i, 0 ≤ w i) :
    moment w N r ≤ moment w (N + 1) r := by
  rw [moment_succ]
  exact le_add_of_nonneg_right (mul_nonneg (falling_nonneg r N) (hw N))

theorem factorial_moment_bound (w : ℕ → ℝ) (lam : ℝ) (N r : ℕ)
    (hlam : 0 ≤ lam) (hw : ∀ i, 0 ≤ w i)
    (hstep : ∀ i : ℕ, ((i : ℝ) + 1) * w (i + 1) ≤ lam * w i) :
    moment w (N + 1) r ≤ lam ^ r * moment w (N + 1) 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      moment w (N + 1) (r + 1) ≤ lam * moment w N r :=
        moment_shift w lam N r hstep
      _ ≤ lam * moment w (N + 1) r :=
        mul_le_mul_of_nonneg_left (moment_mono_succ w N r hw) hlam
      _ ≤ lam * (lam ^ r * moment w (N + 1) 0) :=
        mul_le_mul_of_nonneg_left ih hlam
      _ = lam ^ (r + 1) * moment w (N + 1) 0 := by rw [pow_succ]; ring

/-- The numerical constants retain an actual positive curvature margin, not
merely small discarded mass. The variable x stands for k+1. -/
theorem pc_of_margin (a b c p M x : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) (hc : 0 ≤ c)
    (hM : 0 < M) (hx : 0 < x) (hp : 4 * M ≤ p)
    (hmargin : 2 * b ^ 2 ≤ 3 * x * (b ^ 2 - a * c))
    (hratio : 2 * x * c ≤ 5 * M * b) :
    (b - a) * (c - b) < p * (b ^ 2 - a * c) := by
  have hD : 0 ≤ b ^ 2 - a * c := by
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg (show 0 < 3 * x by positivity) hn
    nlinarith only [hmargin, hneg, sq_nonneg b]
  have h1 := mul_le_mul_of_nonneg_right hmargin (show 0 ≤ 4 * M by positivity)
  have h2 := mul_le_mul_of_nonneg_left hp
    (mul_nonneg (show 0 ≤ 3 * x by positivity) hD)
  have h3 := mul_le_mul_of_nonneg_right hratio (show 0 ≤ 3 * b by positivity)
  have h4 : 0 < M * b ^ 2 := mul_pos hM (by positivity)
  have h5 : (3 * x) * (b * c) < (3 * x) * (p * (b ^ 2 - a * c)) := by
    nlinarith only [h1, h2, h3, h4]
  have h6 : b * c < p * (b ^ 2 - a * c) := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ 3 * x by positivity)
    exact (not_le_of_gt h5) hh
  have h7 : (b - a) * (c - b) ≤ b * c := by
    nlinarith only [mul_nonneg ha hc, mul_nonneg hb.le (sub_nonneg.mpr hab)]
  exact lt_of_le_of_lt h7 h6

end

end Swarm.BBFM7.PosteriorMoments

#print axioms Swarm.BBFM7.PosteriorMoments.factorial_moment_bound
#print axioms Swarm.BBFM7.PosteriorMoments.pc_of_margin
