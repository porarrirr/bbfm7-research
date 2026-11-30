import BBFM.Binary.Results
import Mathlib.Tactic

/-!
A quantitative binomial posterior variance estimate.  These are scalar and
pairwise ingredients of the full finite-posterior argument in the research
note, not a proof of the source-level mixed-slope theorem.
-/
namespace Swarm.BBFM7.PosteriorVariance

theorem covariance_budget (n U V W : ℝ)
    (hn : 1 < n) (hU : U ≤ 1) (hV : 1 ≤ V)
    (hW : W ≤ 1)
    (hmoment : (n + 1) * (1 - W) = 1 + U + V + W)
    (hpc : (1 - U) * (V - 1) ≤ (n - 1) * (1 - U * V)) :
    (n - 1) * (U * V - W) ≤ 4 := by
  have hs : 0 ≤ (1 - U) * (V - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have huv : U * V ≤ 1 := by
    by_contra! hc
    have hh := mul_neg_of_pos_of_neg (sub_pos.mpr hn) (sub_neg.mpr hc)
    linarith
  have he : (n - 1) * (1 - W) ≤ 1 + U + V + W := by
    rw [← hmoment]
    nlinarith
  calc
    (n - 1) * (U * V - W) =
        (n - 1) * (1 - W) - (n - 1) * (1 - U * V) := by ring
    _ ≤ (1 + U + V + W) - (1 - U) * (V - 1) :=
      sub_le_sub he hpc
    _ = 2 + W + U * V := by ring
    _ ≤ 4 := by linarith

noncomputable def leftRatio (n t : ℝ) : ℝ := t / (n - t + 1)
noncomputable def rightRatio (n t : ℝ) : ℝ := (n - t) / (t + 1)

theorem ratio_moment (n t : ℝ) (ht : 0 ≤ t) (htn : t ≤ n) :
    (n + 1) * (1 - leftRatio n t * rightRatio n t) =
      1 + leftRatio n t + rightRatio n t +
        leftRatio n t * rightRatio n t := by
  have ha : n - t + 1 ≠ 0 := by linarith
  have hb : t + 1 ≠ 0 := by linarith
  unfold leftRatio rightRatio
  field_simp [ha, hb] <;> ring

theorem opposite_ratio_product (n t z : ℝ)
    (ht : 0 ≤ t) (htn : t ≤ n) (hz : 0 ≤ z) (hzn : z ≤ n) :
    (leftRatio n t - leftRatio n z) * (rightRatio n z - rightRatio n t) =
      ((n + 1)^2 * (t - z)^2) /
        ((n - t + 1) * (n - z + 1) * (t + 1) * (z + 1)) := by
  have ha : n - t + 1 ≠ 0 := by linarith
  have hb : n - z + 1 ≠ 0 := by linarith
  have hc : t + 1 ≠ 0 := by linarith
  have hd : z + 1 ≠ 0 := by linarith
  unfold leftRatio rightRatio
  field_simp [ha, hb, hc, hd] <;> ring

theorem pair_variance_budget (n k t z : ℝ)
    (ht : 0 ≤ t) (htk : t ≤ k) (hz : 0 ≤ z) (hzk : z ≤ k) (hkn : k ≤ n) :
    (t - z)^2 ≤ (k + 1)^2 *
      ((leftRatio n t - leftRatio n z) *
        (rightRatio n z - rightRatio n t)) := by
  have htn : t ≤ n := htk.trans hkn
  have hzn : z ≤ n := hzk.trans hkn
  have ha : 0 < n - t + 1 := by linarith
  have hb : 0 < n - z + 1 := by linarith
  have hc : 0 < t + 1 := by linarith
  have hd : 0 < z + 1 := by linarith
  have hnp : 0 ≤ n + 1 := by linarith
  have hkp : 0 ≤ k + 1 := by linarith
  have h1 : (n - t + 1) * (n - z + 1) ≤ (n + 1) * (n + 1) :=
    mul_le_mul (by linarith) (by linarith) hb.le hnp
  have h2 : (t + 1) * (z + 1) ≤ (k + 1) * (k + 1) :=
    mul_le_mul (by linarith) (by linarith) hd.le hkp
  have h3 := mul_le_mul h1 h2 (mul_nonneg hc.le hd.le) (mul_nonneg hnp hnp)
  have hD : (n - t + 1) * (n - z + 1) * (t + 1) * (z + 1) ≤
      (n + 1)^2 * (k + 1)^2 := by
    nlinarith only [h3]
  have hpos : 0 < (n - t + 1) * (n - z + 1) * (t + 1) * (z + 1) :=
    mul_pos (mul_pos (mul_pos ha hb) hc) hd
  rw [opposite_ratio_product n t z ht htn hz hzn, ← mul_div_assoc]
  apply (le_div_iff₀ hpos).2
  calc
    (t - z)^2 * ((n - t + 1) * (n - z + 1) * (t + 1) * (z + 1)) ≤
        (t - z)^2 * ((n + 1)^2 * (k + 1)^2) :=
      mul_le_mul_of_nonneg_left hD (sq_nonneg _)
    _ = (k + 1)^2 * ((n + 1)^2 * (t - z)^2) := by ring

#print axioms covariance_budget
#print axioms ratio_moment
#print axioms opposite_ratio_product
#print axioms pair_variance_budget

end Swarm.BBFM7.PosteriorVariance
