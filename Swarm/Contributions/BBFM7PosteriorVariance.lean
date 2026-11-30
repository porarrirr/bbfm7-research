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

/-- The exact covariance budget uses the full normalized PC slack, rather
than a one-sided bound valid only at small indices. -/
theorem exact_covariance_slack (n U V W : ℝ)
    (hmoment : (n + 1) * (1 - W) = 1 + U + V + W) :
    (n + 2) * (U * V - W) +
      (n - U - V - (n - 2) * U * V) = 4 * U * V := by
  nlinarith only [hmoment]

/-- The actual neighboring coefficient ratios may include extra boundary
terms; the posterior expectations are smaller than those ratios. -/
theorem covariance_budget_all (n U V W U' V' : ℝ)
    (hn : 2 ≤ n) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hU : U ≤ U') (hV : V ≤ V')
    (hmoment : (n + 1) * (1 - W) = 1 + U + V + W)
    (hpc : 0 ≤ n - U' - V' - (n - 2) * U' * V') :
    (n + 2) * (U * V - W) ≤
      4 - (n - U' - V' - (n - 2) * U' * V') := by
  have hprod : U * V ≤ U' * V' := mul_le_mul hU hV hv (hu.trans hU)
  have hprod' : (n - 2) * (U * V) ≤ (n - 2) * (U' * V') :=
    mul_le_mul_of_nonneg_left hprod (by linarith)
  have hs0 : n - U' - V' - (n - 2) * U' * V' ≤
      n - U - V - (n - 2) * U * V := by
    nlinarith only [hprod', hU, hV]
  have huv : U * V ≤ 1 := by
    by_contra! h
    have hsum : 2 < U + V := by
      by_contra! hc
      have hnon := mul_nonneg (show 0 ≤ 2 - U - V by linarith)
        (show 0 ≤ 2 + U + V by linarith)
      nlinarith only [hnon, sq_nonneg (U - V), h]
    have hnon := mul_nonneg (show 0 ≤ n - 2 by linarith)
      (show 0 ≤ U * V - 1 by linarith)
    nlinarith only [hs0, hpc, hsum, hnon]
  nlinarith only [exact_covariance_slack n U V W hmoment, hs0, huv]

/-- Unlike pair_variance_budget, this is useful when the sampled index is
in the linear bulk. Averaging it gives an O(n) variance bound. -/
theorem global_pair_variance_budget (n t z : ℝ)
    (ht : 0 ≤ t) (htn : t ≤ n) (hz : 0 ≤ z) (hzn : z ≤ n) :
    16 * (n + 1)^2 * (t - z)^2 ≤ (n + 2)^4 *
      ((leftRatio n t - leftRatio n z) *
        (rightRatio n z - rightRatio n t)) := by
  have ha : 0 < n - t + 1 := by linarith
  have hb : 0 < n - z + 1 := by linarith
  have hc : 0 < t + 1 := by linarith
  have hd : 0 < z + 1 := by linarith
  have htbound : (n - t + 1) * (t + 1) ≤ (n + 2)^2 / 4 := by
    nlinarith only [sq_nonneg (n - 2 * t)]
  have hzbound : (n - z + 1) * (z + 1) ≤ (n + 2)^2 / 4 := by
    nlinarith only [sq_nonneg (n - 2 * z)]
  have hprod := mul_le_mul htbound hzbound (mul_nonneg hb.le hd.le)
    (show 0 ≤ (n + 2)^2 / 4 by positivity)
  have hD : 16 * ((n - t + 1) * (n - z + 1) * (t + 1) * (z + 1))
      ≤ (n + 2)^4 := by
    nlinarith only [hprod]
  have hpos : 0 < (n - t + 1) * (n - z + 1) * (t + 1) * (z + 1) :=
    mul_pos (mul_pos (mul_pos ha hb) hc) hd
  rw [opposite_ratio_product n t z ht htn hz hzn, ← mul_div_assoc]
  apply (le_div_iff₀ hpos).2
  calc
    (16 * (n + 1)^2 * (t - z)^2) *
        ((n - t + 1) * (n - z + 1) * (t + 1) * (z + 1)) =
      (16 * ((n - t + 1) * (n - z + 1) * (t + 1) * (z + 1))) *
        ((n + 1)^2 * (t - z)^2) := by ring
    _ ≤ (n + 2)^4 * ((n + 1)^2 * (t - z)^2) :=
      mul_le_mul_of_nonneg_right hD (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Scalar certificate for the infinite generic shifted-slice obstruction
in the note. The B triple is linear with unit increment. -/
theorem mixed_slope_failure_of_linear_triple (a b c e : ℝ)
    (hb : 0 < b)
    (hL : 4 * b ≤ e * (b - a))
    (hR : 4 * b ≤ e * (c - b)) :
    b^2 * (e^2 - (e-1)*(e+1)) <
      2 * (a*e-(e-1)*b) * ((e+1)*b-c*e) := by
  have hx : 3*b ≤ (e-1)*b-a*e := by nlinarith only [hL]
  have hy : 3*b ≤ c*e-(e+1)*b := by nlinarith only [hR]
  have hprod := mul_le_mul hx hy (show 0 ≤ 3*b by linarith)
    (show 0 ≤ (e-1)*b-a*e by linarith)
  have hb2 : 0 < b*b := mul_pos hb hb
  nlinarith only [hprod, hb2]

/-- Triangular lower sequence and parity sums O, O+J. This certificate
shows the obstruction without taking a limit in the plateau mass. -/
theorem triangular_plateau_failure (s O J : ℝ)
    (hs : 1 ≤ s) (ho : 0 < O) (hj : 0 ≤ J)
    (hmass : (4*s-1)*J ≤ 2*O) :
    let a := (s-1)*(O+J)
    let b := s*O
    let c := (s+1)*(O+J)
    let e := 9*s
    b^2 * (e^2 - (e-1)*(e+1)) <
      2 * (a*e-(e-1)*b) * ((e+1)*b-c*e) := by
  dsimp
  have hso : 0 < s*O := mul_pos (by linarith) ho
  have hgapL : O/2 ≤ s*O-(s-1)*(O+J) := by
    nlinarith only [hmass, hj]
  have hgapR : O ≤ (s+1)*(O+J)-s*O := by
    nlinarith only [mul_nonneg (show 0 ≤ s+1 by linarith) hj]
  apply mixed_slope_failure_of_linear_triple _ _ _ _ hso
  · have h := mul_le_mul_of_nonneg_left hgapL (show 0 ≤ 9*s by linarith)
    nlinarith only [h, hso]
  · have h := mul_le_mul_of_nonneg_left hgapR (show 0 ≤ 9*s by linarith)
    nlinarith only [h, hso]

#print axioms exact_covariance_slack
#print axioms covariance_budget_all
#print axioms global_pair_variance_budget
#print axioms mixed_slope_failure_of_linear_triple
#print axioms triangular_plateau_failure

end Swarm.BBFM7.PosteriorVariance
