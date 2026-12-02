import Swarm.Contributions.BBFM7DirectReferenceMerge

/-! Literal source transport and unconditional finite marginal envelopes
for the direct reference comparison. No independence or joint moment
certificate is needed. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.DirectReferenceComparison

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open AllTiltDisplacement OuterDependentMoments
noncomputable section
set_option maxHeartbeats 2000000

lemma centered_list_eq (d m : ℕ) (z w theta : ℝ) (lag : ℕ → ℕ) :
    ((pathBits (layers d m z w lag)).map
      (fun a => centered a.1 (a.2*theta))).prod = pathC d m z w theta lag := by
  induction d generalizing m z w lag with
  | zero => simp [layers, pathBits, pathC]
  | succ d ih =>
    rw [layers, pathBits, List.map_append, List.prod_append, ih, pathC]
    simp only [layerBits, Nat.sub_zero, List.map_append, List.prod_append,
      List.map_replicate, List.prod_replicate]

theorem actual_centered_product (d m : ℕ) (z theta : ℝ) (lag : ℕ → ℕ) :
    ((factors (actualBits d m z lag) theta).map toComplex).prod =
      pathC d m z 1 theta lag := by
  rw [factors, actualBits, List.map_map]
  exact centered_list_eq d m z 1 theta lag

def rotate (h : ℝ) (c : ℂ) : ℝ := Real.cos h*c.re-Real.sin h*c.im

lemma rotate_diff (h : ℝ) (a b : ℂ) :
    |rotate h a-rotate h b| ≤ ‖a-b‖ := by
  have hcis : ‖cis h‖ = 1 := by
    unfold cis
    rw [Complex.norm_exp]
    simp
  have he : rotate h a-rotate h b = (cis h*(a-b)).re := by
    simp only [rotate, Complex.mul_re, Complex.sub_re, Complex.sub_im, cis_re, cis_im]
    ring
  rw [he]
  calc
    _ ≤ ‖cis h*(a-b)‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [norm_mul, hcis, one_mul]

/-- This is an inequality for the actual joint phase, with the original
random displacement retained in the rotation of the fixed reference.
In particular it does not substitute a reference lag law. -/
theorem joint_reference_lower (d m k : ℕ) (z theta : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    jointExpect (d+1) m m 0 z (fun lag =>
      rotate ((bitsMean (actualBits (d+1) m z lag)-(k:ℝ))*theta)
        (pathC (d+1) m z 1 theta (fun _ => 0)) -
      ‖centered (probability z) (1*theta)‖^(2*(m-lag 0)) *
        (9*theta^2*mergeWeight (d+1) z 1 lag))
      ≤ jointPhase (d+1) m z k theta := by
  rw [jointPhase_rotated _ _ _ _ _ hz]
  apply joint_mono_cap (d+1) m m 0 le_rfl z hz
  intro lag hcap
  let h := (bitsMean (actualBits (d+1) m z lag)-(k:ℝ))*theta
  have hb := rotate_diff h (pathC (d+1) m z 1 theta lag)
    (pathC (d+1) m z 1 theta (fun _ => 0))
  have he := retained_root_comparison d m z 1 theta lag hz hz1 hcap
  have hh := (abs_le.mp (hb.trans he)).1
  rw [rotated, actual_centered_product]
  change rotate h (pathC (d+1) m z 1 theta (fun _ => 0)) -
      ‖centered (probability z) (1*theta)‖^(2*(m-lag 0)) *
        (9*theta^2*mergeWeight (d+1) z 1 lag) ≤
    rotate h (pathC (d+1) m z 1 theta lag)
  linarith only [hh]

lemma mergeWeight_eq_sum (d : ℕ) (z w : ℝ) (lag : ℕ → ℕ) :
    mergeWeight d z w lag =
      ∑ i ∈ range d, (w*(2:ℝ)^i)^2*probability (levelTilt i z)*(lag i:ℝ) := by
  induction d generalizing z w lag with
  | zero => simp [mergeWeight]
  | succ d ih =>
    rw [mergeWeight, ih, Finset.sum_range_succ']
    have hs : (∑ i ∈ range d, ((2*w)*(2:ℝ)^i)^2 *
          probability (levelTilt i (z^2))*(lag (i+1):ℝ)) =
        ∑ i ∈ range d, (w*(2:ℝ)^(i+1))^2 *
          probability (levelTilt (i+1) z)*(lag (i+1):ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [levelTilt, pow_succ]
      ring
    rw [hs]
    simp only [levelTilt, pow_zero, mul_one]
    ring

/-- The exact dependent marginal has both its stochastic and capacity
bounds. The minimum is taken independently at each scale, not on a
surrogate product distribution. -/
theorem actual_first_marginal_min (d i m : ℕ) (z : ℝ)
    (hi : i < d) (hz : 0 < z) (hz1 : z ≤ 1) :
    jointExpect d m m 0 z (fun lag => probability (levelTilt i z)*(lag i:ℝ)) ≤
      min (3/2) (levelTilt i z*(levelRow i m:ℝ)) := by
  rw [joint_marginal d i m m 0 hi le_rfl z hz.le
    (fun l => probability (levelTilt i z)*(l:ℝ))]
  exact le_min
    (by simpa only [probability, SmallTilt.prob] using
      (actual_scaled_lag_moments i m 0 z hz hz1).1)
    (by simpa only [probability, SmallTilt.prob] using
      (capacity_moments i m 0 z hz hz1).1)

theorem actual_second_marginal_min (d i m : ℕ) (z : ℝ)
    (hi : i < d) (hz : 0 < z) (hz1 : z ≤ 1) :
    Real.sqrt (jointExpect d m m 0 z
      (fun lag => (probability (levelTilt i z)*(lag i:ℝ))^2)) ≤
        min 2 (levelTilt i z*(levelRow i m:ℝ)) := by
  rw [joint_marginal d i m m 0 hi le_rfl z hz.le
    (fun l => (probability (levelTilt i z)*(l:ℝ))^2)]
  apply le_min
  · have h := (actual_scaled_lag_moments i m 0 z hz hz1).2
    have hs := Real.sqrt_le_sqrt h
    apply hs.trans (by
      calc Real.sqrt 3 ≤ Real.sqrt (2^2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num))
  · simpa only [probability, SmallTilt.prob] using (capacity_moments i m 0 z hz hz1).2

theorem joint_mergeWeight_le (d m : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    jointExpect d m m 0 z (mergeWeight d z 1) ≤
      ∑ i ∈ range d, ((2:ℝ)^i)^2 *
        min (3/2) (levelTilt i z*(levelRow i m:ℝ)) := by
  have he : mergeWeight d z 1 =
      (fun lag => ∑ i ∈ range d, ((2:ℝ)^i)^2 *
        (probability (levelTilt i z)*(lag i:ℝ))) := by
    funext lag
    rw [mergeWeight_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [one_mul]
    ring
  rw [he, joint_sum d m m 0 le_rfl z hz.le]
  apply Finset.sum_le_sum
  intro i hi
  rw [joint_scale d m m 0 le_rfl z hz.le]
  exact mul_le_mul_of_nonneg_left
    (actual_first_marginal_min d i m z (mem_range.mp hi) hz hz1) (sq_nonneg _)

/-- One high-stride L2 contribution after normalization by sqrt(m).
This is the point where the cap and stochastic bound are multiplied,
rather than attempting a logarithmic moving cutoff. -/
theorem high_stride_L2 (x w r M : ℝ) (hx : 0 ≤ x)
    (hw : 0 ≤ w) (hr : 0 ≤ r) (hm : 0 < M)
    (hsmall : x ≤ 2) (hcap : w*x ≤ M*r) :
    w*x/Real.sqrt M ≤ 2*Real.sqrt (w*r) := by
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.2 hm
  have h1 : (w*x)^2 ≤ 2*w*M*r := by
    have ha := mul_le_mul_of_nonneg_left hsmall (mul_nonneg (sq_nonneg w) hx)
    have hb := mul_le_mul_of_nonneg_left hcap (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hw)
    nlinarith only [ha,hb]
  have h2 : (w*x)^2 ≤ (2*Real.sqrt (w*r)*Real.sqrt M)^2 := by
    have h3 : (2*Real.sqrt (w*r)*Real.sqrt M)^2 = 4*w*r*M := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hw hr), Real.sq_sqrt hm.le]
      ring
    rw [h3]
    nlinarith only [h1, mul_nonneg (mul_nonneg hw hr) hm.le]
  exact (div_le_iff₀ hs).2
    ((sq_le_sq₀ (mul_nonneg hw hx) (by positivity)).mp h2)

#print axioms joint_reference_lower
#print axioms joint_mergeWeight_le
#print axioms actual_second_marginal_min
#print axioms high_stride_L2

end
end Swarm.BBFM7.DirectReferenceComparison
