import Swarm.Contributions.BBFM7OuterUnconditionalCurvature

/-! Certificate-free signed low-frequency estimate on the actual moderate-tilt
source. Jensen is applied to the same dependent joint law, not to a
comparison distribution. The conservative asymptotic threshold makes all
Taylor and phase payments constant in the rescaled angle. -/

open Polynomial Finset BinaryResearch MeasureTheory Set
open scoped BigOperators Interval

namespace Swarm.BBFM7.ModerateJensen
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.AllPathReserve
open RetainedFourier.SourceTaylor
open ReferenceVariance ActualGaussianIntegral OuterReferenceMoments OuterDependentMoments
open ActualSignedArc128

noncomputable section
set_option maxHeartbeats 2000000

theorem joint_exp_jensen (d m : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (f : (ℕ → ℕ) → ℝ) :
    Real.exp (jointExpect d m m 0 z f) ≤
      jointExpect d m m 0 z (fun l => Real.exp (f l)) := by
  let E := jointExpect d m m 0 z
  let t := E f
  have hp (l : ℕ → ℕ) : Real.exp t * (1 + f l - t) ≤ Real.exp (f l) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f l-t)) (Real.exp_pos t).le
    rw [← Real.exp_add,show t+(f l-t)=f l by ring] at h
    linarith only [h]
  have h := joint_mono d m m 0 le_rfl z hz _ _ hp
  have he : (fun l => Real.exp t*(1+f l-t)) =
      (fun l => Real.exp t*f l+0*f l+Real.exp t*(1-t)) := by funext l; ring
  rw [he,joint_linear d m m 0 le_rfl z hz] at h
  change Real.exp t ≤ _
  change Real.exp t*t+0*t+Real.exp t*(1-t) ≤ _ at h
  linarith only [h]

lemma moderate_v0 (z : ℝ) (hz : 1/3 ≤ z) (hz1 : z ≤ 1) :
    (3/16:ℝ) ≤ variance (probability z) := by
  rw [logistic_variance z (by linarith)]
  apply (le_div_iff₀ (by positivity : 0 < (1+z)^2)).2
  nlinarith only [mul_nonneg (show 0 ≤ 3*z-1 by linarith) (show 0 ≤ 3-z by linarith)]

lemma moderate_v1 (z : ℝ) (hz : 1/3 ≤ z) (hz1 : z ≤ 1) :
    (9/100:ℝ) ≤ variance (probability (z^2)) := by
  rw [logistic_variance (z^2) (sq_nonneg z)]
  apply (le_div_iff₀ (by positivity : 0 < (1+z^2)^2)).2
  have hlo : (1/9:ℝ) ≤ z^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ z-1/3 by linarith) (show 0 ≤ z+1/3 by linarith)]
  have hhi : z^2 ≤ 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-z by linarith) (show 0 ≤ 1+z by linarith)]
  nlinarith only [mul_nonneg (show 0 ≤ 9*z^2-1 by linarith) (show 0 ≤ 9-z^2 by linarith)]

private lemma variance_nonneg_logistic (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ variance (probability z) := by rw [logistic_variance z hz]; positivity

theorem moderate_path_variance (d m : ℕ) (z : ℝ) (hz : 1/3 ≤ z) (hz1 : z ≤ 1)
    (l : ℕ → ℕ) (hl : CapOK (d+1) m l) :
    (9/25:ℝ)*(m:ℝ) ≤ bitsVariance (actualBits (d+1) m z l) := by
  have h := actual_variance_ge_reserve (d+1) m z l hl
  have hs : (m:ℝ)*min (2*variance (probability z)) (4*variance (probability (z^2))) ≤
      varianceReserve (d+1) m z := by
    unfold varianceReserve
    have h0 := Finset.single_le_sum
      (f := fun i : ℕ => (levelRow i m:ℝ)*((2:ℝ)^i)^2*
        min (2*variance (probability (levelTilt i z)))
          (4*variance (probability ((levelTilt i z)^2))))
      (fun i _ => mul_nonneg (by positivity)
        (le_min (mul_nonneg (by norm_num) (variance_nonneg_logistic _ (levelTilt_range i z (by linarith) hz1).1.le))
          (mul_nonneg (by norm_num) (variance_nonneg_logistic _ (sq_nonneg _)))))
      (show 0 ∈ range (d+1) by simp)
    simpa [levelRow,levelTilt] using h0
  have hmin : (9/25:ℝ) ≤ min (2*variance (probability z)) (4*variance (probability (z^2))) :=
    le_min (by linarith only [moderate_v0 z hz hz1]) (by linarith only [moderate_v1 z hz hz1])
  have hm := mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg m)
  linarith only [h,hs,hm]

private lemma group_nonneg (theta B : ℝ) (hB : 0 ≤ B) (a : Layer) (hz : 0 ≤ a.tilt) :
    0 ≤ groupPay theta B a := by
  unfold groupPay
  exact le_min (mul_nonneg (by norm_num)
    (clipped_nonneg _ _ hB _ (probability_bounds _ hz).1 (probability_bounds _ hz).2))
    (clipped_nonneg _ _ hB _ (probability_bounds _ (sq_nonneg a.tilt)).1
      (probability_bounds _ (sq_nonneg a.tilt)).2)

private lemma layer_groups_nonneg (d m : ℕ) (z w theta B : ℝ)
    (hz : 0 ≤ z) (hB : 0 ≤ B) (l : ℕ → ℕ) :
    0 ≤ groupTotal theta B (layers d m z w l) := by
  induction d generalizing m z w l with
  | zero => simp [layers,groupTotal]
  | succ d ih =>
    change 0 ≤ (m:ℝ)*groupPay theta B ⟨m,l 0,0,z,w⟩ +
      groupTotal theta B (layers d (m/2) (z^2) (2*w) (fun i => l (i+1)))
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg m) (group_nonneg theta B hB _ hz))
      (ih _ _ _ (sq_nonneg z) _)

private lemma angular_no_clip (z x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    variance (probability z)*(1-Real.cos x) ≤ 1/6 := by
  have hv := variance_quarter' (probability z)
  have hcos : 0 ≤ 1-Real.cos x := sub_nonneg.mpr (Real.cos_le_one _)
  have hsq : x^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1+x by linarith)]
  have hh : 1-Real.cos x ≤ 1/2 := by linarith only [Real.one_sub_sq_div_two_le_cos (x:=x),hsq]
  have h := mul_le_mul hv hh hcos (by norm_num : (0:ℝ) ≤ 1/4)
  linarith only [h]

theorem moderate_retained (d m : ℕ) (z theta : ℝ) (hz : 1/3 ≤ z) (hz1 : z ≤ 1)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1/2) (l : ℕ → ℕ) (hl : CapOK (d+1) m l) :
    retained 2 (factors (actualBits (d+1) m z l) theta) ≤
      (7/5:ℝ)*Real.exp (-(m:ℝ)*theta^2/7) := by
  have hz0 : 0 ≤ z := by linarith
  have h := dyadic_allpath_damping m d 0 z l hz0 hz1
    (fun i hi => hl i (by omega)) (Nat.zero_le _) theta (1/6) (by norm_num) 2
  rw [← layers_dyadic] at h
  have hcl1 : clipped theta (1/6) (probability z,1) =
      variance (probability z)*(1-Real.cos theta) := by
    unfold clipped angular
    simp only [one_mul]
    exact min_eq_left (angular_no_clip z theta ht0 (by linarith))
  have hcl2 : clipped theta (1/6) (probability (z^2),2) =
      variance (probability (z^2))*(1-Real.cos (2*theta)) := by
    unfold clipped angular
    exact min_eq_left (angular_no_clip (z^2) (2*theta) (by linarith) (by linarith))
  have hc1 := cosine_low theta (by rw [abs_of_nonneg ht0]; linarith)
  have hc2 := cosine_low (2*theta) (by rw [abs_of_nonneg (by linarith : 0 ≤ 2*theta)]; linarith)
  have h1 := mul_le_mul (moderate_v0 z hz hz1) hc1 (by positivity)
    (variance_nonneg_logistic z hz0)
  have h2 := mul_le_mul (moderate_v1 z hz hz1) hc2 (by positivity)
    (variance_nonneg_logistic (z^2) (sq_nonneg z))
  have hgrp : theta^2/7 ≤ groupPay theta (1/6) ⟨m,l 0,0,z,1⟩ := by
    unfold groupPay
    simp only [mul_one,hcl1,hcl2]
    exact le_min (by nlinarith only [h1,sq_nonneg theta]) (by nlinarith only [h2,sq_nonneg theta])
  have htail := layer_groups_nonneg d (m/2) (z^2) 2 theta (1/6) (sq_nonneg z) (by norm_num)
    (fun i => l (i+1))
  have hg : (m:ℝ)*theta^2/7 ≤ groupTotal theta (1/6) (layers (d+1) m z 1 l) := by
    rw [layers]
    rw [show (2*1:ℝ)=2 by norm_num]
    change _ ≤ (m:ℝ)*groupPay theta (1/6) ⟨m,l 0,0,z,1⟩ +
      groupTotal theta (1/6) (layers d (m/2) (z^2) 2 (fun i => l (i+1)))
    nlinarith only [mul_le_mul_of_nonneg_left hgrp (Nat.cast_nonneg m),htail]
  have he : Real.exp (1/3:ℝ) ≤ 7/5 := by
    have hh := (Real.exp_lt_two_add_div_two_sub (x:=(1/3:ℝ)) (by norm_num) (by norm_num)).le
    linarith only [hh]
  have harg : -(groupTotal theta (1/6) (layers (d+1) m z 1 l)) +
      ((0:ℕ)+(2:ℝ))*(1/6) ≤ -(m:ℝ)*theta^2/7+1/3 := by
    push_cast
    linarith only [hg]
  have hh := Real.exp_le_exp.mpr harg
  have hsplit : Real.exp (-(m:ℝ)*theta^2/7+1/3) =
      Real.exp (-(m:ℝ)*theta^2/7)*Real.exp (1/3) := by
    rw [Real.exp_add]
  have hconst : Real.exp (-(m:ℝ)*theta^2/7)*Real.exp (1/3) ≤
      (7/5:ℝ)*Real.exp (-(m:ℝ)*theta^2/7) := by
    have hmulexp := mul_le_mul_of_nonneg_left he
      (Real.exp_pos (-(m:ℝ)*theta^2/7)).le
    rwa [mul_comm (Real.exp (-(m:ℝ)*theta^2/7)) (7/5:ℝ)] at hmulexp
  have htarget : Real.exp (-(m:ℝ)*theta^2/7+1/3) ≤
      (7/5:ℝ)*Real.exp (-(m:ℝ)*theta^2/7) := by
    rw [hsplit]
    exact hconst
  change retained 2 (factors (actualBits (d+1) m z l) theta) ≤ _
  exact h.trans (hh.trans htarget)

lemma moderate_lambda (l : ℝ) (hz : 1/3 ≤ Real.exp (-l)) (hz' : Real.exp (-l) ≤ 8/9) :
    1/9 ≤ l ∧ l ≤ 2 := by
  constructor
  · linarith only [Real.add_one_le_exp (-l),hz']
  · by_contra! hh
    have h := Real.exp_le_exp.mpr (show -l ≤ -2 by linarith)
    have h2 : Real.exp (-2) ≤ (3/8:ℝ)^2 := by
      rw [show (-2:ℝ)= -1 + -1 by ring,Real.exp_add,pow_two]
      exact mul_le_mul exp_neg_one_upper exp_neg_one_upper (Real.exp_pos _).le (by norm_num)
    linarith only [hz,h,h2]

private lemma log_2m_bound (m : ℝ) (hm : 10^12 ≤ m) :
    Real.log (2*m) ≤ (30/1000000:ℝ)*Real.sqrt m := by
  have hm0 : 0 < m := by linarith
  let r := Real.sqrt m
  have hr : 0 < r := Real.sqrt_pos.mpr hm0
  have hr2 : r^2=m := Real.sq_sqrt hm0.le
  have hrM : 1000000 ≤ r := by
    have h := Real.sqrt_le_sqrt hm
    rw [show (10^12:ℝ) = (1000000:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1000000)] at h
    exact h
  have hE1 : (8/3:ℝ) ≤ Real.exp 1 := by
    have h := mul_le_mul_of_nonneg_right exp_neg_one_upper (Real.exp_pos 1).le
    rw [← Real.exp_add,show (-1:ℝ)+1=0 by ring,Real.exp_zero] at h
    linarith only [h]
  have hE := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/3) hE1 30
  rw [← Real.exp_nat_mul] at hE
  norm_num at hE
  have hbase : Real.log (2*10^12:ℝ) ≤ 30 := by
    have h : (2*10^12:ℝ) ≤ Real.exp 30 := by linarith only [hE]
    simpa only [Real.log_exp] using Real.log_le_log (by norm_num) h
  let u := r/1000000
  have hu : 0 < u := by dsimp [u]; positivity
  have hu1 : 1 ≤ u := by dsimp [u]; linarith
  have he : 2*m = (2*10^12:ℝ)*(u*u) := by dsimp [u]; nlinarith only [hr2]
  rw [he,Real.log_mul (by norm_num) (mul_ne_zero hu.ne' hu.ne'),Real.log_mul hu.ne' hu.ne']
  have hlog := Real.log_le_sub_one_of_pos hu
  dsimp [u] at hlog hu1
  dsimp [u,r]
  dsimp [r] at hlog hu1
  have h2log := add_le_add hlog hlog
  have hsum := add_le_add hbase h2log
  have harith : 30 + ((Real.sqrt m/1000000-1)+(Real.sqrt m/1000000-1)) ≤
      (30/1000000:ℝ)*Real.sqrt m := by
    nlinarith only [hu1]
  exact hsum.trans harith

lemma moderate_phase_L2 (d m k : ℕ) (l : ℝ) (hm : (10^12:ℝ) ≤ m)
    (hz : 1/3 ≤ Real.exp (-l)) (hz' : Real.exp (-l) ≤ 8/9)
    (hk : (k:ℝ) = refMean (d+1) m (Real.exp (-l)) - 4/(1-Real.exp (-l))) :
    jointExpect (d+1) m m 0 (Real.exp (-l))
      (fun a => (bitsMean (actualBits (d+1) m (Real.exp (-l)) a)-(k:ℝ))^2) ≤
        ((1536/1000000:ℝ)*Real.sqrt (m:ℝ))^2 := by
  let z := Real.exp (-l)
  let E := jointExpect (d+1) m m 0 z
  let r := Real.sqrt (m:ℝ)
  let S := 4/(1-z)
  let L := (1500/1000000:ℝ)*r
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := by linarith only [hz']
  obtain ⟨hl9,hl2⟩ := moderate_lambda l hz hz'
  have hl : 0 < l := by linarith
  have hm0 : 0 < (m:ℝ) := by linarith
  have hN : 20000 ≤ (m:ℝ)*l := by
    have h := mul_le_mul_of_nonneg_left hl9 hm0.le
    linarith only [h,hm]
  have hlog := Real.log_le_log (by positivity : 0 < (m:ℝ)*l)
    (mul_le_mul_of_nonneg_left hl2 hm0.le)
  rw [(show (m:ℝ)*2=2*(m:ℝ) by ring)] at hlog
  have hlog2 := log_2m_bound (m:ℝ) hm
  have hloss := joint_meanLoss_L2_le (d+1) m l hl hN
  have he : (fun a => (l*meanLoss (d+1) z a)^2) =
      (fun a => l^2*(meanLoss (d+1) z a)^2) := by funext a; ring
  change Real.sqrt (jointExpect (d+1) m m 0 z (fun a => (l*meanLoss (d+1) z a)^2)) ≤ _ at hloss
  rw [he,joint_scale (d+1) m m 0 le_rfl z hz0.le,Real.sqrt_mul (sq_nonneg l),Real.sqrt_sq hl.le] at hloss
  have hL : Real.sqrt (jointExpect (d+1) m m 0 z (fun a => (meanLoss (d+1) z a)^2)) ≤ L := by
    have h1 := mul_le_mul_of_nonneg_right hl9 (Real.sqrt_nonneg (jointExpect (d+1) m m 0 z (fun a => (meanLoss (d+1) z a)^2)))
    have hchain1 : (1/9:ℝ)*Real.sqrt (jointExpect (d+1) m m 0 z (fun a => (meanLoss (d+1) z a)^2)) ≤
        (11/2:ℝ)*Real.log ((m:ℝ)*l) := h1.trans hloss
    have hlogmul := mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 11/2)
    have hlog2mul := mul_le_mul_of_nonneg_left hlog2 (by norm_num : (0:ℝ) ≤ 11/2)
    have hchain2 : (11/2:ℝ)*Real.log ((m:ℝ)*l) ≤
        (11/2:ℝ)*((30/1000000:ℝ)*Real.sqrt (m:ℝ)) := hlogmul.trans hlog2mul
    have hbound : (1/9:ℝ)*Real.sqrt (jointExpect (d+1) m m 0 z (fun a => (meanLoss (d+1) z a)^2)) ≤
        (11/2:ℝ)*((30/1000000:ℝ)*Real.sqrt (m:ℝ)) := hchain1.trans hchain2
    have hmul := mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 9)
    have hleft : (9:ℝ)*((1/9:ℝ)*Real.sqrt (jointExpect (d+1) m m 0 z
        (fun a => (meanLoss (d+1) z a)^2))) =
        Real.sqrt (jointExpect (d+1) m m 0 z (fun a => (meanLoss (d+1) z a)^2)) := by ring
    have hright : (9:ℝ)*((11/2:ℝ)*((30/1000000:ℝ)*Real.sqrt (m:ℝ))) =
        (1485/1000000:ℝ)*Real.sqrt (m:ℝ) := by ring
    rw [hleft,hright] at hmul
    have hconst : (1485/1000000:ℝ)*Real.sqrt (m:ℝ) ≤
        (1500/1000000:ℝ)*Real.sqrt (m:ℝ) := by
      exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    dsimp [L,r]
    exact hmul.trans hconst
  have hrM : 1000000 ≤ r := by
    have h := Real.sqrt_le_sqrt hm
    rw [show (10^12:ℝ) = (1000000:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1000000)] at h
    exact h
  have hS : 0 ≤ S ∧ S ≤ 36 := by
    dsimp [S,z]
    have hpos : 0 < 1-Real.exp (-l) := by linarith only [hz']
    exact ⟨by positivity,(div_le_iff₀ hpos).2 (by linarith only [hz'])⟩
  have hS' : S ≤ (36/1000000:ℝ)*r := by linarith only [hS.2,hrM]
  have hsq : E (fun a => (meanLoss (d+1) z a)^2) ≤ L^2 := by
    have hn := joint_nonneg_all (d+1) m m 0 le_rfl z hz0.le _ (fun a => sq_nonneg (meanLoss (d+1) z a))
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hL 2
    rwa [Real.sq_sqrt hn] at hh
  have hpt (a : ℕ → ℕ) (ha : CapOK (d+1) m a) :
      (bitsMean (actualBits (d+1) m z a)-(k:ℝ))^2 ≤
        (meanLoss (d+1) z a)^2+S^2 := by
    rw [actual_mean (d+1) m z a ha,hk]
    change (refMean (d+1) m z-meanLoss (d+1) z a-(refMean (d+1) m z-S))^2 ≤ _
    nlinarith only [mul_nonneg hS.1 (meanLoss_nonneg (d+1) z hz0 hz1 a)]
  have hh := joint_mono_cap (d+1) m m 0 le_rfl z hz0.le _ _ hpt
  have hlin : (fun a => (meanLoss (d+1) z a)^2+S^2) =
    (fun a => 1*(meanLoss (d+1) z a)^2+0*(meanLoss (d+1) z a)^2+S^2) := by funext a; ring
  rw [hlin,joint_linear (d+1) m m 0 le_rfl z hz0.le] at hh
  have hSsq := pow_le_pow_left₀ hS.1 hS' 2
  change E (fun a => (bitsMean (actualBits (d+1) m z a)-(k:ℝ))^2) ≤ _
  dsimp [L] at hsq
  nlinarith only [hh,hsq,hSsq,sq_nonneg r]

/-- Jensen avoids any deterministic upper bound on the actual path variance.
The negative phase payment is damped by the root group's actual variance. -/
lemma moderate_gaussian_lower (m d k : ℕ) (l theta : ℝ)
    (hz : 1/3 ≤ Real.exp (-l)) (hz' : Real.exp (-l) ≤ 8/9)
    (hmeanV : jointExpect (d+1) m m 0 (Real.exp (-l))
      (fun a => bitsVariance (actualBits (d+1) m (Real.exp (-l)) a)) ≤ 19*(m:ℝ)) :
    let z := Real.exp (-l)
    let E := jointExpect (d+1) m m 0 z
    Real.exp (-(19:ℝ)*(m:ℝ)*theta^2/2) -
      Real.exp (-(m:ℝ)*theta^2/7)/2 *
        E (fun a => ((bitsMean (actualBits (d+1) m z a)-(k:ℝ))*theta)^2) ≤
          mixGaussian (d+1) m z theta k := by
  dsimp only
  let z := Real.exp (-l)
  let E := jointExpect (d+1) m m 0 z
  let Vj := fun a => bitsVariance (actualBits (d+1) m z a)
  let delta := fun a => (bitsMean (actualBits (d+1) m z a)-(k:ℝ))*theta
  let f := fun a => -(Vj a*theta^2/2)
  let C := Real.exp (-(m:ℝ)*theta^2/7)
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := by linarith only [hz']
  have hp (a : ℕ → ℕ) (ha : CapOK (d+1) m a) :
      Real.exp (f a)-(C/2)*(delta a)^2 ≤ shiftedGaussian (actualBits (d+1) m z a) theta (k:ℝ) := by
    have hvar := moderate_path_variance d m z hz hz1 a ha
    have hdamp : Real.exp (f a) ≤ C := by
      apply Real.exp_le_exp.mpr
      dsimp [f,Vj,C]
      have h := mul_le_mul_of_nonneg_right hvar (sq_nonneg theta)
      nlinarith only [h,mul_nonneg (Nat.cast_nonneg m) (sq_nonneg theta)]
    have hcos : 1-Real.cos (delta a) ≤ (delta a)^2/2 := by
      linarith only [Real.one_sub_sq_div_two_le_cos (x:=delta a)]
    have hc := mul_le_mul hcos hdamp (Real.exp_pos _).le (by positivity : 0 ≤ (delta a)^2/2)
    change _ ≤ Real.cos (delta a)*Real.exp (f a)
    linarith only [hc]
  have h := joint_mono_cap (d+1) m m 0 le_rfl z hz0.le _ _ hp
  have he : (fun a => Real.exp (f a)-(C/2)*(delta a)^2) =
      (fun a => 1*Real.exp (f a)+(-(C/2))*(delta a)^2+0) := by funext a; ring
  rw [he,joint_linear (d+1) m m 0 le_rfl z hz0.le] at h
  have hj := joint_exp_jensen (d+1) m z hz0.le f
  have hf : f = fun a => (-(theta^2/2))*Vj a := by funext a; dsimp [f]; ring
  have hfexp : (fun a => Real.exp (f a)) =
      (fun a => Real.exp ((-(theta^2/2))*Vj a)) := by
    funext a
    congr 1
    dsimp [f]
    ring
  rw [hf,joint_scale (d+1) m m 0 le_rfl z hz0.le,← hfexp] at hj
  have hE : Real.exp (-(19:ℝ)*(m:ℝ)*theta^2/2) ≤ Real.exp (-(theta^2/2)*E Vj) := by
    apply Real.exp_le_exp.mpr
    change E Vj ≤ 19*(m:ℝ) at hmeanV
    have hmul := mul_le_mul_of_nonneg_right hmeanV (sq_nonneg theta)
    linarith only [hmul]
  change _ ≤ mixGaussian (d+1) m z theta k
  change _ ≤ mixGaussian (d+1) m z theta k at h
  change Real.exp (-(theta^2/2)*jointExpect (d+1) m m 0 z Vj) ≤
    jointExpect (d+1) m m 0 z (fun a => Real.exp (f a)) at hj
  change Real.exp (-(19:ℝ)*(m:ℝ)*theta^2/2) - C/2*jointExpect (d+1) m m 0 z (fun a => (delta a)^2) ≤ _
  dsimp [E] at hE
  linarith only [h,hj,hE]

lemma moderate_mean_variance (m : ℕ) (l : ℝ) (hm : (10^12:ℝ) ≤ m)
    (hz : 1/3 ≤ Real.exp (-l)) (hz' : Real.exp (-l) ≤ 8/9) :
    jointExpect (Nat.log 2 m+1) m m 0 (Real.exp (-l))
      (fun a => bitsVariance (actualBits (Nat.log 2 m+1) m (Real.exp (-l)) a)) ≤ 19*(m:ℝ) := by
  let d := Nat.log 2 m+1
  let z := Real.exp (-l)
  let E := jointExpect d m m 0 z
  have hz0 : 0 < z := Real.exp_pos _
  obtain ⟨hl9,_⟩ := moderate_lambda l hz hz'
  have hl : 0 < l := by linarith
  have hV := variance_small_upper m l hl
  have hV' : V m l ≤ 18*(m:ℝ) := hV.trans ((div_le_iff₀ hl).2 (by
    nlinarith only [mul_le_mul_of_nonneg_left hl9 (Nat.cast_nonneg m)]))
  have hvar := joint_varShift_le d m l hl
  have hvar' : E (varShift d z) ≤ 729 := hvar.trans ((div_le_iff₀ (sq_pos_of_pos hl)).2 (by
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/9) hl9 2]))
  have hpt (a : ℕ → ℕ) (ha : CapOK d m a) :
      bitsVariance (actualBits d m z a) ≤ V m l + varShift d z a := by
    rw [actual_variance d m z a ha,refVariance_eq_V]
  have hh := joint_mono_cap d m m 0 le_rfl z hz0.le _ _ hpt
  have he : (fun a => V m l+varShift d z a) =
    (fun a => 1*varShift d z a+0*varShift d z a+V m l) := by funext a; ring
  rw [he,joint_linear d m m 0 le_rfl z hz0.le] at hh
  change E _ ≤ _
  linarith only [hh,hvar',hV',hm]

def errorPoly (s : ℝ) : ℝ :=
    (1536^2/10^12:ℝ)*s^2+(154100/10^12:ℝ)*s^4+(3100/10^12:ℝ)*s^6

/-- Unconditional signed low-arc lower bound at the original moderate saddle.
Every constant is analytic and independent of the depth, row, and tilt. -/
theorem moderate_phase_lower_scaled (m k : ℕ) (l s : ℝ)
    (hm : (10^12:ℝ) ≤ m)
    (hz : 1/3 ≤ Real.exp (-l)) (hz' : Real.exp (-l) ≤ 8/9)
    (hk : (k:ℝ) = refMean (Nat.log 2 m+1) m (Real.exp (-l)) - 4/(1-Real.exp (-l)))
    (hs0 : 0 ≤ s) (hs1 : s ≤ Real.sqrt (m:ℝ)/2) :
    Real.exp (-(19/2:ℝ)*s^2)-Real.exp (-s^2/7)*errorPoly s ≤
      ExactFourier.phase (numB (2*m)) (Real.exp (-l)) k (s/Real.sqrt (m:ℝ)) := by
  let d := Nat.log 2 m
  let r := Real.sqrt (m:ℝ)
  let z := Real.exp (-l)
  let t := s/r
  let E := jointExpect (d+1) m m 0 z
  let A := (1536/1000000:ℝ)*s
  let T := (66/1000000:ℝ)*s^3
  let U := (330/10^12:ℝ)*s^4
  let C := Real.exp (-s^2/7)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r^2=(m:ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have hrM : 1000000 ≤ r := by
    have h := Real.sqrt_le_sqrt hm
    rw [show (10^12:ℝ) = (1000000:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1000000)] at h
    exact h
  have ht0 : 0 ≤ t := div_nonneg hs0 hr.le
  have ht1 : t ≤ 1/2 := (div_le_iff₀ hr).2 (by linarith only [hs1])
  have hts : r*t=s := by dsimp [t]; field_simp [hr.ne']
  have hmts : (m:ℝ)*t^2=s^2 := by
    rw [← hr2,← mul_pow,hts]
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := by linarith only [hz']
  obtain ⟨hl9,_⟩ := moderate_lambda l hz hz'
  have hl : 0 < l := by linarith
  have hL := moderate_phase_L2 d m k l hm hz hz' hk
  have he : (fun a => ((bitsMean (actualBits (d+1) m z a)-(k:ℝ))*t)^2) =
      (fun a => t^2*(bitsMean (actualBits (d+1) m z a)-(k:ℝ))^2) := by funext a; ring
  have hL' : E (fun a => ((bitsMean (actualBits (d+1) m z a)-(k:ℝ))*t)^2) ≤ A^2 := by
    change jointExpect (d+1) m m 0 z _ ≤ _
    rw [he,joint_scale (d+1) m m 0 le_rfl z hz0.le]
    have h := mul_le_mul_of_nonneg_left hL (sq_nonneg t)
    change t^2*E (fun a => (bitsMean (actualBits (d+1) m z a)-(k:ℝ))^2) ≤
      t^2*((1536/1000000:ℝ)*r)^2 at h
    have hrew : t^2*((1536/1000000:ℝ)*r)^2 = A^2 := by dsimp [A]; rw [← mul_pow]; congr 1; nlinarith only [hts]
    rw [← hrew]
    exact h
  have hcost := small_tilt_costs m d l t hl.le
  rw [abs_of_nonneg ht0] at hcost
  have h3 : cubicBudget m d z t ≤ 66*(m:ℝ)*t^3 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl)
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/9) hl9 2
    have hh := mul_le_mul_of_nonneg_right hp (show 0 ≤ 66*(m:ℝ)*t^3 by positivity)
    nlinarith only [hcost.1,hh,show 0 ≤ (m:ℝ)*t^3 by positivity]
  have h4 : fourthBudget m d z t ≤ 330*(m:ℝ)*t^4 := by
    apply le_of_mul_le_mul_left _ (pow_pos hl 3)
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/9) hl9 3
    have hh := mul_le_mul_of_nonneg_right hp (show 0 ≤ 330*(m:ℝ)*t^4 by positivity)
    nlinarith only [hcost.2,hh,show 0 ≤ (m:ℝ)*t^4 by positivity]
  have htbound : t ≤ s/1000000 := by
    apply (div_le_iff₀ hr).2
    have hh := mul_le_mul_of_nonneg_left hrM (show 0 ≤ s/1000000 by positivity)
    linarith only [hh]
  have hT : cubicBudget m d z t ≤ T := h3.trans (by
    rw [show 66*(m:ℝ)*t^3=66*((m:ℝ)*t^2)*t by ring,hmts]
    dsimp [T]
    nlinarith only [mul_le_mul_of_nonneg_left htbound (sq_nonneg s)])
  have hU : fourthBudget m d z t ≤ U := h4.trans (by
    rw [show 330*(m:ℝ)*t^4=330*((m:ℝ)*t^2)*t^2 by ring,hmts]
    dsimp [U]
    have hh := pow_le_pow_left₀ ht0 htbound 2
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg s)])
  have hpay (a : ℕ → ℕ) (ha : CapOK (d+1) m a) :
    retained 2 (factors (actualBits (d+1) m z a) t) ≤ (7/5:ℝ)*C ∧
    sumE (factors (actualBits (d+1) m z a) t) ≤ U ∧
    sumI (factors (actualBits (d+1) m z a) t) ≤ T := by
    have hh := moderate_retained d m z t hz hz1 ht0 ht1 a ha
    rw [(show -(m:ℝ)*t^2/7=-(s^2)/7 by linarith only [hmts])] at hh
    have hc := literal_costs m d 0 z t a hz0.le hz1
      (fun i hi => ha i (by omega)) (Nat.zero_le _)
    simp only [factors,actualBits_dyadic] at hh ⊢
    exact ⟨hh,hc.2.trans hU,hc.1.trans hT⟩
  have herr := actual_mixture_error d m z t k hz0.le hz1 ((7/5:ℝ)*C) U T A
    (by dsimp [C]; positivity) (by dsimp [T]; positivity) (by dsimp [A]; positivity) hL' hpay
  rw [jointPhase_eq (d+1) m (Nat.lt_pow_succ_log_self (by norm_num) m) z hz0.le k t] at herr
  have hg := moderate_gaussian_lower m d k l t hz hz' (moderate_mean_variance m l hm hz hz')
  change Real.exp (-(19:ℝ)*(m:ℝ)*t^2/2) - Real.exp (-(m:ℝ)*t^2/7)/2 *
      E (fun a => ((bitsMean (actualBits (d+1) m z a)-(k:ℝ))*t)^2) ≤ mixGaussian (d+1) m z t k at hg
  rw [(show -(19:ℝ)*(m:ℝ)*t^2/2=-(19/2:ℝ)*s^2 by linarith only [hmts]),
      (show -(m:ℝ)*t^2/7=-(s^2)/7 by linarith only [hmts])] at hg
  have hpen := mul_le_mul_of_nonneg_left hL' (show 0 ≤ C/2 by dsimp [C]; positivity)
  have hscalar : A^2/2+(7/5:ℝ)*(U+T^2/2+A*T) ≤ errorPoly s := by
    dsimp [A,U,T,errorPoly]
    nlinarith only [sq_nonneg s,pow_nonneg hs0 4,pow_nonneg hs0 6]
  have hp := mul_le_mul_of_nonneg_left hscalar (Real.exp_pos (-s^2/7)).le
  change _ ≤ ExactFourier.phase (numB (2*m)) z k t
  have hlo := (abs_le.mp herr).1
  change Real.exp (-(19/2:ℝ)*s^2)-C/2*E (fun a => ((bitsMean (actualBits (d+1) m z a)-(k:ℝ))*t)^2) ≤ _ at hg
  change C*(A^2/2+(7/5:ℝ)*(U+T^2/2+A*T)) ≤ C*errorPoly s at hp
  nlinarith only [hg,hpen,hlo,hp]

end
end Swarm.BBFM7.ModerateJensen

#print axioms Swarm.BBFM7.ModerateJensen.joint_exp_jensen
#print axioms Swarm.BBFM7.ModerateJensen.moderate_phase_lower_scaled
