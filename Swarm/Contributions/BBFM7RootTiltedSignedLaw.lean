import Swarm.Contributions.BBFM7OuterDependentMoments

/-!
A root exponential change of measure on the literal source law.
Unlike a bound on a bad-path probability, this changes only the
first marginal and leaves every actual child transition unchanged.
This is the same measure needed by BOTH the signed Gaussian phase
deficit and the mixed Taylor term of the large-tilt curvature proof.
-/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.RootTiltedSigned

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open OuterDependentMoments (joint_cauchy_schwarz joint_nonneg_all)

noncomputable section
set_option maxHeartbeats 2000000

def rootWeight (q : ℝ) (l : ℕ → ℕ) : ℝ := q^(l 0)

def tiltedWeight (m : ℕ) (z q : ℝ) (i : ℕ) : ℝ :=
  excessWeight m m 0 z i*q^i

def tiltMass (d m : ℕ) (z q : ℝ) : ℝ :=
  jointExpect (d+1) m m 0 z (rootWeight q)

def tiltExpect (d m : ℕ) (z q : ℝ) (f : (ℕ → ℕ) → ℝ) : ℝ :=
  jointExpect (d+1) m m 0 z (fun l => rootWeight q l*f l) /
    tiltMass d m z q

private lemma pow_ge_one (q : ℝ) (hq : 1 ≤ q) (n : ℕ) : 1 ≤ q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact ih.trans (by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hq (show 0 ≤ q^n by positivity))

lemma tiltMass_ge_one (d m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q) :
    1 ≤ tiltMass d m z q := by
  have h := joint_mono (d+1) m m 0 le_rfl z hz
    (fun _ => 1) (rootWeight q) (fun l => pow_ge_one q hq (l 0))
  rw [joint_const (d+1) m m 0 le_rfl z hz 1] at h
  exact h

/-- Exact disintegration: the new root weights multiply the original
source-block masses by q^i, and the entire child law is UNCHANGED. -/
theorem root_disintegrate (d m : ℕ) (z q : ℝ) (_hz : 0 ≤ z)
    (f : (ℕ → ℕ) → ℝ) :
    jointExpect (d+1) m m 0 z (fun l => rootWeight q l*f l) =
      weighted (tiltedWeight m z q) (fun i =>
        jointExpect d (m/2) ((m-i)/2) 0 (z^2) (fun t => f (consLag i t))) (m+1) /
      weighted (excessWeight m m 0 z) (fun _ => 1) (m+1) := by
  rw [jointExpect]
  have he : (fun i : ℕ => jointExpect d (m/2) ((m-i)/2) 0 (z^2)
      (fun t => rootWeight q (consLag i t)*f (consLag i t))) =
      (fun i => q^i*jointExpect d (m/2) ((m-i)/2) 0 (z^2)
        (fun t => f (consLag i t))) := by
    funext i
    simp only [rootWeight,consLag]
    exact joint_scale d (m/2) ((m-i)/2) 0 (by omega) (z^2) (sq_nonneg z)
      (q^i) (fun t => f (consLag i t))
  rw [he]
  unfold conditional
  simp only [Nat.sub_self,zero_add,Nat.sub_zero]
  congr 1
  unfold weighted tiltedWeight
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma weighted_root_positive (m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q) :
    0 < weighted (tiltedWeight m z q) (fun _ => 1) (m+1) := by
  have h := normalizer_pos m m 0 le_rfl z hz
  simp only [Nat.sub_zero] at h
  apply h.trans_le
  unfold weighted tiltedWeight
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (pow_ge_one q hq i)
    (excessWeight_nonneg m m 0 z hz i)
  simpa only [mul_one] using h

lemma tiltMass_eq (d m : ℕ) (z q : ℝ) (hz : 0 ≤ z) :
    tiltMass d m z q =
      weighted (tiltedWeight m z q) (fun _ => 1) (m+1) /
      weighted (excessWeight m m 0 z) (fun _ => 1) (m+1) := by
  have h := root_disintegrate d m z q hz (fun _ => 1)
  simp only [mul_one] at h
  have he : (fun i : ℕ => jointExpect d (m/2) ((m-i)/2) 0 (z^2)
      (fun _ => (1:ℝ))) = (fun _ => 1) := by
    funext i
    exact joint_const d (m/2) ((m-i)/2) 0 (by omega) (z^2) (sq_nonneg z) 1
  rw [he] at h
  exact h

theorem tilted_disintegrate (d m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q)
    (f : (ℕ → ℕ) → ℝ) :
    tiltExpect d m z q f =
      weighted (tiltedWeight m z q) (fun i =>
        jointExpect d (m/2) ((m-i)/2) 0 (z^2) (fun t => f (consLag i t))) (m+1) /
      weighted (tiltedWeight m z q) (fun _ => 1) (m+1) := by
  unfold tiltExpect
  rw [root_disintegrate d m z q hz f,tiltMass_eq d m z q hz]
  have h := normalizer_pos m m 0 le_rfl z hz
  have h' := weighted_root_positive m z q hz hq
  simp only [Nat.sub_zero] at h
  field_simp [h.ne',h'.ne']

theorem tilted_root_marginal (d m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q)
    (f : ℕ → ℝ) :
    tiltExpect d m z q (fun l => f (l 0)) =
      weighted (tiltedWeight m z q) f (m+1) /
      weighted (tiltedWeight m z q) (fun _ => 1) (m+1) := by
  rw [tilted_disintegrate d m z q hz hq]
  congr 2
  funext i
  exact joint_const d (m/2) ((m-i)/2) 0 (by omega) (z^2) (sq_nonneg z) (f i)

theorem tilted_child_marginal (d i m : ℕ) (hi : i < d)
    (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q) (f : ℕ → ℝ) :
    tiltExpect d m z q (fun l => f (l (i+1))) =
      weighted (tiltedWeight m z q) (fun j =>
        pathExpect i (m/2) ((m-j)/2) 0 (z^2) f) (m+1) /
      weighted (tiltedWeight m z q) (fun _ => 1) (m+1) := by
  rw [tilted_disintegrate d m z q hz hq]
  congr 2
  funext j
  exact joint_marginal d i (m/2) ((m-j)/2) 0 hi (by omega) (z^2) (sq_nonneg z) f

lemma tiltedWeight_step (m : ℕ) (z q : ℝ) (hz : 0 < z) (hq : 0 ≤ q) (i : ℕ) :
    tiltedWeight m z q (i+1) ≤ (rho z*q)*tiltedWeight m z q i := by
  unfold tiltedWeight
  rw [pow_succ]
  calc
    _ ≤ (rho z*excessWeight m m 0 z i)*(q^i*q) :=
      mul_le_mul_of_nonneg_right (excessWeight_step m m 0 le_rfl z hz i)
        (mul_nonneg (pow_nonneg hq _) hq)
    _ = _ := by ring

/-- The factorial-moment recurrence preserves the centered root
deficit. A separate bound on the uncentered second moment would
lose the cancellation of the linear term. -/
theorem factorial_second_payment (w : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (hr : 0 ≤ r) (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, w (i+1) ≤ r*w i) :
    (1-r)*weighted w (fun i => (i:ℝ)^2) (n+1) ≤
      (1+r)*weighted w (fun i => (i:ℝ)) (n+1) := by
  let f : ℕ → ℝ := fun i => (i:ℝ)^2-(i:ℝ)
  have hf (i : ℕ) : 0 ≤ f i := by
    cases i with
    | zero => simp [f]
    | succ j =>
      dsimp [f]
      push_cast
      nlinarith only [Nat.cast_nonneg (α := ℝ) j,sq_nonneg (j:ℝ)]
  have h := affine_test w f r n hr hw hf (by simp [f]) hs
  have h1 : (fun i : ℕ => f (i+1)) =
      (fun i : ℕ => (i:ℝ)^2+(i:ℝ)) := by
    funext i
    dsimp [f]
    push_cast
    ring
  rw [h1,weighted_add] at h
  change weighted w (fun i => (i:ℝ)^2-(i:ℝ)) (n+1) ≤ _ at h
  rw [weighted_sub] at h
  nlinarith only [h]

/-- All root moment inequalities concern the actual normalized tilted
law, including its finite endpoint. -/
theorem tilted_root_moments (d m : ℕ) (z q : ℝ) (hz : 0 < z)
    (hq : 1 ≤ q) :
    let r := rho z*q
    (1-r)*tiltExpect d m z q (fun l => (l 0:ℝ)) ≤ r ∧
    (1-r)*tiltExpect d m z q (fun l => (l 0:ℝ)^2) ≤
      (1+r)*tiltExpect d m z q (fun l => (l 0:ℝ)) := by
  let w := tiltedWeight m z q
  let r := rho z*q
  let W := weighted w (fun _ => 1) (m+1)
  have hW : 0 < W := weighted_root_positive m z q hz.le hq
  have hq0 : 0 ≤ q := by linarith
  have hr : 0 ≤ r := mul_nonneg (rho_nonneg z) hq0
  have hw (i : ℕ) : 0 ≤ w i :=
    mul_nonneg (excessWeight_nonneg m m 0 z hz.le i) (pow_nonneg hq0 _)
  have hs (i : ℕ) : w (i+1) ≤ r*w i := tiltedWeight_step m z q hz hq0 i
  have h1 := first_moment_payment w r m hr hw hs
  have h2 := factorial_second_payment w r m hr hw hs
  dsimp only
  rw [tilted_root_marginal d m z q hz.le hq (fun i => (i:ℝ)),
    tilted_root_marginal d m z q hz.le hq (fun i => (i:ℝ)^2)]
  change (1-r)*(weighted w (fun i => (i:ℝ)) (m+1)/W) ≤ r ∧
    (1-r)*(weighted w (fun i => (i:ℝ)^2) (m+1)/W) ≤
      (1+r)*(weighted w (fun i => (i:ℝ)) (m+1)/W)
  constructor
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ hW).2 h1
  · rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 hW.le

/-- The fixed cutoff a=1/4 used by the continuous large-tilt replay.
The weight dominates both exp(2*v*(1-cos(theta))*L0) and
exp(v*theta^2*L0), throughout 0<=theta<=1/4. -/
def cutoffQ (z : ℝ) : ℝ := 1/(1-variance (probability z)/16)

lemma cutoffQ_ge_one (z : ℝ) (hz : 0 ≤ z) : 1 ≤ cutoffQ z := by
  have hp := probability_bounds z hz
  have hv := variance_nonneg' _ hp.1 hp.2
  have hv1 := variance_quarter' (probability z)
  unfold cutoffQ
  apply (le_div_iff₀ (by linarith : 0 < 1-variance (probability z)/16)).2
  linarith

theorem actual_tiltMass_bound (d m : ℕ) (z : ℝ) (hz : 0 < z) :
    tiltMass d m z (cutoffQ z) ≤ 32/31 := by
  let v := variance (probability z)
  let q := cutoffQ z
  let r := rho z
  have hv : 0 < v := by
    dsimp [v]
    rw [RetainedFourier.AllPathReserve.logistic_variance z hz.le]
    positivity
  have hv1 : v ≤ 1/4 := variance_quarter' _
  have hq : 1 ≤ q := cutoffQ_ge_one z hz.le
  have hden : 0 < 1-v/16 := by linarith
  have h16 : (0:ℝ)<16-v := by linarith only [hden]
  have hr : r = 1-2*v := by
    dsimp [r,v]
    rw [rho_prob z hz]
    change 1-2*probability z*(1-probability z) = 1-2*(probability z*(1-probability z))
    ring
  have he : (1-r*q)*(1-v/16) = (31/16)*v := by
    rw [hr]
    dsimp [q,cutoffQ]
    change (1-(1-2*v)*(1/(1-v/16)))*(1-v/16) = _
    calc
      (1-(1-2*v)*(1/(1-v/16)))*(1-v/16) = (1-v/16)-(1-2*v) := by
        field_simp [h16.ne']
      _ = (31/16)*v := by ring
  have hd : 0 < 1-r*q := by
    apply pos_of_mul_pos_left _ hden.le
    rw [he]
    positivity
  have hcoef : 1-r ≤ (32/31)*(1-r*q) := by
    have hfac1 : 1-v/16 ≤ 1 := by linarith only [hv]
    have hmul := mul_le_mul_of_nonneg_left hfac1 hd.le
    rw [he,mul_one] at hmul
    calc
      1-r = 2*v := by rw [hr]; ring
      _ = (32/31)*((31/16)*v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by norm_num : (0:ℝ)≤32/31)
  let W := weighted (excessWeight m m 0 z) (fun _ => 1) (m+1)
  have hW : 0 < W := by
    simpa [W] using normalizer_pos m m 0 le_rfl z hz.le
  have hm := actual_excess_mgf m m 0 le_rfl z q hz hq
  simp only [Nat.sub_zero] at hm
  have heq : weighted (tiltedWeight m z q) (fun _ => 1) (m+1) =
      weighted (excessWeight m m 0 z) (fun i => q^i) (m+1) := by
    simp [weighted,tiltedWeight]
  rw [← heq] at hm
  change (1-r*q)*weighted (tiltedWeight m z q) (fun _ => 1) (m+1) ≤ (1-r)*W at hm
  rw [tiltMass_eq d m z q hz.le]
  change weighted (tiltedWeight m z q) (fun _ => 1) (m+1)/W ≤ 32/31
  apply (div_le_iff₀ hW).2
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ (1-r)*W := hm
    _ ≤ ((32/31)*(1-r*q))*W := mul_le_mul_of_nonneg_right hcoef hW.le
    _ = _ := by ring

/-- A common positive weighted law pays the linear AND quadratic
phase errors. This is an exact Cauchy-Schwarz inequality, not a
new moment assumption on an independently sampled path. -/
theorem actual_weighted_cauchy (d m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q)
    (f g : (ℕ → ℕ) → ℝ) :
    (tiltExpect d m z q (fun l => f l*g l))^2 ≤
      tiltExpect d m z q (fun l => (f l)^2) *
        tiltExpect d m z q (fun l => (g l)^2) := by
  let J := jointExpect (d+1) m m 0 z
  let W := rootWeight q
  let S := tiltMass d m z q
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one (tiltMass_ge_one d m z q hz hq)
  have hq0 : 0 ≤ q := by linarith
  have hW (l : ℕ → ℕ) : 0 ≤ W l := pow_nonneg hq0 _
  have h := joint_cauchy_schwarz (d+1) m m 0 le_rfl z hz
    (fun l => Real.sqrt (W l)*f l) (fun l => Real.sqrt (W l)*g l)
  have e0 : (fun l => (Real.sqrt (W l)*f l)*(Real.sqrt (W l)*g l)) =
      (fun l => W l*(f l*g l)) := by
    funext l
    calc
      _ = (Real.sqrt (W l))^2*(f l*g l) := by ring
      _ = _ := by rw [Real.sq_sqrt (hW l)]
  have e1 (b : (ℕ → ℕ) → ℝ) : (fun l => (Real.sqrt (W l)*b l)^2) =
      (fun l => W l*(b l)^2) := by
    funext l
    rw [mul_pow,Real.sq_sqrt (hW l)]
  rw [e0,e1 f,e1 g] at h
  change (J (fun l => W l*(f l*g l)))^2 ≤
      J (fun l => W l*(f l)^2)*J (fun l => W l*(g l)^2) at h
  change (J (fun l => W l*(f l*g l))/S)^2 ≤
      (J (fun l => W l*(f l)^2)/S)*(J (fun l => W l*(g l)^2)/S)
  rw [div_pow,div_mul_div_comm,← pow_two]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

#print axioms root_disintegrate
#print axioms tilted_child_marginal
#print axioms tilted_root_moments
#print axioms actual_tiltMass_bound
#print axioms actual_weighted_cauchy

end
end Swarm.BBFM7.RootTiltedSigned
