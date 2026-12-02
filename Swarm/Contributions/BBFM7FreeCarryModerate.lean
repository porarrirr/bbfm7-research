import Swarm.Contributions.BBFM7OuterUnconditionalCurvature

/-! The logistic sign argument works up to theta=lambda, not just the
small-tilt cutoff 9 lambda/32. At the moderate shift S=4/(1-z),
S theta <= pi on the selected low arc. This removes the absolute
displacement from the cubic cross term on the literal source. -/

open Finset Polynomial BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.FreeCarryModerate
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open RetainedFourier.SignedError RetainedFourier.OneSided
open RetainedFourier.LogisticSigns ActualSignedArc128
open ActualGaussianIntegral

noncomputable section

lemma valid_signed_wide (d m : ℕ) (lam theta : ℝ)
    (l : ℕ → ℕ) (hl : 0 < lam) (ht : 0 ≤ theta) (ht1 : theta ≤ lam) :
    ∀ f ∈ signedFactors (actualBits (d+1) m (Real.exp (-lam)) l) theta,
      Valid f ∧ 0 ≤ f.re ∧ f.im ≤ 0 := by
  intro f hf
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  rw [actualBits_dyadic] at ha
  obtain ⟨hw,he⟩ := dyadic_logistic m d 0 lam l a ha
  obtain ⟨hp,hp1,hpx⟩ := logistic_bounds (lam*a.2) (mul_nonneg hl.le hw)
  have htheta : 0 ≤ a.2*theta := mul_nonneg hw ht
  have hsmall : logistic (lam*a.2)*(a.2*theta) ≤
      1-2*logistic (lam*a.2) := by
    have hh := mul_le_mul_of_nonneg_right ht1 hw
    have h' := mul_le_mul_of_nonneg_left hh hp
    nlinarith only [h',hpx]
  have hsign := bit_signs (logistic (lam*a.2)) (a.2*theta) hp hp1 htheta hsmall
  rw [he]
  exact ⟨valid_signedBernoulli _ _ hp (by linarith),hsign.1,hsign.2⟩

def moderateError (d m : ℕ) (lam S theta : ℝ) (l : ℕ → ℕ) : ℝ :=
  let z := Real.exp (-lam)
  let fs := signedFactors (actualBits d m z l) theta
  retained 1 fs*sumE fs + retained 2 fs*pairI fs +
    theta*max 0 (meanLoss d z l-S)*(retained 1 fs*sumI fs)

theorem actual_path_signed_wide (d m k : ℕ) (lam S theta : ℝ)
    (l : ℕ → ℕ) (hl : 0 < lam) (ht : 0 ≤ theta) (ht1 : theta ≤ lam)
    (hS : S*theta ≤ Real.pi) (hcap : CapOK (d+1) m l)
    (hk : (k:ℝ) = refMean (d+1) m (Real.exp (-lam))-S) :
    shiftedGaussian (actualBits (d+1) m (Real.exp (-lam)) l) theta (k:ℝ) -
      moderateError (d+1) m lam S theta l ≤
      (centerFactor k theta * charProduct (d+1) m (Real.exp (-lam))
        (centeredPoint (Real.exp (-lam)) theta) l).re := by
  let z := Real.exp (-lam)
  let bs := actualBits (d+1) m z l
  let fs := signedFactors bs theta
  let X := meanLoss (d+1) z l
  let phase := (bitsMean bs-(k:ℝ))*theta
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := by dsimp [z]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hX : 0 ≤ X := meanLoss_nonneg _ _ hz hz1 l
  have hs := valid_signed_wide d m lam theta l hl ht ht1
  have hv : ∀ a ∈ fs, Valid a := fun a ha => (hs a ha).1
  have hsign : ∀ a ∈ fs, 0 ≤ a.re ∧ a.im ≤ 0 := fun a ha => (hs a ha).2
  have hp : phase = (S-X)*theta := by
    dsimp [phase,X,bs]
    rw [actual_mean (d+1) m z l hcap, hk]
    ring
  have hu : (S-X)*theta ≤ Real.pi := by
    nlinarith only [hS,mul_nonneg hX ht]
  have hc := clipped_phase_pi (S-X) theta ht hu
  rw [← hp, show -(S-X) = X-S by ring] at hc
  have hm := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (retained_nonneg fs hv 1) (raw_nonneg fs hv).1)
  have h := rotated_lower fs hv hsign phase
  rw [actual_rotated (d+1) m z theta k l hz.le hcap]
  change shiftedGaussian bs theta (k:ℝ) -
    (retained 1 fs*sumE fs + retained 2 fs*pairI fs +
      theta*max 0 (X-S)*(retained 1 fs*sumI fs)) ≤ rotated bs theta (k:ℝ)
  rw [signed_prod_eq bs theta,signed_gauss_eq bs theta] at h
  change Real.cos phase * Real.exp (-(bitsVariance bs*theta^2/2)) -
    (retained 1 fs*sumE fs+retained 2 fs*pairI fs+
      max 0 (-Real.sin phase)*(retained 1 fs*sumI fs)) ≤ rotated bs theta (k:ℝ) at h
  unfold shiftedGaussian
  change Real.cos phase * Real.exp (-(bitsVariance bs*theta^2/2)) - _ ≤ _
  linarith only [h,hm]

/-- Actual polynomial phase; the adverse payoff is under precisely
the same finite joint law as the Gaussian mixture. -/
theorem actual_source_signed_wide (d m k : ℕ) (lam S theta : ℝ)
    (hd : m < 2^(d+1)) (hl : 0 < lam) (ht : 0 ≤ theta)
    (ht1 : theta ≤ lam) (hS : S*theta ≤ Real.pi)
    (hk : (k:ℝ) = refMean (d+1) m (Real.exp (-lam))-S) :
    mixGaussian (d+1) m (Real.exp (-lam)) theta k -
      jointExpect (d+1) m m 0 (Real.exp (-lam))
        (moderateError (d+1) m lam S theta) ≤
      ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k theta := by
  let z := Real.exp (-lam)
  have hz : 0 ≤ z := (Real.exp_pos _).le
  let G := fun l => shiftedGaussian (actualBits (d+1) m z l) theta (k:ℝ)
  let P := moderateError (d+1) m lam S theta
  let F := fun l => (centerFactor k theta *
    charProduct (d+1) m z (centeredPoint z theta) l).re
  have h := joint_mono_cap (d+1) m m 0 le_rfl z hz
    (fun l => G l-P l) F
    (fun l hc => actual_path_signed_wide d m k lam S theta l hl ht ht1 hS hc hk)
  have he : (fun l => G l-P l) = (fun l => 1*G l+(-1)*P l+0) := by
    funext l
    ring
  rw [he,joint_linear (d+1) m m 0 le_rfl z hz] at h
  have hF : jointExpect (d+1) m m 0 z F =
    ExactFourier.phase (numB (2*m)) z k theta := jointPhase_eq _ _ hd z hz k theta
  rw [hF] at h
  simpa only [one_mul,neg_one_mul,add_zero,sub_eq_add_neg,mixGaussian,G,P,z] using h

/-- A cell may use the rational cutoff a <= 1-z and 4a/(1-z)<=3.
Both sign requirements then hold throughout the cell. -/
theorem moderate_cutoff (lam theta : ℝ) (_hl : 0 < lam) (_ht : 0 ≤ theta)
    (ht1 : theta ≤ 1-Real.exp (-lam))
    (ht2 : 4*theta/(1-Real.exp (-lam)) ≤ 3) :
    theta ≤ lam ∧ (4/(1-Real.exp (-lam)))*theta ≤ Real.pi := by
  constructor
  · linarith only [Real.add_one_le_exp (-lam),ht1]
  · rw [show 4/(1-Real.exp (-lam))*theta =
      4*theta/(1-Real.exp (-lam)) by ring]
    exact ht2.trans Real.pi_gt_three.le

#print axioms actual_source_signed_wide
#print axioms moderate_cutoff

end
end Swarm.BBFM7.FreeCarryModerate
