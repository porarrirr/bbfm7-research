import Swarm.Contributions.BBFM7TruncatedModerateLaw
import Swarm.Contributions.BBFM7OuterUnconditionalCurvature

/-! Exact capped two-step moments and the source signed comparison on the
wider moderate-tilt arc. No bound on the scaled shift S <= 5 is needed. -/

open Finset Polynomial BinaryResearch
open scoped BigOperators
namespace Swarm.BBFM7.TruncatedModerate
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open RetainedFourier.SignedError RetainedFourier.OneSided RetainedFourier.SourceTaylor
open RetainedFourier.LogisticSigns ActualSignedArc128

noncomputable section

lemma capAvg_step (T : ℕ → ℝ) (K : ℕ) (f : ℕ → ℝ) :
    capAvg T (K+1) f = capAvg T K f + (f (K+1)-f K)*T (K+1) := by
  unfold capAvg
  rw [Finset.sum_range_succ]
  ring

lemma survival_even (r s : ℝ) (n : ℕ) :
    survival r s (2*n) = (r^2*s)^n := by
  unfold survival
  rw [show (2*n)/2 = n by omega, pow_mul, mul_pow]

lemma survival_odd (r s : ℝ) (n : ℕ) :
    survival r s (2*n+1) = r*(r^2*s)^n := by
  unfold survival
  rw [show (2*n+1)/2 = n by omega, pow_add, pow_one, pow_mul, mul_pow]
  ring

/-- Exact first moment, including the atom at the cap. -/
theorem cap_mean_even (r s : ℝ) (n : ℕ) :
    capAvg (survival r s) (2*n) (fun i => (i:ℝ)) =
      ∑ j ∈ range n, (r+r^2*s)*(r^2*s)^j := by
  induction n with
  | zero => simp [capAvg]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, capAvg_step, capAvg_step, ih,
      Finset.sum_range_succ, survival_odd,
      show 2*n+1+1=2*(n+1) by omega, survival_even, pow_succ]
    push_cast
    ring

theorem cap_mean_odd (r s : ℝ) (n : ℕ) :
    capAvg (survival r s) (2*n+1) (fun i => (i:ℝ)) =
      (∑ j ∈ range n, (r+r^2*s)*(r^2*s)^j) + r*(r^2*s)^n := by
  rw [capAvg_step, cap_mean_even, survival_odd]
  push_cast
  ring

/-- Exact second moment, not an uncapped mean subtracted from a capped
second moment. The two geometric sums can be evaluated by binary powers. -/
theorem cap_second_even (r s : ℝ) (n : ℕ) :
    capAvg (survival r s) (2*n) (fun i => (i:ℝ)^2) =
      ∑ j ∈ range n, (4*(r+r^2*s)*(j:ℝ)+r+3*r^2*s)*(r^2*s)^j := by
  induction n with
  | zero => simp [capAvg]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, capAvg_step, capAvg_step, ih,
      Finset.sum_range_succ, survival_odd,
      show 2*n+1+1=2*(n+1) by omega, survival_even, pow_succ]
    push_cast
    ring

theorem cap_second_odd (r s : ℝ) (n : ℕ) :
    capAvg (survival r s) (2*n+1) (fun i => (i:ℝ)^2) =
      (∑ j ∈ range n, (4*(r+r^2*s)*(j:ℝ)+r+3*r^2*s)*(r^2*s)^j) +
        (4*(n:ℝ)+1)*r*(r^2*s)^n := by
  rw [capAvg_step, cap_second_even, survival_odd]
  push_cast
  ring

lemma lagPay_eq_sum (d : ℕ) (C : ℕ → ℝ) (l : ℕ → ℕ) :
    lagPay d C l = ∑ i ∈ range d, C i*(l i:ℝ) := by
  induction d generalizing C l with
  | zero => simp [lagPay]
  | succ d ih =>
    rw [lagPay, ih, Finset.sum_range_succ']
    ring

/-- Direct monotone payoff bound for the literal source deficit. The only
envelope inputs are scalar ratio and coefficient bounds. -/
theorem literal_meanLoss_le_dom (d m U : ℕ) (z : ℝ) (r s C : ℕ → ℝ)
    (f : ℝ → ℝ) (hm : m ≤ U) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hratio : ∀ i, rho (levelTilt i z) ≤ r i)
    (hsratio : ∀ i, rho ((levelTilt i z)^2) ≤ s i)
    (hC : ∀ i, 0 ≤ C i)
    (hcoef : ∀ i < d, 2*(2:ℝ)^i*
      (probability (levelTilt i z)-probability ((levelTilt i z)^2)) ≤ C i)
    (hf : Monotone f) :
    jointExpect d m m 0 z (fun l => f (meanLoss d z l)) ≤
      dom d U (fun i => survival (r i) (s i)) C 0 0 f := by
  have h := actual_root_payoff_le_dom d m U z r s C f hm hz hr hs
    hratio hsratio hC hf
  apply le_trans _ h
  apply joint_mono d m m 0 le_rfl z hz.le
  intro l
  apply hf
  rw [meanLoss, lagPay_eq_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (hcoef i (Finset.mem_range.mp hi)) (Nat.cast_nonneg _)

/-- The Bernoulli signs actually hold up to theta <= lambda, rather
than only the 9 lambda/32 small-tilt cutoff. -/
theorem actual_valid_signed_wide (d m : ℕ) (lam theta : ℝ)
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

/-- S is an unscaled shift in coefficient units. -/
def moderateSignedError (d m : ℕ) (lam S theta : ℝ) (l : ℕ → ℕ) : ℝ :=
  let z := Real.exp (-lam)
  let fs := signedFactors (actualBits d m z l) theta
  retained 1 fs * sumE fs + retained 2 fs * pairI fs +
    theta * max 0 (meanLoss d z l-S) * (retained 1 fs * sumI fs)

theorem actual_path_signed_moderate (d m : ℕ) (lam S theta : ℝ) (k : ℕ)
    (l : ℕ → ℕ) (hlam : 0 < lam) (ht : 0 ≤ theta) (ht1 : theta ≤ lam)
    (hshift : S*theta ≤ Real.pi) (hcap : CapOK (d+1) m l)
    (hk : (k:ℝ) = refMean (d+1) m (Real.exp (-lam))-S) :
    shiftedGaussian (actualBits (d+1) m (Real.exp (-lam)) l) theta (k:ℝ) -
      moderateSignedError (d+1) m lam S theta l ≤
      (centerFactor k theta * charProduct (d+1) m (Real.exp (-lam))
        (centeredPoint (Real.exp (-lam)) theta) l).re := by
  let z := Real.exp (-lam)
  let bs := actualBits (d+1) m z l
  let fs := signedFactors bs theta
  let X := meanLoss (d+1) z l
  let phase := (bitsMean bs-(k:ℝ))*theta
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hX : 0 ≤ X := meanLoss_nonneg _ _ hz hz1 l
  have hsign : ∀ a ∈ fs, Valid a ∧ 0 ≤ a.re ∧ a.im ≤ 0 :=
    actual_valid_signed_wide d m lam theta l hlam ht ht1
  have hv : ∀ a ∈ fs, Valid a := fun a ha => (hsign a ha).1
  have hs : ∀ a ∈ fs, 0 ≤ a.re ∧ a.im ≤ 0 := fun a ha => (hsign a ha).2
  have hphase : phase = (S-X)*theta := by
    dsimp [phase, X, bs]
    rw [actual_mean (d+1) m z l hcap, hk]
    dsimp only [z]
    ring
  have hupper : (S-X)*theta ≤ Real.pi := by
    have hh := mul_nonneg hX ht
    nlinarith only [hh, hshift]
  have hclip := clipped_phase_pi (S-X) theta ht hupper
  rw [← hphase, show -(S-X) = X-S by ring] at hclip
  have hm := mul_le_mul_of_nonneg_right hclip
    (mul_nonneg (retained_nonneg fs hv 1) (raw_nonneg fs hv).1)
  have h := rotated_lower fs hv hs phase
  rw [actual_rotated (d+1) m z theta k l hz.le hcap]
  change shiftedGaussian bs theta (k:ℝ) -
      (retained 1 fs*sumE fs+retained 2 fs*pairI fs+
        theta*max 0 (X-S)*(retained 1 fs*sumI fs)) ≤ rotated bs theta (k:ℝ)
  rw [signed_prod_eq bs theta, signed_gauss_eq bs theta] at h
  change Real.cos phase * Real.exp (-(bitsVariance bs*theta^2/2)) -
      (retained 1 fs*sumE fs+retained 2 fs*pairI fs+
        max 0 (-Real.sin phase)*(retained 1 fs*sumI fs)) ≤ rotated bs theta (k:ℝ) at h
  unfold shiftedGaussian
  change Real.cos phase * Real.exp (-(bitsVariance bs*theta^2/2)) - _ ≤ _
  linarith only [h, hm]

/-- The wide-arc signed lower comparison on the literal polynomial. -/
theorem actual_source_signed_moderate (d m : ℕ) (lam S theta : ℝ) (k : ℕ)
    (hd : m < 2^(d+1)) (hlam : 0 < lam) (ht : 0 ≤ theta) (ht1 : theta ≤ lam)
    (hshift : S*theta ≤ Real.pi)
    (hk : (k:ℝ) = refMean (d+1) m (Real.exp (-lam))-S) :
    mixGaussian (d+1) m (Real.exp (-lam)) theta k -
      jointExpect (d+1) m m 0 (Real.exp (-lam))
        (moderateSignedError (d+1) m lam S theta) ≤
      ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k theta := by
  let z := Real.exp (-lam)
  have hz : 0 ≤ z := (Real.exp_pos _).le
  let G := fun l => shiftedGaussian (actualBits (d+1) m z l) theta (k:ℝ)
  let P := moderateSignedError (d+1) m lam S theta
  let F := fun l => (centerFactor k theta *
    charProduct (d+1) m z (centeredPoint z theta) l).re
  have h := joint_mono_cap (d+1) m m 0 le_rfl z hz
    (fun l => G l-P l) F
    (fun l hl => actual_path_signed_moderate d m lam S theta k l hlam ht ht1 hshift hl hk)
  have he : (fun l => G l-P l) = (fun l => 1*G l+(-1)*P l+0) := by
    funext l
    ring
  rw [he, joint_linear (d+1) m m 0 le_rfl z hz] at h
  have hF : jointExpect (d+1) m m 0 z F =
      ExactFourier.phase (numB (2*m)) z k theta := jointPhase_eq _ _ hd z hz k theta
  rw [hF] at h
  simpa only [one_mul, neg_one_mul, add_zero, sub_eq_add_neg, mixGaussian, G, P, z] using h

#print axioms literal_meanLoss_le_dom
#print axioms actual_source_signed_moderate

end
end Swarm.BBFM7.TruncatedModerate
