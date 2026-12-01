import Swarm.Contributions.BBFM7OuterUnconditionalCurvature

/-! The signed imaginary cancellation holds on the wider arc theta <= lambda.
The only shift restriction is its actual angular phase, not a small-tilt
constant. This is the literal joint law, not an independent-lag surrogate. -/

open Finset Polynomial BinaryResearch MeasureTheory Set
open scoped BigOperators Interval

namespace Swarm.BBFM7.ModerateSignedWide

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open RetainedFourier.SignedError RetainedFourier.OneSided RetainedFourier.SourceTaylor
open RetainedFourier.LogisticSigns
open ActualSignedArc128
open ReferenceVariance ExactShiftedGaussian ActualGaussianIntegral
open OuterReferenceMoments OuterDependentMoments OuterFourierDamping
open OuterUnconditionalCurvature

noncomputable section

lemma actual_valid_signed_wide (d m : ℕ) (lam theta : ℝ)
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
    have hh := mul_le_mul_of_nonneg_right
      (show theta ≤ lam by linarith) hw
    have h' := mul_le_mul_of_nonneg_left hh hp
    nlinarith only [h',hpx]
  have hsign := bit_signs (logistic (lam*a.2)) (a.2*theta) hp hp1 htheta hsmall
  rw [he]
  exact ⟨valid_signedBernoulli _ _ hp (by linarith),hsign.1,hsign.2⟩

theorem actual_path_signed_lower_wide (d m : ℕ) (lam S theta : ℝ) (k : ℕ)
    (l : ℕ → ℕ) (hlam : 0 < lam) (hS : S * (theta / lam) ≤ Real.pi) (ht : 0 ≤ theta)
    (ht1 : theta ≤ lam) (hcap : CapOK (d + 1) m l)
    (hk : (k : ℝ) = refMean (d + 1) m (Real.exp (-lam)) - S / lam) :
    shiftedGaussian (actualBits (d + 1) m (Real.exp (-lam)) l) theta (k : ℝ) -
      signedPathErrorS (d + 1) m lam S theta l ≤
      (centerFactor k theta * charProduct (d + 1) m (Real.exp (-lam))
        (centeredPoint (Real.exp (-lam)) theta) l).re := by
  let z := Real.exp (-lam)
  let bs := actualBits (d + 1) m z l
  let fs := signedFactors bs theta
  let X := lam * meanLoss (d + 1) z l
  let phase := (bitsMean bs - (k : ℝ)) * theta
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hX : 0 ≤ X := mul_nonneg hlam.le (meanLoss_nonneg _ _ hz hz1 l)
  have hsign : ∀ a ∈ fs, Valid a ∧ 0 ≤ a.re ∧ a.im ≤ 0 :=
    actual_valid_signed_wide d m lam theta l hlam ht ht1
  have hv : ∀ a ∈ fs, Valid a := fun a ha => (hsign a ha).1
  have hs : ∀ a ∈ fs, 0 ≤ a.re ∧ a.im ≤ 0 := fun a ha => (hsign a ha).2
  have hphase : phase = (S - X) * (theta / lam) := by
    dsimp [phase, X, bs]
    rw [actual_mean (d + 1) m z l hcap, hk]
    dsimp only [z]
    field_simp [hlam.ne']
    ring
  have hb : 0 ≤ theta / lam := div_nonneg ht hlam.le
  have hupper : (S - X) * (theta / lam) ≤ Real.pi := by
    have hh := mul_le_mul_of_nonneg_right (show S - X ≤ S by linarith only [hX]) hb
    exact hh.trans hS
  have hclip := clipped_phase_pi (S - X) (theta / lam) hb hupper
  rw [← hphase, show -(S - X) = X - S by ring] at hclip
  have hm := mul_le_mul_of_nonneg_right hclip
    (mul_nonneg (retained_nonneg fs hv 1) (raw_nonneg fs hv).1)
  have h := rotated_lower fs hv hs phase
  rw [actual_rotated (d + 1) m z theta k l hz.le hcap]
  change shiftedGaussian bs theta (k : ℝ) -
      (retained 1 fs * sumE fs + retained 2 fs * pairI fs +
        (theta / lam) * max 0 (X - S) * (retained 1 fs * sumI fs)) ≤
      rotated bs theta (k : ℝ)
  rw [signed_prod_eq bs theta, signed_gauss_eq bs theta] at h
  change Real.cos phase * Real.exp (-(bitsVariance bs * theta ^ 2 / 2)) -
      (retained 1 fs * sumE fs + retained 2 fs * pairI fs +
        max 0 (-Real.sin phase) * (retained 1 fs * sumI fs)) ≤
      rotated bs theta (k : ℝ) at h
  unfold shiftedGaussian
  change Real.cos phase * Real.exp (-(bitsVariance bs * theta ^ 2 / 2)) - _ ≤ _
  linarith only [h, hm]

/-- Signed lower bound on the literal source; no small-tilt cutoff or fixed shift is assumed. -/
theorem actual_source_signed_lower_wide (d m : ℕ) (lam S theta : ℝ) (k : ℕ)
    (hd : m < 2 ^ (d + 1)) (hlam : 0 < lam) (hS : S * (theta / lam) ≤ Real.pi) (ht : 0 ≤ theta)
    (ht1 : theta ≤ lam)
    (hk : (k : ℝ) = refMean (d + 1) m (Real.exp (-lam)) - S / lam) :
    mixGaussian (d + 1) m (Real.exp (-lam)) theta k -
      jointExpect (d + 1) m m 0 (Real.exp (-lam))
        (signedPathErrorS (d + 1) m lam S theta) ≤
      ExactFourier.phase (numB (2 * m)) (Real.exp (-lam)) k theta := by
  let z := Real.exp (-lam)
  have hz : 0 ≤ z := (Real.exp_pos _).le
  let G := fun l => shiftedGaussian (actualBits (d + 1) m z l) theta (k : ℝ)
  let P := signedPathErrorS (d + 1) m lam S theta
  let F := fun l => (centerFactor k theta *
    charProduct (d + 1) m z (centeredPoint z theta) l).re
  have h := joint_mono_cap (d + 1) m m 0 le_rfl z hz
    (fun l => G l - P l) F
    (fun l hl => actual_path_signed_lower_wide d m lam S theta k l hlam hS ht ht1 hl hk)
  have he : (fun l => G l - P l) = (fun l => 1 * G l + (-1) * P l + 0) := by
    funext l; ring
  rw [he, joint_linear (d + 1) m m 0 le_rfl z hz] at h
  have hF : jointExpect (d + 1) m m 0 z F =
      ExactFourier.phase (numB (2 * m)) z k theta := jointPhase_eq _ _ hd z hz k theta
  rw [hF] at h
  simpa only [one_mul, neg_one_mul, add_zero, sub_eq_add_neg, mixGaussian, G, P, z] using h


/-- The moderate saddle has shift 4/(1-z). Its whole selected low arc
a <= (1-z)/2 lies inside the wide one-sided sign domain. -/
theorem moderate_source_signed_lower (d m k : ℕ) (lam theta : ℝ)
    (hd : m < 2 ^ (d+1)) (hl : 0 < lam)
    (ht : 0 ≤ theta) (ht1 : theta ≤ (1-Real.exp (-lam))/2)
    (hk : (k:ℝ) = refMean (d+1) m (Real.exp (-lam)) -
      4/(1-Real.exp (-lam))) :
    mixGaussian (d+1) m (Real.exp (-lam)) theta k -
      jointExpect (d+1) m m 0 (Real.exp (-lam))
        (signedPathErrorS (d+1) m lam (4*lam/(1-Real.exp (-lam))) theta) ≤
      ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k theta := by
  have hz : Real.exp (-lam) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hden : 0 < 1-Real.exp (-lam) := by linarith
  have hlam : theta ≤ lam := by
    have h := Real.add_one_le_exp (-lam)
    linarith only [h,ht1,hl]
  have hshift : 4*lam/(1-Real.exp (-lam))*(theta/lam) ≤ Real.pi := by
    have h : 4*theta/(1-Real.exp (-lam)) ≤ 2 := by
      apply (div_le_iff₀ hden).2
      linarith only [ht1]
    have he : 4*lam/(1-Real.exp (-lam))*(theta/lam) =
        4*theta/(1-Real.exp (-lam)) := by
      field_simp [hl.ne',hden.ne']
    rw [he]
    exact h.trans Real.two_le_pi
  apply actual_source_signed_lower_wide d m lam
    (4*lam/(1-Real.exp (-lam))) theta k hd hl hshift ht hlam
  convert hk using 1
  field_simp [hl.ne',hden.ne']

#print axioms moderate_source_signed_lower
end
end Swarm.BBFM7.ModerateSignedWide
