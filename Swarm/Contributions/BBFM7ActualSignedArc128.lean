import Swarm.Contributions.BBFM7ActualGaussianIntegral
import Swarm.Contributions.BBFM7SignedBernoulliError
import Swarm.Contributions.BBFM7LogisticOneSidedSigns

/-! The signed low-arc bound for the actual q=0 source at the
shift-four saddle, on the entire #344 cutoff theta/lambda <= 9/32.
The adverse phase is the actual conditional mean deficit, rather
than an independently supplied phase variable. -/

open Finset Polynomial BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.ActualSignedArc128

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open RetainedFourier.SignedError RetainedFourier.OneSided
open RetainedFourier.LogisticSigns

noncomputable section

lemma prob_mono' (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    probability x ≤ probability y := by
  unfold probability
  apply (div_le_div_iff₀ (show 0 < 1+x by linarith)
    (show 0 < 1+y by linarith)).2
  nlinarith only [hxy]

theorem meanLoss_nonneg (d : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (l : ℕ → ℕ) : 0 ≤ meanLoss d z l := by
  unfold meanLoss
  apply sum_nonneg
  intro i _
  have h := levelTilt_range i z hz hz1
  have hsq : (levelTilt i z)^2 ≤ levelTilt i z := by
    nlinarith only [mul_nonneg h.1.le (sub_nonneg.mpr h.2)]
  exact mul_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr (prob_mono' _ _ (sq_nonneg _) hsq)))
    (Nat.cast_nonneg _)

lemma clipped_phase_pi (delta beta : ℝ) (hb : 0 ≤ beta)
    (hupper : delta*beta ≤ Real.pi) :
    max 0 (-Real.sin (delta*beta)) ≤ beta*max 0 (-delta) := by
  by_cases hd : 0 ≤ delta
  · have hs := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg hd hb) hupper
    rw [max_eq_left (neg_nonpos.mpr hs),max_eq_left (neg_nonpos.mpr hd),mul_zero]
  · have hd' : delta ≤ 0 := le_of_not_ge hd
    have hp : delta*beta ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd' hb
    have hs := Real.abs_sin_le_abs (x := delta*beta)
    rw [abs_of_nonpos hp] at hs
    rw [max_eq_right (neg_nonneg.mpr hd')]
    apply max_le (mul_nonneg hb (neg_nonneg.mpr hd'))
    have hn := neg_le_abs (Real.sin (delta*beta))
    linarith only [hs,hn]

def signedFactors (bs : List (ℝ × ℝ)) (theta : ℝ) : List Factor :=
  bs.map (fun a => signedBernoulli a.1 (a.2*theta))

lemma signed_prod_eq (bs : List (ℝ × ℝ)) (theta : ℝ) :
    product (signedFactors bs theta) = ((factors bs theta).map toComplex).prod := by
  unfold product signedFactors factors
  rw [List.map_map,List.map_map]
  rfl

lemma signed_gauss_eq (bs : List (ℝ × ℝ)) (theta : ℝ) :
    gaussProd (signedFactors bs theta) = Real.exp (-(bitsVariance bs*theta^2/2)) := by
  rw [← gaussian_product bs theta]
  unfold gaussProd signedFactors factors
  rw [List.map_map,List.map_map]
  rfl

/-- The two local signs hold even on wide strides, because the
logistic centered angle is controlled by p*x <= 1-2p. The cutoff
9/32, not the earlier 1/4, is the one required by #344. -/
lemma actual_valid_signed (d m : ℕ) (lam theta : ℝ)
    (l : ℕ → ℕ) (hl : 0 < lam) (ht : 0 ≤ theta) (ht1 : theta ≤ 9*lam/32) :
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

/-- The error term is completely specified by the actual signed
Bernoulli list, the true retained products, and the actual deficit. -/
def signedPathError (d m : ℕ) (lam theta : ℝ) (l : ℕ → ℕ) : ℝ :=
  let z := Real.exp (-lam)
  let fs := signedFactors (actualBits d m z l) theta
  retained 1 fs*sumE fs+retained 2 fs*pairI fs+
    (theta/lam)*max 0 (lam*meanLoss d z l-4)*(retained 1 fs*sumI fs)

theorem actual_path_signed_lower (d m : ℕ) (lam theta : ℝ) (k : ℕ)
    (l : ℕ → ℕ) (hlam : 0 < lam) (ht : 0 ≤ theta)
    (ht1 : theta ≤ 9*lam/32) (hcap : CapOK (d+1) m l)
    (hk : (k:ℝ) = refMean (d+1) m (Real.exp (-lam))-4/lam) :
    shiftedGaussian (actualBits (d+1) m (Real.exp (-lam)) l) theta (k:ℝ) -
      signedPathError (d+1) m lam theta l ≤
      (centerFactor k theta * charProduct (d+1) m (Real.exp (-lam))
        (centeredPoint (Real.exp (-lam)) theta) l).re := by
  let z := Real.exp (-lam)
  let bs := actualBits (d+1) m z l
  let fs := signedFactors bs theta
  let X := lam*meanLoss (d+1) z l
  let phase := (bitsMean bs-(k:ℝ))*theta
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := by dsimp [z]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hX : 0 ≤ X := mul_nonneg hlam.le (meanLoss_nonneg _ _ hz hz1 l)
  have hsign : ∀ a ∈ fs, Valid a ∧ 0 ≤ a.re ∧ a.im ≤ 0 :=
    actual_valid_signed d m lam theta l hlam ht ht1
  have hv : ∀ a ∈ fs, Valid a := fun a ha => (hsign a ha).1
  have hs : ∀ a ∈ fs, 0 ≤ a.re ∧ a.im ≤ 0 := fun a ha => (hsign a ha).2
  have hphase : phase = (4-X)*(theta/lam) := by
    dsimp [phase,X,bs]
    rw [actual_mean (d+1) m z l hcap]
    rw [hk]
    change (refMean (d+1) m z-meanLoss (d+1) z l-
        (refMean (d+1) m z-4/lam))*theta = _
    field_simp [hlam.ne']
    ring
  have hb : 0 ≤ theta/lam := div_nonneg ht hlam.le
  have hb1 : theta/lam ≤ 9/32 := (div_le_iff₀ hlam).2 (by linarith)
  have hupper : (4-X)*(theta/lam) ≤ Real.pi := by
    have hh := mul_le_mul_of_nonneg_right (show 4-X ≤ 4 by linarith) hb
    linarith only [hh,hb1,Real.two_le_pi]
  have hclip := clipped_phase_pi (4-X) (theta/lam) hb hupper
  rw [← hphase,show -(4-X) = X-4 by ring] at hclip
  have hm := mul_le_mul_of_nonneg_right hclip
    (mul_nonneg (retained_nonneg fs hv 1) (raw_nonneg fs hv).1)
  have h := rotated_lower fs hv hs phase
  rw [actual_rotated (d+1) m z theta k l hz.le hcap]
  change shiftedGaussian bs theta (k:ℝ) -
      (retained 1 fs*sumE fs+retained 2 fs*pairI fs+
        (theta/lam)*max 0 (X-4)*(retained 1 fs*sumI fs)) ≤
      rotated bs theta (k:ℝ)
  rw [signed_prod_eq bs theta,signed_gauss_eq bs theta] at h
  change Real.cos phase * Real.exp (-(bitsVariance bs*theta^2/2)) -
      (retained 1 fs*sumE fs+retained 2 fs*pairI fs+
        max 0 (-Real.sin phase)*(retained 1 fs*sumI fs)) ≤
      rotated bs theta (k:ℝ) at h
  unfold shiftedGaussian
  change Real.cos phase * Real.exp (-(bitsVariance bs*theta^2/2)) - _ ≤ _
  linarith only [h,hm]

/-- Literal numB Fourier phase, not a comparison on a free list or
under an assumed distribution identity. The same actual joint law
is used for the Gaussian mixture and the signed error. -/
theorem actual_source_signed_lower (d m : ℕ) (lam theta : ℝ) (k : ℕ)
    (hd : m < 2^(d+1)) (hlam : 0 < lam) (ht : 0 ≤ theta)
    (ht1 : theta ≤ 9*lam/32)
    (hk : (k:ℝ) = refMean (d+1) m (Real.exp (-lam))-4/lam) :
    mixGaussian (d+1) m (Real.exp (-lam)) theta k -
      jointExpect (d+1) m m 0 (Real.exp (-lam))
        (signedPathError (d+1) m lam theta) ≤
      ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k theta := by
  let z := Real.exp (-lam)
  have hz : 0 ≤ z := (Real.exp_pos _).le
  let G := fun l => shiftedGaussian (actualBits (d+1) m z l) theta (k:ℝ)
  let P := signedPathError (d+1) m lam theta
  let F := fun l => (centerFactor k theta *
    charProduct (d+1) m z (centeredPoint z theta) l).re
  have h := joint_mono_cap (d+1) m m 0 le_rfl z hz
    (fun l => G l-P l) F
    (fun l hl => actual_path_signed_lower d m lam theta k l hlam ht ht1 hl hk)
  have he : (fun l => G l-P l) = (fun l => 1*G l+(-1)*P l+0) := by
    funext l
    ring
  rw [he,joint_linear (d+1) m m 0 le_rfl z hz] at h
  have hF : jointExpect (d+1) m m 0 z F =
      ExactFourier.phase (numB (2*m)) z k theta := jointPhase_eq _ _ hd z hz k theta
  rw [hF] at h
  simpa only [one_mul,neg_one_mul,add_zero,sub_eq_add_neg,mixGaussian,G,P,z] using h

end
end Swarm.BBFM7.ActualSignedArc128
