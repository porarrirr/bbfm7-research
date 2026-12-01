import Swarm.Contributions.BBFM7RootTiltedLoss
import Swarm.Contributions.BBFM7LargeTiltVarianceSign

/-! Signed low-arc comparison with the reference Gaussian, using the
actual root-weighted quadratic deficit, without an adverse variance
term in the large-tilt regime. -/

open Polynomial Finset
open scoped BigOperators

namespace Swarm.BBFM7.RootTiltedQuadratic
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.AllPathReserve
open RetainedFourier.SourceTaylor
open OuterDependentMoments (joint_cauchy_schwarz joint_nonneg_all joint_add)
open RootWeightedTaylor
noncomputable section
set_option maxHeartbeats 2000000

def angularQ (z theta : ℝ) : ℝ := Real.exp (2*rootCost z theta)

def angularMass (z theta : ℝ) : ℝ := massCap z (angularQ z theta)

def angularNorm (d m : ℕ) (z theta : ℝ) : ℝ :=
  phaseNormCap d m z (angularQ z theta)

lemma angular_parameters (z theta : ℝ) (hz : 0 < z)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1/2) :
    1 ≤ angularQ z theta ∧ tiltedRatio z (angularQ z theta) < 1 := by
  have h := angular_ratio z theta hz ht0 ht1
  have hv : 0 < variance (probability z) := by
    rw [logistic_variance z hz.le]
    positivity
  exact ⟨h.1,by unfold angularQ; linarith only [h.2,hv]⟩

lemma angular_weight_mass (d m : ℕ) (z theta : ℝ)
    (hz : 0 < z) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1/2) :
    jointExpect (d+1) m m 0 z (rootWeight z theta) ≤ angularMass z theta := by
  obtain ⟨hq,hr⟩ := angular_parameters z theta hz ht0 ht1
  have he : rootWeight z theta = fun l => (angularQ z theta)^(l 0) := by
    funext l
    simp only [rootWeight, angularQ, AggregateLoss.exp_nat_mul]
  rw [he, actual_root_mass d m z _ hz.le hq]
  exact rootMass_le m z _ hz hq hr

/-- Weighted quadratic Taylor payment; both the mass and phase norm
are explicit functions of parameters, not hypotheses on the source. -/
theorem actual_quadratic_payment (d m : ℕ) (z theta U T : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1/2)
    (hU : 0 ≤ U) (hT : 0 ≤ T) :
    jointExpect (d+1) m m 0 z (fun l => rootWeight z theta l *
      (U+(theta*|meanLoss (d+1) z l-1|+T)^2/2)) ≤
      angularMass z theta*U+
        (theta*angularNorm d m z theta+Real.sqrt (angularMass z theta)*T)^2/2 := by
  let E := jointExpect (d+1) m m 0 z
  let W := rootWeight z theta
  let f := fun l => meanLoss (d+1) z l-1
  let M := angularMass z theta
  let H := angularNorm d m z theta
  have hW : ∀ l, 0 ≤ W l := fun l => Real.exp_nonneg _
  have hEw : E W ≤ M := angular_weight_mass d m z theta hz ht0 ht1
  have hM : 0 ≤ M := (joint_nonneg_all (d+1) m m 0 le_rfl z hz.le W hW).trans hEw
  have hH : 0 ≤ H := by
    unfold H angularNorm phaseNormCap
    exact Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hX0 : 0 ≤ E (fun l => W l*(f l)^2) :=
    joint_nonneg_all (d+1) m m 0 le_rfl z hz.le _ (fun l => mul_nonneg (hW l) (sq_nonneg _))
  have hX : E (fun l => W l*(f l)^2) ≤ H^2 := by
    have hh := actual_angular_shift_one d m z theta hz hz1 ht0 ht1
    change Real.sqrt (E (fun l => W l*(f l)^2)) ≤ H at hh
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
    rwa [Real.sq_sqrt hX0] at h
  have hcs := joint_cauchy_schwarz (d+1) m m 0 le_rfl z hz.le
    (fun l => Real.sqrt (W l)) (fun l => Real.sqrt (W l)*|f l|)
  have e1 : (fun l => Real.sqrt (W l)*(Real.sqrt (W l)*|f l|)) =
      (fun l => W l*|f l|) := by
    funext l
    rw [← mul_assoc, Real.mul_self_sqrt (hW l)]
  have e2 : (fun l => (Real.sqrt (W l))^2) = W := by
    funext l
    exact Real.sq_sqrt (hW l)
  have e3 : (fun l => (Real.sqrt (W l)*|f l|)^2) =
      (fun l => W l*(f l)^2) := by
    funext l
    rw [mul_pow, Real.sq_sqrt (hW l), sq_abs]
  rw [e1,e2,e3] at hcs
  change (E (fun l => W l*|f l|))^2 ≤ E W*E (fun l => W l*(f l)^2) at hcs
  have hA : E (fun l => W l*|f l|) ≤ Real.sqrt M*H := by
    have hsq : (E (fun l => W l*|f l|))^2 ≤ (Real.sqrt M*H)^2 := by
      calc
        _ ≤ E W*E (fun l => W l*(f l)^2) := hcs
        _ ≤ M*H^2 := mul_le_mul hEw hX hX0 hM
        _ = _ := by rw [mul_pow,Real.sq_sqrt hM]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq
      (mul_nonneg (Real.sqrt_nonneg _) hH))
  have he : (fun l => W l*(U+(theta*|f l|+T)^2/2)) =
      (fun l => (U+T^2/2)*W l+(theta*T)*(W l*|f l|)+(theta^2/2)*(W l*(f l)^2)) := by
    funext l
    rw [show (theta*|f l|+T)^2 = theta^2*|f l|^2+2*theta*T*|f l|+T^2 by ring, sq_abs]
    ring
  change E (fun l => W l*(U+(theta*|f l|+T)^2/2)) ≤ M*U+(theta*H+Real.sqrt M*T)^2/2
  unfold E
  rw [he, OuterDependentMoments.joint_add (d+1) m m 0 le_rfl z hz.le,
    OuterDependentMoments.joint_add (d+1) m m 0 le_rfl z hz.le]
  simp only [joint_scale (d+1) m m 0 le_rfl z hz.le]
  change (U+T^2/2)*E W+(theta*T)*E (fun l => W l*|f l|)+
    (theta^2/2)*E (fun l => W l*(f l)^2) ≤ _
  calc
    _ ≤ (U+T^2/2)*M+(theta*T)*(Real.sqrt M*H)+(theta^2/2)*H^2 := by
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hEw (by positivity))
        (mul_le_mul_of_nonneg_left hA (mul_nonneg ht0 hT)))
        (mul_le_mul_of_nonneg_left hX (by positivity))
    _ = _ := by
      rw [show (theta*H+Real.sqrt M*T)^2 =
        theta^2*H^2+2*theta*H*(Real.sqrt M*T)+(Real.sqrt M)^2*T^2 by ring,
        Real.sq_sqrt hM]
      ring

private theorem path_costs (d m : ℕ) (z theta : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (l : ℕ → ℕ) (hl : CapOK (d+1) m l) :
    let bs := actualBits (d+1) m z l
    sumI (factors bs theta) ≤ cubicBudget m d z theta ∧
      sumE (factors bs theta) ≤ fourthBudget m d z theta ∧
      (∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1) := by
  let bs := actualBits (d+1) m z l
  have hlag : ∀ i ≤ d, l i ≤ m/2^i := fun i hi => hl i (by omega)
  have hcost := literal_costs m d 0 z theta l hz hz1 hlag (Nat.zero_le _)
  have hp : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
    dsimp only [bs]
    rw [actualBits_dyadic]
    exact path_probs _ (dyadic_layers_ok m d 0 z l hz hz1 hlag (Nat.zero_le _))
  exact ⟨by simpa only [bs,factors,actualBits_dyadic] using hcost.1,
    by simpa only [bs,factors,actualBits_dyadic] using hcost.2,hp⟩

/-- Literal signed comparison with the reference Gaussian. Unlike the
absolute comparison with the shifted Gaussian mixture, the phase-square
error is controlled explicitly and there is no variance-displacement error.
The saddle equation and root-cost cutoff are parameter conditions. -/
theorem actual_reference_lower (d m k : ℕ) (z theta B : ℝ)
    (hz : 0 < z) (hz3 : z ≤ 1/3) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1/2)
    (hB : rootCost z theta ≤ B)
    (hk : (k:ℝ) = refMean (d+1) m z-1) :
    Real.exp (-(refVariance (d+1) m z*theta^2/2)) -
      Real.exp (-recoveredReserve d m z theta B+2*B) *
        (angularMass z theta*fourthBudget m d z theta+
          (theta*angularNorm d m z theta+
            Real.sqrt (angularMass z theta)*cubicBudget m d z theta)^2/2) ≤
      jointPhase (d+1) m z k theta := by
  have hz1 : z ≤ 1 := by linarith
  let D := Real.exp (-recoveredReserve d m z theta B+2*B)
  let W := rootWeight z theta
  let U := fourthBudget m d z theta
  let T := cubicBudget m d z theta
  let G := Real.exp (-(refVariance (d+1) m z*theta^2/2))
  let P := fun l => (centerFactor k theta * charProduct (d+1) m z (centeredPoint z theta) l).re
  let f := fun l => meanLoss (d+1) z l-1
  let E := jointExpect (d+1) m m 0 z
  have hD : 0 ≤ D := Real.exp_nonneg _
  have hc0 : CapOK (d+1) m (fun _ => 0) := fun _ _ => Nat.zero_le _
  obtain ⟨hi0,he0,hp0⟩ := path_costs d m z theta hz.le hz1 _ hc0
  have hv0 : ∀ a ∈ factors (actualBits (d+1) m z (fun _ => 0)) theta, Valid a := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact valid_bernoulli b.1 (b.2*theta) (hp0 b hb).1 (hp0 b hb).2
  obtain ⟨hnI,hnE,_⟩ := raw_nonneg _ hv0
  have hU : 0 ≤ U := hnE.trans he0
  have hT : 0 ≤ T := hnI.trans hi0
  have hpt : ∀ l, CapOK (d+1) m l →
      G-D*(W l*(U+(theta*|f l|+T)^2/2)) ≤ P l := by
    intro l hl
    let bs := actualBits (d+1) m z l
    let fs := factors bs theta
    let phase := (bitsMean bs-(k:ℝ))*theta
    obtain ⟨hi,he,hp⟩ := path_costs d m z theta hz.le hz1 l hl
    have hd := actual_retained_recovered d m 2 z theta B hz.le hz1 hB l hl
    have hd' : retained 2 fs ≤ D*W l := by simpa only [D,W,fs,bs,Nat.cast_ofNat] using hd
    have herr := bernoulli_centered_error bs theta phase (D*W l) hp hd'
    change |rotated bs theta (k:ℝ)-(fs.map Factor.gauss).prod| ≤
      D*W l*(sumE fs+(|phase|+sumI fs)^2/2) at herr
    rw [gaussian_product bs theta] at herr
    have hphase : |phase| = theta*|f l| := by
      dsimp only [phase,bs,f]
      rw [actual_mean (d+1) m z l hl,hk]
      rw [show (refMean (d+1) m z-meanLoss (d+1) z l-(refMean (d+1) m z-1))*theta =
        -((meanLoss (d+1) z l-1)*theta) by ring,abs_neg,abs_mul,abs_of_nonneg ht0,mul_comm]
    have hv : ∀ a ∈ fs, Valid a := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact valid_bernoulli b.1 (b.2*theta) (hp b hb).1 (hp b hb).2
    have hsq : (|phase|+sumI fs)^2 ≤ (theta*|f l|+T)^2 := by
      rw [hphase]
      exact pow_le_pow_left₀ (add_nonneg (mul_nonneg ht0 (abs_nonneg _)) (raw_nonneg _ hv).1)
        (add_le_add_right hi _) 2
    have herror : |rotated bs theta (k:ℝ)-Real.exp (-(bitsVariance bs*theta^2/2))| ≤
        D*(W l*(U+(theta*|f l|+T)^2/2)) := by
      calc
        _ ≤ D*W l*(sumE fs+(|phase|+sumI fs)^2/2) := herr
        _ ≤ D*W l*(U+(theta*|f l|+T)^2/2) :=
          mul_le_mul_of_nonneg_left (by linarith only [he,hsq])
            (mul_nonneg hD (Real.exp_nonneg _))
        _ = _ := by ring
    have hvar := LargeTiltVarianceSign.actual_variance_le_reference
      (d+1) m z l hz.le hz3 hl
    have hG : G ≤ Real.exp (-(bitsVariance bs*theta^2/2)) := by
      apply Real.exp_le_exp.mpr
      dsimp only [G,bs]
      nlinarith only [mul_le_mul_of_nonneg_right hvar (sq_nonneg theta)]
    change _ ≤ (centerFactor k theta * charProduct (d+1) m z (centeredPoint z theta) l).re
    rw [actual_rotated (d+1) m z theta k l hz.le hl]
    change _ ≤ rotated bs theta (k:ℝ)
    linarith only [hG,(abs_le.mp herror).1]
  have h := joint_mono_cap (d+1) m m 0 le_rfl z hz.le _ P hpt
  have heq : (fun l => G-D*(W l*(U+(theta*|f l|+T)^2/2))) =
      (fun l => (-D)*(W l*(U+(theta*|f l|+T)^2/2))+0*P l+G) := by
    funext l
    ring
  rw [heq,joint_linear (d+1) m m 0 le_rfl z hz.le] at h
  change (-D)*E (fun l => W l*(U+(theta*|f l|+T)^2/2))+0*E P+G ≤ E P at h
  have hpay := actual_quadratic_payment d m z theta U T hz hz1 ht0 ht1 hU hT
  change E (fun l => W l*(U+(theta*|f l|+T)^2/2)) ≤
    angularMass z theta*U+(theta*angularNorm d m z theta+Real.sqrt (angularMass z theta)*T)^2/2 at hpay
  have hmul := mul_le_mul_of_nonneg_left hpay hD
  change G-D*(angularMass z theta*U+
    (theta*angularNorm d m z theta+Real.sqrt (angularMass z theta)*T)^2/2) ≤ E P
  linarith only [h,hmul]

theorem actual_source_reference_lower (d m k : ℕ) (z theta B : ℝ)
    (hd : m < 2^(d+1)) (hz : 0 < z) (hz3 : z ≤ 1/3)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1/2) (hB : rootCost z theta ≤ B)
    (hk : (k:ℝ) = refMean (d+1) m z-1) :
    Real.exp (-(refVariance (d+1) m z*theta^2/2)) -
      Real.exp (-recoveredReserve d m z theta B+2*B) *
        (angularMass z theta*fourthBudget m d z theta+
          (theta*angularNorm d m z theta+
            Real.sqrt (angularMass z theta)*cubicBudget m d z theta)^2/2) ≤
      ExactFourier.phase (numB (2*m)) z k theta := by
  rw [← jointPhase_eq (d+1) m hd z hz.le k theta]
  exact actual_reference_lower d m k z theta B hz hz3 ht0 ht1 hB hk

#print axioms actual_quadratic_payment
#print axioms actual_source_reference_lower

end
end Swarm.BBFM7.RootTiltedQuadratic
