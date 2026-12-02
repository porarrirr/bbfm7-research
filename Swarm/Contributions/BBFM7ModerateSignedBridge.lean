import Swarm.Contributions.BBFM7DenominatorPolar
import Swarm.Contributions.BBFM7ModeratePolarSource
import Swarm.Contributions.BBFM7DeterministicModerateSource

/-! Deterministic amplitude and damping applied to the same literal
signed polar loss. No stochastic merge or angular recovery payment. -/
open Polynomial Finset BinaryResearch
open scoped BigOperators
namespace Swarm.BBFM7.ModerateSignedBridge
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open ModeratePolar
noncomputable section
set_option maxHeartbeats 2000000

lemma char_norm_eq_pathAmp (d m : ℕ) (z theta : ℝ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 8/9) (hl : CapOK d m l) :
    ‖charProduct d m z (centeredPoint z theta) l‖ =
      pathAmp d m z 1 theta l := by
  have h := rawProd_path d m z 1 theta l hz hl
  simp only [one_mul] at h
  change rawProd (actualBits d m z l) theta = _ at h
  rw [← h, rawProd_polar_list _ _ (small_actual d m z l hz hz1), norm_mul]
  have hc : ‖cis (argList (actualBits d m z l) theta)‖ = 1 := by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hc, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ampList_nonneg _ _)]
  rfl

/-- Apply the signed shifted-reference majorant to the exact adverse
loss used by the deterministic denominator amplitude theorem. -/
theorem actual_phaseLoss_le_clipped (d m k : ℕ) (z S theta : ℝ)
    (l : ℕ → ℕ) (hz : 0 < z) (hz1 : z ≤ 8/9)
    (hS : 0 ≤ S) (ht : 0 ≤ theta) (hcut : S*theta ≤ Real.pi/2)
    (hk : (k:ℝ)=refMean d m z-S) (hl : CapOK d m l) :
    DenominatorDeletion.phaseLoss d m k z S theta l ≤
      ‖charProduct d m z (centeredPoint z theta) l‖ *
        min 2 (pathPayment d m z S theta l) := by
  let D := meanLoss d z l
  let T := costList (actualBits d m z l) theta
  let e := errorList (actualBits d m z l) theta
  let A := pathAmp d m z 1 theta l
  have he := errorList_bounds (actualBits d m z l) theta ht
    (small_actual d m z l hz.le hz1)
  have hπ : S*theta ≤ Real.pi := hcut.trans (by linarith [Real.pi_pos])
  have hcos := signed_reference_cosine S D theta T e hS
    (meanLoss_nonneg d z l hz hz1) ht hπ he.1 he.2
  have hpay : Real.cos (S*theta)-Real.cos ((S-D)*theta+e) ≤
      pathPayment d m z S theta l := by
    change _ ≤ signedPayment S D theta T
    linarith only [hcos]
  have htwo : Real.cos (S*theta)-Real.cos ((S-D)*theta+e) ≤ 2 := by
    linarith only [Real.cos_le_one (S*theta), Real.neg_one_le_cos ((S-D)*theta+e)]
  have hA : 0 ≤ A := ampList_nonneg _ _
  have hP := pathPayment_nonneg d m z S theta l hz.le hz1 ht
  have hnorm := char_norm_eq_pathAmp d m z theta l hz.le hz1 hl
  have hre := actual_polar_real d m z theta k l hz.le hz1 hl
  rw [hk] at hre
  unfold DenominatorDeletion.phaseLoss
  rw [hnorm, hre]
  change max 0 (A*Real.cos (S*theta) -
      A*Real.cos ((refMean d m z-D-(refMean d m z-S))*theta+e)) ≤
    A*min 2 (pathPayment d m z S theta l)
  rw [show refMean d m z-D-(refMean d m z-S)=S-D by ring]
  apply max_le
  · exact mul_nonneg hA (le_min (by norm_num) hP)
  · have hh := mul_le_mul_of_nonneg_left (le_min htwo hpay) hA
    nlinarith only [hh]

/-- Signed literal source bound combining #498 and #500 with the actual
#478 phase payment. The only expected cost left is pathPayment, the
quantity targeted by the #510 single-geometric moment budget. -/
theorem actual_source_signed_deterministic (m M d k : ℕ)
    (lo z S theta a : ℝ)
    (hM : 2048 ≤ M) (hm : M ≤ m) (hd : 9 ≤ d+1)
    (hexhaust : m < 2^(d+1)) (hlo : 0 ≤ lo) (hlz : lo ≤ z)
    (hz : 0 < z) (hz1 : z ≤ 8/9) (hS : 0 ≤ S)
    (ht : 0 ≤ theta) (hta : theta ≤ a)
    (hcut : S*theta ≤ Real.pi/2) (hk : (k:ℝ)=refMean (d+1) m z-S) :
    DenominatorDeletion.refNorm (d+1) m z (centeredPoint z theta) *
      (1-DenominatorDeletion.poleCost z*theta^2)*Real.cos (S*theta) -
      Real.exp (-(m:ℝ)*DeterministicModerateSource.reserve M lo a*theta^2) *
        jointExpect (d+1) m m 0 z (pathPayment (d+1) m z S theta) ≤
      ExactFourier.phase (numB (2*m)) z k theta := by
  have hc : 0 ≤ Real.cos (S*theta) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by have := mul_nonneg hS ht; linarith [Real.pi_pos]) hcut
  have hbase := DenominatorDeletion.actual_source_no_merge_loss (d+1) m k z S theta
    hexhaust hz.le (by linarith) hc
  have hpoint := joint_mono_cap (d+1) m m 0 le_rfl z hz.le
    (DenominatorDeletion.phaseLoss (d+1) m k z S theta)
    (fun l => ‖charProduct (d+1) m z (centeredPoint z theta) l‖ *
      min 2 (pathPayment (d+1) m z S theta l))
    (fun l hl => actual_phaseLoss_le_clipped (d+1) m k z S theta l hz hz1 hS ht hcut hk hl)
  have hdamp := DeterministicModerateSource.actual_clipped_payment m M d lo z theta a
    hM hm hd hlo hlz (by linarith) ht hta
    (pathPayment (d+1) m z S theta)
    (fun l _ => pathPayment_nonneg (d+1) m z S theta l hz.le hz1 ht)
  have hpay := hpoint.trans hdamp
  linarith only [hbase, hpay]

end
#print axioms actual_phaseLoss_le_clipped
#print axioms actual_source_signed_deterministic
end Swarm.BBFM7.ModerateSignedBridge
