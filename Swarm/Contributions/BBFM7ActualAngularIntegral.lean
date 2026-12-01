import Swarm.Contributions.BBFM7ActualAngularError
import Swarm.Contributions.BBFM7TiltedMomentJet

/-! Integrate the unconditional literal source envelope. No new
integrability, Fourier identity or stochastic premises are introduced.
The resulting explicit integral bound still needs a positive analytic
or rational certificate on the saddle ranges. -/

open Finset Polynomial BinaryResearch MeasureTheory
open scoped BigOperators Interval

namespace Swarm.BBFM7.ActualAngularIntegral

open SourcePathKernel
open SourcePathKernel.JointMoments SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open LiteralDyadicPaths AdaptivePhase JointLiteralPayoff JointAngularTilt
open ActualAngularError TiltedMomentJet

noncomputable section

theorem joint_continuous (d m a b : ℕ) (z : ℝ)
    (f : ℝ → (ℕ → ℕ) → ℝ) (hf : ∀ l, Continuous (fun theta => f theta l)) :
    Continuous (fun theta => jointExpect d m a b z (f theta)) := by
  induction d generalizing m a b z f with
  | zero => exact hf _
  | succ d ih =>
    simp only [jointExpect, conditional, SourcePathKernel.weighted]
    apply Continuous.div_const
    apply continuous_finsetSum
    intro j _
    apply continuous_const.mul
    exact ih (m/2) ((m-(m-a+j))/2) 0 (z^2)
      (fun theta l => f theta (consLag (m-a+j) l))
      (fun l => hf (consLag (m-a+j) l))

theorem mix_continuous (d m : ℕ) (z : ℝ) (k : ℕ) :
    Continuous (fun theta => mixGaussian d m z theta k) := by
  unfold mixGaussian
  apply joint_continuous
  intro l
  unfold shiftedGaussian
  fun_prop

lemma angularCost_cont (B : ℝ) (a : ℝ × ℝ) :
    Continuous (fun theta => angularCost B theta a) := by
  unfold angularCost
  fun_prop

lemma groupOriginal_cont (z B : ℝ) (w : ℕ) :
    Continuous (fun theta => groupOriginal z theta B w) := by
  exact continuous_const.mul (angularCost_cont B _)

lemma groupMerged_cont (z B : ℝ) (w : ℕ) :
    Continuous (fun theta => groupMerged z theta B w) :=
  angularCost_cont B _

lemma angularDiff_cont (z B : ℝ) (w : ℕ) :
    Continuous (fun theta => angularDiff z theta B w) :=
  (groupOriginal_cont z B w).sub (groupMerged_cont z B w)

lemma angularBase_cont (d m : ℕ) (z B : ℝ) :
    Continuous (fun theta => angularBase d m z theta B) := by
  unfold angularBase
  exact continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (groupOriginal_cont z B (2^i)))

lemma cubic_cont (a : ℝ × ℝ) :
    Continuous (fun theta => cubicCost theta a) := by
  change Continuous (fun theta => variance a.1*(1-2*variance a.1)*|a.2*theta|^3/6)
  fun_prop

lemma fourth_cont (a : ℝ × ℝ) :
    Continuous (fun theta => fourthCost theta a) := by
  change Continuous (fun theta => variance a.1*(a.2*theta)^4/24)
  fun_prop

lemma costUpper_cont (d m : ℕ) (z : ℝ)
    (f : ℝ → ℝ × ℝ → ℝ) (hf : ∀ a, Continuous (fun theta => f theta a)) :
    Continuous (fun theta => costUpper d m z (f theta)) := by
  unfold costUpper
  exact continuous_finsetSum _ (fun i _ =>
    continuous_const.mul ((continuous_const.mul (hf _)).max (hf _)))

lemma lagTotal_cont (d w : ℕ) (l : ℕ → ℕ)
    (C : ℝ → ℕ → ℝ) (y : ℝ → ℝ)
    (hC : ∀ w, Continuous (fun theta => C theta w)) (hy : Continuous y) :
    Continuous (fun theta => lagTotal (C theta) d w l (y theta)) := by
  simp_rw [lagTotal_sum]
  exact hy.add (continuous_finsetSum _ (fun i _ =>
    (hC (w*2^i)).mul continuous_const))

def pathEnvelope (d m : ℕ) (z theta B : ℝ) (k : ℕ) (l : ℕ → ℕ) : ℝ :=
  Real.exp (lagTotal (angularDiff z theta B) d 1 l
    (-angularBase d m z theta B+2*B)) *
      (costUpper d m z (fourthCost theta) +
        (costUpper d m z (cubicCost theta))^2/2+
        |Real.sin ((refMean d m z-(k:ℝ)-
            lagTotal (lossCoeff z) d 1 l 0)*theta)| *
          costUpper d m z (cubicCost theta))

lemma pathEnvelope_cont (d m : ℕ) (z B : ℝ) (k : ℕ) (l : ℕ → ℕ) :
    Continuous (fun theta => pathEnvelope d m z theta B k l) := by
  unfold pathEnvelope
  have h := lagTotal_cont d 1 l (fun theta w => angularDiff z theta B w)
    (fun theta => -angularBase d m z theta B+2*B)
    (angularDiff_cont z B)
    ((angularBase_cont d m z B).neg.add continuous_const)
  have hu := costUpper_cont d m z fourthCost fourth_cont
  have ht := costUpper_cont d m z cubicCost cubic_cont
  exact (Real.continuous_exp.comp h).mul ((hu.add ((ht.pow 2).div_const 2)).add
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs).mul ht))

theorem envelope_eq (d m : ℕ) (z theta B : ℝ) (k : ℕ)
    (hd : m < 2^d) (hz : 0 ≤ z) :
    sourceErrorBound d m z theta B k =
      jointExpect d m m 0 z (fun l => pathEnvelope d m z theta B k l) := by
  let P := fun y : ℝ => costUpper d m z (fourthCost theta)+
    (costUpper d m z (cubicCost theta))^2/2+
    |Real.sin ((refMean d m z-(k:ℝ)-y)*theta)| *
      costUpper d m z (cubicCost theta)
  have h := joint_exp_payoff_div z hz d m m 0 1 hd le_rfl (Nat.zero_le m)
    (angularDiff z theta B) (lossCoeff z) P 0
    (-angularBase d m z theta B+2*B)
  simpa only [pow_one,sourceErrorBound,pathEnvelope,P] using h.symm

theorem error_continuous (d m : ℕ) (z B : ℝ) (k : ℕ)
    (hd : m < 2^d) (hz : 0 ≤ z) :
    Continuous (fun theta => sourceErrorBound d m z theta B k) := by
  simp_rw [envelope_eq d m z _ B k hd hz]
  exact joint_continuous d m m 0 z (fun theta l => pathEnvelope d m z theta B k l)
    (pathEnvelope_cont d m z B k)

def lowerCurve (d m : ℕ) (z B : ℝ) (k : ℕ) (theta : ℝ) : ℝ :=
  2*(1-Real.cos theta)*(mixGaussian d m z theta k-sourceErrorBound d m z theta B k)

theorem lowerCurve_cont (d m : ℕ) (z B : ℝ) (k : ℕ)
    (hd : m < 2^d) (hz : 0 ≤ z) :
    Continuous (lowerCurve d m z B k) := by
  unfold lowerCurve
  exact (continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul
    ((mix_continuous d m z k).sub (error_continuous d m z B k hd hz))

/-- Unconditional signed actual-source curvature lower bound on ANY
finite arc. This is suitable for disjoint arc integration and
high-frequency replacement by independently proved source tails. -/
theorem actual_arc_lower (d m : ℕ) (z B : ℝ) (k : ℕ) (a b : ℝ)
    (hd : m < 2^(d+1)) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hB : 0 ≤ B)
    (hab : a ≤ b) :
    (∫ theta in a..b, lowerCurve (d+1) m z B k theta) ≤
      ∫ theta in a..b, ExactFourier.curve (numB (2*m)) z k theta := by
  apply intervalIntegral.integral_mono_on hab
    ((lowerCurve_cont (d+1) m z B k hd hz).intervalIntegrable _ _)
    ((ExactFourier.curve_continuous _ z k).intervalIntegrable _ _)
  intro theta _
  have h := actual_numB_partition_error d m z theta B k hd hz hz1 hB
  have hlow : mixGaussian (d+1) m z theta k-sourceErrorBound (d+1) m z theta B k ≤
      ExactFourier.phase (numB (2*m)) z k theta := by
    linarith only [(abs_le.mp h).1]
  exact mul_le_mul_of_nonneg_left hlow
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one theta)))

/-- Exact coefficient second difference of the actual numB, not an
abstract transform. Only positivity of the explicit lower integral
remains for this method to yield a log-concavity theorem. -/
theorem actual_coefficient_curvature_lower (d m : ℕ) (z B : ℝ) (k : ℕ)
    (hd : m < 2^(d+1)) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hB : 0 ≤ B)
    (hk : 1 ≤ k) :
    (∫ theta in (0:ℝ)..Real.pi, lowerCurve (d+1) m z B k theta) ≤
      Real.pi*(2*ExactFourier.weight (numB (2*m)) z k -
        ExactFourier.weight (numB (2*m)) z (k-1) -
        ExactFourier.weight (numB (2*m)) z (k+1)) := by
  have h := actual_arc_lower d m z B k 0 Real.pi hd hz hz1 hB Real.pi_pos.le
  rw [ExactFourier.curve_integral _ z k hk] at h
  exact h

/-- The actual angular-weighted adverse displacement. This instantiates
the exact weighted quadratic on the literal conditional means; there
is no assumed coupling or separately bounded phase norm. -/
theorem actual_adverse_jet (d m : ℕ) (z theta B t : ℝ) (k : ℕ)
    (hd : m < 2^(d+1)) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hB : 0 ≤ B) (ht : 0 < t) :
    let S := refMean (d+1) m z-(k:ℝ)
    let y := -angularBase (d+1) m z theta B+2*B
    let J := moments (tiltWeights (tiltRatio z) (angularDiff z theta B))
      (lossCoeff z) (d+1) m 0 m 1
    (4*t)*jointExpect (d+1) m m 0 z (fun l =>
      retained 2 (factors (actualBits (d+1) m z l) theta) *
        max 0 ((k:ℝ)-bitsMean (actualBits (d+1) m z l))) ≤
      Real.exp y*(J.second+2*(0-S+t)*J.first+
        (0-S+t)^2*J.mass)/cutMass (tiltRatio z) (d+1) m 0 m 1 := by
  dsimp only
  let S := refMean (d+1) m z-(k:ℝ)
  let y := -angularBase (d+1) m z theta B+2*B
  have h := joint_mono_cap (d+1) m m 0 le_rfl z hz
    (fun l => retained 2 (factors (actualBits (d+1) m z l) theta) *
      max 0 ((k:ℝ)-bitsMean (actualBits (d+1) m z l)))
    (fun l => Real.exp (lagTotal (angularDiff z theta B) (d+1) 1 l y) *
      max 0 (lagTotal (lossCoeff z) (d+1) 1 l 0-S))
    (by
      intro l hl
      rw [actual_mean (d+1) m z l hl,actual_loss_sum]
      have he : (k:ℝ)-(refMean (d+1) m z-lagTotal (lossCoeff z) (d+1) 1 l 0) =
        lagTotal (lossCoeff z) (d+1) 1 l 0-S := by dsimp [S]; ring
      rw [he]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [Nat.cast_ofNat] using
          actual_retained_angular d m z theta B l hz hz1 hB hl 2) (le_max_left _ _))
  have h' := weighted_adverse_jet z hz (d+1) m m 0 1 hd le_rfl
    (Nat.zero_le m) (angularDiff z theta B) (lossCoeff z) 0 y S t ht
  simp only [pow_one] at h'
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*t)).trans h'

end
end Swarm.BBFM7.ActualAngularIntegral
