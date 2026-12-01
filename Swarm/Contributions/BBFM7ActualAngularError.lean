import Swarm.Contributions.BBFM7JointAngularTilt
import Swarm.Contributions.BBFM7ActualMixtureError

/-! Pointwise unconditional actual-source Fourier comparison. Replace
the free retained damping and Taylor/phase-budget assumptions of
actual_mixture_error by literal dyadic sums and a weighted partition
function. The result holds for every exhausting depth, every
0 <= z <= 1 and every real frequency; numerical integration remains. -/

open Finset BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.ActualAngularError

open SourcePathKernel.JointMoments SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open LiteralDyadicPaths AdaptivePhase JointLiteralPayoff JointAngularTilt

noncomputable section

def angularCost (B theta : ℝ) (a : ℝ × ℝ) : ℝ :=
  min B (variance a.1*(1-Real.cos (a.2*theta)))

def groupOriginal (z theta B : ℝ) (w : ℕ) : ℝ :=
  2*angularCost B theta (probability (z^w),(w:ℝ))

def groupMerged (z theta B : ℝ) (w : ℕ) : ℝ :=
  angularCost B theta (probability ((z^w)^2),2*(w:ℝ))

def angularDiff (z theta B : ℝ) (w : ℕ) : ℝ :=
  groupOriginal z theta B w-groupMerged z theta B w

def angularBase (d m : ℕ) (z theta B : ℝ) : ℝ :=
  ∑ i ∈ range d, (levelRow i m:ℝ)*groupOriginal z theta B (2^i)

def lossCoeff (z : ℝ) (w : ℕ) : ℝ :=
  2*(w:ℝ)*(probability (z^w)-probability ((z^w)^2))

theorem actual_angular_sum (d m : ℕ) (z theta B : ℝ)
    (l : ℕ → ℕ) (hl : CapOK d m l) :
    bitSum (angularCost B theta) (actualBits d m z l) =
      angularBase d m z theta B-lagTotal (angularDiff z theta B) d 1 l 0 := by
  rw [actual_bitSum, lagTotal_sum, angularBase]
  simp only [zero_add, one_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : l i ≤ levelRow i m := by
    rw [levelRow_div]
    exact hl i (mem_range.mp hi)
  simp only [angularDiff, groupOriginal, groupMerged, levelTilt_pow,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hle]
  ring

theorem actual_loss_sum (d : ℕ) (z : ℝ) (l : ℕ → ℕ) :
    meanLoss d z l = lagTotal (lossCoeff z) d 1 l 0 := by
  rw [meanLoss, lagTotal_sum]
  simp only [zero_add, one_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [lossCoeff, levelTilt_pow, Nat.cast_pow, Nat.cast_ofNat]

/-- All levels and both kinds of bits participate in the reserve,
including the exact maximum over at most k deleted factors. -/
theorem actual_retained_angular (d m : ℕ) (z theta B : ℝ)
    (l : ℕ → ℕ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hB : 0 ≤ B)
    (hl : CapOK (d+1) m l) (k : ℕ) :
    retained k (factors (actualBits (d+1) m z l) theta) ≤
      Real.exp (lagTotal (angularDiff z theta B) (d+1) 1 l
        (-angularBase (d+1) m z theta B+(k:ℝ)*B)) := by
  let bs := actualBits (d+1) m z l
  have hp : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
    dsimp [bs]
    rw [actualBits_dyadic]
    apply path_probs
    exact dyadic_layers_ok m d 0 z l hz hz1
      (fun i hi => hl i (by omega)) (Nat.zero_le _)
  have hh := retained_weight_payment bs theta 1 B (by norm_num) hB
    (angularCost B theta) hp
    (fun a _ => ⟨min_le_left _ _, Real.exp_le_exp.mpr
      (by
        change -(variance a.1*(1-Real.cos (a.2*theta))) ≤
          -1*min B (variance a.1*(1-Real.cos (a.2*theta)))
        linarith only [min_le_right B (variance a.1*(1-Real.cos (a.2*theta)))])⟩) k
  change retained k (factors bs theta) ≤
    Real.exp (-1*(bitSum (angularCost B theta) bs-(k:ℝ)*B)) at hh
  have he := actual_angular_sum (d+1) m z theta B l hl
  change bitSum (angularCost B theta) bs = _ at he
  rw [he] at hh
  apply hh.trans
  apply Real.exp_le_exp.mpr
  rw [lagTotal_sum, lagTotal_sum]
  linarith

/-- Deterministic maximum of the two possible per-group costs at each
actual level. No moment or Taylor-envelope premise is required. -/
def costUpper (d m : ℕ) (z : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∑ i ∈ range d, (levelRow i m:ℝ) *
    max (2*f (probability (levelTilt i z),(2:ℝ)^i))
      (f (probability ((levelTilt i z)^2),2*(2:ℝ)^i))

theorem actual_bitSum_le (d m : ℕ) (z : ℝ) (l : ℕ → ℕ)
    (f : ℝ × ℝ → ℝ) (hl : CapOK d m l) :
    bitSum f (actualBits d m z l) ≤ costUpper d m z f := by
  rw [actual_bitSum, costUpper]
  apply Finset.sum_le_sum
  intro i hi
  have hle : l i ≤ levelRow i m := by
    rw [levelRow_div]
    exact hl i (mem_range.mp hi)
  let A := f (probability (levelTilt i z),(2:ℝ)^i)
  let G := f (probability ((levelTilt i z)^2),2*(2:ℝ)^i)
  change ((2*(levelRow i m-l i):ℕ):ℝ)*A+(l i:ℝ)*G ≤
    (levelRow i m:ℝ)*max (2*A) G
  push_cast [Nat.cast_sub hle]
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (2*A) G)
    (sub_nonneg.mpr (show (l i:ℝ) ≤ (levelRow i m:ℝ) by exact_mod_cast hle))
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (2*A) G)
    (Nat.cast_nonneg (l i))
  linarith only [h1,h2]

def cubicCost (theta : ℝ) (a : ℝ × ℝ) : ℝ :=
  (bernoulli a.1 (a.2*theta)).imagCost

def fourthCost (theta : ℝ) (a : ℝ × ℝ) : ℝ :=
  (bernoulli a.1 (a.2*theta)).realCost

lemma sumE_factors_bitSum (bs : List (ℝ × ℝ)) (theta : ℝ) :
    sumE (factors bs theta) = bitSum (fourthCost theta) bs := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    change Factor.realCost (bernoulli a.1 (a.2*theta)) +
        ((factors bs theta).map Factor.realCost).sum =
      fourthCost theta a + (bs.map (fourthCost theta)).sum
    rw [show Factor.realCost (bernoulli a.1 (a.2*theta)) = fourthCost theta a by rfl]
    have ih' : ((factors bs theta).map Factor.realCost).sum =
        (bs.map (fourthCost theta)).sum := ih
    rw [ih']

lemma sumI_factors_bitSum (bs : List (ℝ × ℝ)) (theta : ℝ) :
    sumI (factors bs theta) = bitSum (cubicCost theta) bs := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    change Factor.imagCost (bernoulli a.1 (a.2*theta)) +
        ((factors bs theta).map Factor.imagCost).sum =
      cubicCost theta a + (bs.map (cubicCost theta)).sum
    rw [show Factor.imagCost (bernoulli a.1 (a.2*theta)) = cubicCost theta a by rfl]
    have ih' : ((factors bs theta).map Factor.imagCost).sum =
        (bs.map (cubicCost theta)).sum := ih
    rw [ih']

/-- All retained errors are paid on the same actual path before
taking the expectation. In particular the sine is not charged
separately from the damping. -/
theorem actual_path_error (d m : ℕ) (z theta B : ℝ) (k : ℕ)
    (l : ℕ → ℕ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hB : 0 ≤ B)
    (hl : CapOK (d+1) m l) :
    |(centerFactor k theta * charProduct (d+1) m z
        (centeredPoint z theta) l).re -
      shiftedGaussian (actualBits (d+1) m z l) theta (k:ℝ)| ≤
    Real.exp (lagTotal (angularDiff z theta B) (d+1) 1 l
        (-angularBase (d+1) m z theta B+2*B)) *
      (costUpper (d+1) m z (fourthCost theta) +
        (costUpper (d+1) m z (cubicCost theta))^2/2+
        |Real.sin ((refMean (d+1) m z-(k:ℝ)-
            lagTotal (lossCoeff z) (d+1) 1 l 0)*theta)| *
          costUpper (d+1) m z (cubicCost theta)) := by
  let bs := actualBits (d+1) m z l
  let fs := factors bs theta
  let D := Real.exp (lagTotal (angularDiff z theta B) (d+1) 1 l
        (-angularBase (d+1) m z theta B+2*B))
  let U := costUpper (d+1) m z (fourthCost theta)
  let T := costUpper (d+1) m z (cubicCost theta)
  have hp : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
    dsimp [bs]
    rw [actualBits_dyadic]
    apply path_probs
    exact dyadic_layers_ok m d 0 z l hz hz1
      (fun i hi => hl i (by omega)) (Nat.zero_le _)
  have hf : ∀ a ∈ fs, Valid a := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact valid_bernoulli b.1 (b.2*theta) (hp b hb).1 (hp b hb).2
  have hD : retained 2 fs ≤ D := by
    simpa only [Nat.cast_ofNat] using actual_retained_angular d m z theta B l hz hz1 hB hl 2
  have hU : sumE fs ≤ U := by
    rw [sumE_factors_bitSum]
    exact actual_bitSum_le (d+1) m z l (fourthCost theta) hl
  have hT : sumI fs ≤ T := by
    rw [sumI_factors_bitSum]
    exact actual_bitSum_le (d+1) m z l (cubicCost theta) hl
  have hi0 := (raw_nonneg fs hf).1
  have ht0 : 0 ≤ T := hi0.trans hT
  have hsq : (sumI fs)^2 ≤ T^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hT) (add_nonneg hi0 ht0)]
  have hpair : pairI fs ≤ T^2/2 :=
    (pairI_le_square fs).trans (by linarith only [hsq])
  have hlocal := actual_retained_error d m z theta D k l hz hz1 hl hD
  have hmean := actual_mean (d+1) m z l hl
  change bitsMean bs = _ at hmean
  rw [actual_loss_sum] at hmean
  change _ ≤ D*(sumE fs+pairI fs+
    |Real.sin ((bitsMean bs-(k:ℝ))*theta)| * sumI fs) at hlocal
  rw [hmean, show refMean (d+1) m z-lagTotal (lossCoeff z) (d+1) 1 l 0-(k:ℝ) =
    refMean (d+1) m z-(k:ℝ)-lagTotal (lossCoeff z) (d+1) 1 l 0 by ring] at hlocal
  have hsin := mul_le_mul_of_nonneg_left hT
    (abs_nonneg (Real.sin ((refMean (d+1) m z-(k:ℝ)-
      lagTotal (lossCoeff z) (d+1) 1 l 0)*theta)))
  exact hlocal.trans (mul_le_mul_of_nonneg_left
    (by linarith only [hU,hpair,hsin]) (Real.exp_pos _).le)

/-- Explicit computable envelope for the actual normalized source:
only input parameters, exact path sums and elementary functions.
The clipped angular cap is freely chosen, not an assumed bound. -/
def sourceErrorBound (d m : ℕ) (z theta B : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-angularBase d m z theta B+2*B) *
    actualLagPay (tiltWeights (tiltRatio z) (angularDiff z theta B))
      (lossCoeff z)
      (fun y => costUpper d m z (fourthCost theta)+
        (costUpper d m z (cubicCost theta))^2/2+
        |Real.sin ((refMean d m z-(k:ℝ)-y)*theta)| *
          costUpper d m z (cubicCost theta))
      d m 0 m 1 0 / cutMass (tiltRatio z) d m 0 m 1

theorem actual_mixture_partition_error (d m : ℕ) (z theta B : ℝ) (k : ℕ)
    (hd : m < 2^(d+1)) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hB : 0 ≤ B) :
    |jointPhase (d+1) m z k theta-mixGaussian (d+1) m z theta k| ≤
      sourceErrorBound (d+1) m z theta B k := by
  let F := fun l : ℕ → ℕ => (centerFactor k theta * charProduct (d+1) m z
        (centeredPoint z theta) l).re
  let G := fun l : ℕ → ℕ => shiftedGaussian (actualBits (d+1) m z l) theta (k:ℝ)
  let P := fun y : ℝ => costUpper (d+1) m z (fourthCost theta)+
        (costUpper (d+1) m z (cubicCost theta))^2/2+
        |Real.sin ((refMean (d+1) m z-(k:ℝ)-y)*theta)| *
          costUpper (d+1) m z (cubicCost theta)
  let y := -angularBase (d+1) m z theta B+2*B
  have hh := joint_abs_cap (d+1) m z hz (fun l => F l-G l)
    (fun l => Real.exp (lagTotal (angularDiff z theta B) (d+1) 1 l y)*
      P (lagTotal (lossCoeff z) (d+1) 1 l 0))
    (fun l hl => actual_path_error d m z theta B k l hz hz1 hB hl)
  have he : (fun l => F l-G l) = (fun l => 1*F l+(-1)*G l+0) := by
    funext l
    ring
  rw [he,joint_linear (d+1) m m 0 le_rfl z hz] at hh
  have hpay := joint_exp_payoff_div z hz (d+1) m m 0 1 hd le_rfl
    (Nat.zero_le m) (angularDiff z theta B) (lossCoeff z) P 0 y
  simp only [pow_one] at hpay
  rw [hpay] at hh
  simpa only [one_mul, neg_one_mul, add_zero, sub_eq_add_neg,
    jointPhase, mixGaussian, sourceErrorBound, F, G, P, y] using hh

/-- This is a statement about literal polynomial Fourier evaluation,
not a hypothesis relating the polynomial to a separate stochastic law. -/
theorem actual_numB_partition_error (d m : ℕ) (z theta B : ℝ) (k : ℕ)
    (hd : m < 2^(d+1)) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hB : 0 ≤ B) :
    |ExactFourier.phase (numB (2*m)) z k theta -
        mixGaussian (d+1) m z theta k| ≤
      sourceErrorBound (d+1) m z theta B k := by
  rw [← jointPhase_eq (d+1) m hd z hz k theta]
  exact actual_mixture_partition_error d m z theta B k hd hz hz1 hB

end
end Swarm.BBFM7.ActualAngularError
