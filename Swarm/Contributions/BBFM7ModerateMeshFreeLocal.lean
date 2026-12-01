import Swarm.Contributions.BBFM7OuterUnconditionalCurvature
import Swarm.Contributions.BBFM7SourceTaylorTelescope

/-! Mesh-free moderate-tilt bounds. The root alone supplies a variance
reserve for every supported path, including the all-merged root. -/

open Polynomial Finset BinaryResearch
open scoped BigOperators
namespace Swarm.BBFM7.ModerateMeshFree
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.SourceTaylor
open ReferenceVariance OuterReferenceMoments OuterDependentMoments
open ActualSignedArc128 ActualGaussianIntegral
noncomputable section

lemma prob_bounds_quarter (z : ℝ) (hz : 1/3 ≤ z) (hz1 : z ≤ 1) :
    1/4 ≤ probability z ∧ probability z ≤ 1/2 := by
  unfold probability
  have h : 0 < 1+z := by linarith
  exact ⟨(le_div_iff₀ h).2 (by linarith), (div_le_iff₀ h).2 (by linarith)⟩

lemma root_variance (z : ℝ) (hz : 1/3 ≤ z) (hz1 : z ≤ 1) :
    3/16 ≤ variance (probability z) := by
  obtain ⟨h1,h2⟩ := prob_bounds_quarter z hz hz1
  unfold variance
  nlinarith only [mul_nonneg (sub_nonneg.mpr h1)
    (show 0 ≤ 3/4-probability z by linarith)]

lemma merged_variance (z : ℝ) (hz : 1/3 ≤ z) (hz1 : z ≤ 1) :
    9/100 ≤ variance (probability (z^2)) := by
  have h2 : 1/9 ≤ z^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z+1/3 by linarith)]
  have h3 : z^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz1) (show 0 ≤ 1+z by linarith)]
  have h4 : 1/10 ≤ probability (z^2) := by
    unfold probability
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have h5 : probability (z^2) ≤ 1/2 := by
    unfold probability
    apply (div_le_iff₀ (by positivity)).2
    linarith
  unfold variance
  nlinarith only [mul_nonneg (sub_nonneg.mpr h4)
    (show 0 ≤ 9/10-probability (z^2) by linarith)]

lemma root_low_variance (d m : ℕ) (z : ℝ) (l : ℕ → ℕ)
    (hz : 1/3 ≤ z) (hz1 : z ≤ 1) (hl : CapOK (d+1) m l) :
    (m:ℝ)/3 ≤ lowVariance 1 (actualBits (d+1) m z l) := by
  have hz0 : 0 < z := by linarith
  let f : ℕ → ℝ := fun i =>
    ((2*(levelRow i m-l i):ℕ):ℝ) *
      lowWeight 1 (probability (levelTilt i z),(2:ℝ)^i) +
    (l i:ℝ)*lowWeight 1 (probability ((levelTilt i z)^2),2*(2:ℝ)^i)
  change (m:ℝ)/3 ≤ bitSum (lowWeight 1) (actualBits (d+1) m z l)
  rw [actual_bitSum]
  change (m:ℝ)/3 ≤ ∑ i ∈ range (d+1), f i
  have hs : f 0 ≤ ∑ i ∈ range (d+1), f i := by
    apply Finset.single_le_sum
    · intro i _
      have hp := probability_bounds (levelTilt i z) (levelTilt_range i z hz0 hz1).1.le
      have hp2 := probability_bounds ((levelTilt i z)^2) (sq_nonneg _)
      exact add_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (lowWeight_nonneg 1 _ hp.1 hp.2))
        (mul_nonneg (Nat.cast_nonneg _) (lowWeight_nonneg 1 _ hp2.1 hp2.2))
    · simp
  have hL : l 0 ≤ m := by simpa using hl 0 (by omega)
  have hroot := root_variance z hz hz1
  have hmerge := merged_variance z hz hz1
  have hroot' : (1:ℝ)/3 ≤ 2*variance (probability z) := by linarith
  have hmerge' : (1:ℝ)/3 ≤ 4*variance (probability (z^2)) := by linarith
  have hpay : (m:ℝ)/3 ≤ f 0 := by
    dsimp [f,levelRow,levelTilt]
    norm_num [lowWeight, Nat.cast_mul, Nat.cast_sub hL]
    have hml : 0 ≤ (m:ℝ)-(l 0:ℝ) := sub_nonneg.mpr (by exact_mod_cast hL)
    nlinarith only [mul_le_mul_of_nonneg_right hroot' hml,
      mul_le_mul_of_nonneg_right hmerge' (Nat.cast_nonneg (l 0))]
  exact hpay.trans hs

lemma bits_variance_ge_low (bs : List (ℝ × ℝ))
    (hp : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1) :
    lowVariance 1 bs ≤ bitsVariance bs := by
  induction bs with
  | nil => simp [lowVariance,bitsVariance]
  | cons b bs ih =>
    have hb := hp b (by simp)
    have ht := ih (fun a ha => hp a (by simp [ha]))
    have hv : 0 ≤ variance b.1*b.2^2 :=
      mul_nonneg (variance_nonneg' _ hb.1 hb.2) (sq_nonneg _)
    have hlocal : lowWeight 1 b ≤ variance b.1*b.2^2 := by
      unfold lowWeight
      split_ifs <;> linarith
    simp only [lowVariance,bitsVariance,List.map_cons,List.sum_cons] at ht ⊢
    linarith only [hlocal,ht]

lemma actual_probs (d m : ℕ) (z : ℝ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hl : CapOK (d+1) m l) :
    ∀ a ∈ actualBits (d+1) m z l, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
  rw [actualBits_dyadic]
  exact path_probs _ (dyadic_layers_ok m d 0 z l hz hz1
    (fun i hi => hl i (by omega)) (Nat.zero_le _))

theorem actual_variance_root (d m : ℕ) (z : ℝ) (l : ℕ → ℕ)
    (hz : 1/3 ≤ z) (hz1 : z ≤ 1) (hl : CapOK (d+1) m l) :
    (m:ℝ)/3 ≤ bitsVariance (actualBits (d+1) m z l) :=
  (root_low_variance d m z l hz hz1 hl).trans
    (bits_variance_ge_low _ (actual_probs d m z l (by linarith) hz1 hl))

/-- Retained two-factor omissions are paid by the same root minimum.
No path event or variance-ratio bound is required. -/
theorem root_retained (d m : ℕ) (hm : 576 ≤ m) (z theta : ℝ)
    (hz : 1/3 ≤ z) (hz1 : z ≤ 1) (ht : 0 ≤ theta)
    (ht8 : theta ≤ 1/8) (l : ℕ → ℕ) (hl : CapOK (d+1) m l) :
    retained 2 (factors (actualBits (d+1) m z l) theta) ≤
      Real.exp (-(m:ℝ)*theta^2/8) := by
  have h := retained_low_variance (actualBits (d+1) m z l) 1 theta
    (by norm_num) (by rw [abs_of_nonneg ht]; simpa using ht8)
    (actual_probs d m z l (by linarith) hz1 hl) 2
  change retained 2 (factors (actualBits (d+1) m z l) theta) ≤ _ at h
  apply h.trans
  apply Real.exp_le_exp.mpr
  have hlow := root_low_variance d m z l hz hz1 hl
  have hm' : (576:ℝ) ≤ m := by exact_mod_cast hm
  have hcoef : (m:ℝ)/8 ≤ (9/20)*(lowVariance 1 (actualBits (d+1) m z l)-32) := by
    linarith only [hlow,hm']
  have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg theta)
  norm_num at hmul ⊢
  nlinarith only [hmul]

/-- The previously audited all-tilt deterministic budgets are enough
at lambda>=1/9. Keep the actual factor list and both costs. -/
theorem moderate_costs (d m : ℕ) (lam theta : ℝ) (hl : 1/9 ≤ lam)
    (ht : 0 ≤ theta) (l : ℕ → ℕ)
    (hc : CapOK (d+1) m l) :
    sumE (factors (actualBits (d+1) m (Real.exp (-lam)) l) theta) ≤
      327*(m:ℝ)*theta^4 ∧
    sumI (factors (actualBits (d+1) m (Real.exp (-lam)) l) theta) ≤
      66*(m:ℝ)*theta^3 := by
  have hl0 : 0 < lam := by linarith
  have hz : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h := literal_costs m d 0 (Real.exp (-lam)) theta l (Real.exp_nonneg _) hz
    (fun i hi => hc i (by omega)) (Nat.zero_le _)
  dsimp only at h
  have hb := small_tilt_costs m d lam theta hl0.le
  rw [abs_of_nonneg ht] at hb
  have h2 : (1/9:ℝ)^2 ≤ lam^2 := pow_le_pow_left₀ (by norm_num) hl 2
  have h3 : (1/9:ℝ)^3 ≤ lam^3 := pow_le_pow_left₀ (by norm_num) hl 3
  rw [actualBits_dyadic]
  change sumE _ ≤ _ ∧ sumI _ ≤ _
  have hp := actual_probs d m (Real.exp (-lam)) l (Real.exp_nonneg _) hz hc
  rw [actualBits_dyadic] at hp
  let fs := (pathBits (dyadicLayers m d 0 (Real.exp (-lam)) l)).map
    (fun a => bernoulli a.1 (a.2*theta))
  have hv : ∀ a ∈ fs, Valid a := by
    intro a ha
    obtain ⟨b,hb',rfl⟩ := List.mem_map.mp ha
    exact valid_bernoulli _ _ (hp b hb').1 (hp b hb').2
  obtain ⟨hi0,he0,_⟩ := raw_nonneg fs hv
  have hi := mul_le_mul_of_nonneg_left h.1 (sq_nonneg lam)
  have he := mul_le_mul_of_nonneg_left h.2 (pow_nonneg hl0.le 3)
  have hI := mul_le_mul_of_nonneg_right h2 hi0
  have hE := mul_le_mul_of_nonneg_right h3 he0
  change 0 ≤ sumI fs at hi0
  change 0 ≤ sumE fs at he0
  change sumE fs ≤ _ ∧ sumI fs ≤ _
  have hm3 : 0 ≤ (m:ℝ)*theta^3 := by positivity
  have hm4 : 0 ≤ (m:ℝ)*theta^4 := by positivity
  constructor
  · nlinarith only [he,hE,hb.2,hm4]
  · nlinarith only [hi,hI,hb.1,hm3]

#print axioms root_retained
#print axioms moderate_costs
end
end Swarm.BBFM7.ModerateMeshFree
