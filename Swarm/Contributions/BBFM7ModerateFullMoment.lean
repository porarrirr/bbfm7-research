import Swarm.Contributions.BBFM7ModeratePrefixBudget

/-! Join the actual prefix comparison with the literal dependent suffix.
The shift at the lower tilt endpoint is the one in the original ledger.
No independent actual lags or additional moment inequalities are assumed. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModerateFullMoment
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open SingleGeometricLedger SingleGeometricTransport
open ModerateNormalizedSuffix ModerateTailPayment ModeratePrefixBudget
noncomputable section
set_option maxHeartbeats 4000000

private lemma joint_minkowski_two (d m : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (f g : (ℕ → ℕ) → ℝ) :
    Real.sqrt (jointExpect d m m 0 z (fun l => (f l+g l)^2)) ≤
      Real.sqrt (jointExpect d m m 0 z (fun l => (f l)^2))+
      Real.sqrt (jointExpect d m m 0 z (fun l => (g l)^2)) := by
  have h := OuterDependentMoments.joint_minkowski_finset
    ({false,true} : Finset Bool) d m m 0 le_rfl z hz
    (fun b => if b then g else f)
  simpa using h

lemma shift_lower (lo z : ℝ) (hlz : lo ≤ z) (hz : z ≤ 8/9) :
    4/(1-lo) ≤ 4/(1-z) :=
  div_le_div_of_nonneg_left (by norm_num) (by linarith) (sub_le_sub_left hlz 1)

/-- Exact normalized bounds for the actual mean-loss positive part
over the FULL exhausting path, at the moderate shift 4/(1-z).
The prefix boxes are exactly the evaluator's momentBox results.
The two suffix sums are the original rounded tail columns.
The remaining arithmetic task is to identify the prefix sums and
suffix sums with the foldl in momentAt and apply its final rounding. -/
theorem actual_full_payoffs (n m M h : ℕ) (U : Option ℕ) (lo hi : ℚ)
    (z : ℝ) (b : ℕ → MomentBox)
    (hh : h ≤ 9) (hM : 0 < M) (hm : M ≤ m)
    (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (hz : 0 < z) (hz1 : z ≤ 8/9)
    (hU : ∀ N : ℕ, U = some N → m ≤ N)
    (hb : ∀ i<h, momentBox (row lo hi i).rho
      (U.map (fun N => N/2^i)) = some (b i)) :
    let d := 9+n
    let C := prefixWeight lo hi h
    let mu := meanUpper h C (fun i => (b i).meanHi)
    let v := varUpper h C (fun i => (b i).varHi)
    let S0 := 4/(1-(lo:ℝ))
    let S := 4/(1-z)
    let F := fun l => max 0 (meanLoss d z l-S)
    jointExpect d m m 0 z F/Real.sqrt (m:ℝ) ≤
      (Real.sqrt (v+(mu-S0)^2)+mu-S0)/(2*Real.sqrt (m:ℝ))+
      ((∑ j ∈ range (9-h), ((tailPayment M U (row lo hi (h+j))).2:ℝ))+1/10^9) ∧
    Real.sqrt (jointExpect d m m 0 z (fun l => (F l)^2))/Real.sqrt (m:ℝ) ≤
      Real.sqrt (v+(max 0 (mu-S0))^2)/Real.sqrt (m:ℝ)+
      ((∑ j ∈ range (9-h), ((tailPayment M U (row lo hi (h+j))).1:ℝ))+1/10^9) := by
  let d := 9+n
  let C := prefixWeight lo hi h
  let mu := meanUpper h C (fun i => (b i).meanHi)
  let v := varUpper h C (fun i => (b i).varHi)
  let S0 := 4/(1-(lo:ℝ))
  let S := 4/(1-z)
  let F := fun l => max 0 (meanLoss d z l-S)
  let A := fun l => max 0 (meanLoss h z l-S0)
  let T := fun l => meanLoss d z l-meanLoss h z l
  have hm0 : 0 < m := hM.trans_le hm
  have hzle : z ≤ 1 := hz1.trans (by norm_num)
  have hp := actual_prefix_payoffs h d m U lo hi z S0 b
    (by dsimp [d]; omega) hl hzl hzh hz hzle hU hb
  have hs := actual_suffix_budget n m M h lo hi z U hh hM hm hl hzl hzh hz hz1 hU
  have hS : S0 ≤ S := shift_lower _ z hzl hz1
  have hT (l : ℕ → ℕ) : 0 ≤ T l := by
    change 0 ≤ meanLoss (9+n) z l-meanLoss h z l
    rw [meanLoss_split_at h n z l hh]
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (weight_bounds (h+j) z hz hzle).1 (Nat.cast_nonneg _)
    · unfold highLoss
      apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (weight_bounds (9+j) z hz hzle).1 (Nat.cast_nonneg _)
  have hpoint (l : ℕ → ℕ) : F l ≤ A l+T l := by
    unfold F A T
    apply max_le
    · exact add_nonneg (le_max_left _ _) (hT l)
    · have h := le_max_right 0 (meanLoss h z l-S0)
      linarith only [h,hS]
  have h1 := joint_mono_cap d m m 0 le_rfl z hz.le F
    (fun l => A l+T l) (fun l _ => hpoint l)
  rw [OuterDependentMoments.joint_add d m m 0 le_rfl z hz.le A T] at h1
  have h2 := joint_mono_cap d m m 0 le_rfl z hz.le
    (fun l => (F l)^2) (fun l => (A l+T l)^2)
    (fun l _ => pow_le_pow_left₀ (le_max_left _ _) (hpoint l) 2)
  have hL2 := (Real.sqrt_le_sqrt h2).trans (joint_minkowski_two d m z hz.le A T)
  have hA2 : Real.sqrt (jointExpect d m m 0 z (fun l => (A l)^2)) ≤
      Real.sqrt (v+(max 0 (mu-S0))^2) := Real.sqrt_le_sqrt hp.2.1
  change jointExpect d m m 0 z F/Real.sqrt (m:ℝ) ≤ _ ∧
    Real.sqrt (jointExpect d m m 0 z (fun l => (F l)^2))/Real.sqrt (m:ℝ) ≤ _
  constructor
  · calc
      _ ≤ (jointExpect d m m 0 z A+jointExpect d m m 0 z T)/Real.sqrt (m:ℝ) :=
        div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = jointExpect d m m 0 z A/Real.sqrt (m:ℝ)+
          jointExpect d m m 0 z T/Real.sqrt (m:ℝ) := add_div _ _ _
      _ ≤ ((Real.sqrt (v+(mu-S0)^2)+mu-S0)/2)/Real.sqrt (m:ℝ)+
          ((∑ j ∈ range (9-h), ((tailPayment M U (row lo hi (h+j))).2:ℝ))+1/10^9) :=
        add_le_add (div_le_div_of_nonneg_right hp.2.2 (Real.sqrt_nonneg _)) hs.1
      _ = _ := by rw [div_div]
  · calc
      _ ≤ (Real.sqrt (jointExpect d m m 0 z (fun l => (A l)^2))+
          Real.sqrt (jointExpect d m m 0 z (fun l => (T l)^2)))/Real.sqrt (m:ℝ) :=
        div_le_div_of_nonneg_right hL2 (Real.sqrt_nonneg _)
      _ = Real.sqrt (jointExpect d m m 0 z (fun l => (A l)^2))/Real.sqrt (m:ℝ)+
          Real.sqrt (jointExpect d m m 0 z (fun l => (T l)^2))/Real.sqrt (m:ℝ) :=
        add_div _ _ _
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hA2 (Real.sqrt_nonneg _)) hs.2

end
#print axioms actual_full_payoffs
end Swarm.BBFM7.ModerateFullMoment
