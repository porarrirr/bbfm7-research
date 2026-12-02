import Swarm.Contributions.BBFM7ModerateTailPayment

/-! Sum the exact layer payments on the literal joint law. The omitted
part at and beyond level nine is paid by the original fixed 10^-9 pad. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModerateTailPayment
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open ModerateNormalizedSuffix SingleGeometricLedger
noncomputable section
set_option maxHeartbeats 3000000

private lemma joint_minkowski_pair (d m : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (f g : (ℕ → ℕ) → ℝ) :
    Real.sqrt (jointExpect d m m 0 z (fun l => (f l+g l)^2)) ≤
      Real.sqrt (jointExpect d m m 0 z (fun l => (f l)^2))+
      Real.sqrt (jointExpect d m m 0 z (fun l => (g l)^2)) := by
  have h := OuterDependentMoments.joint_minkowski_finset
    ({false,true} : Finset Bool) d m m 0 le_rfl z hz
    (fun b => if b then g else f)
  simpa using h

/-- Exact split, not a surrogate mean-loss. Every first h≤9 path layer
is kept; all following layers remain on the original joint law. -/
lemma meanLoss_split_at (h n : ℕ) (z : ℝ) (l : ℕ → ℕ) (hh : h ≤ 9) :
    meanLoss (9+n) z l-meanLoss h z l =
      (∑ j ∈ range (9-h),
        weightedLag (ModerateNormalizedSuffix.weight z (h+j)) (h+j) l)+highLoss n z l := by
  let f := fun i => weightedLag (ModerateNormalizedSuffix.weight z i) i l
  have he : ∑ i ∈ range 9, f i =
      (∑ i ∈ range h, f i)+∑ j ∈ range (9-h), f (h+j) := by
    have h9 : h+(9-h)=9 := by omega
    conv_lhs => rw [← h9,Finset.sum_range_add]
  rw [meanLoss_split_nine,literal_meanLoss_sum 9,literal_meanLoss_sum h]
  change (∑ i ∈ range 9,f i)+highLoss n z l-(∑ i ∈ range h,f i) =
    (∑ j ∈ range (9-h),f (h+j))+highLoss n z l
  rw [he]
  ring

/-- The literal suffix after an arbitrary selected prefix h is paid by
the sum of the original row tailPayment columns plus the existing pad.
This establishes both L1 and L2 for all exhausting depths and m in
each row band, with no assumption of independent actual lags. -/
theorem actual_suffix_budget (n m M h : ℕ) (lo hi : ℚ) (z : ℝ)
    (U : Option ℕ) (hh : h ≤ 9) (hM : 0 < M) (hm : M ≤ m)
    (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (hz : 0 < z) (hz1 : z ≤ 8/9)
    (hU : ∀ N : ℕ, U = some N → m ≤ N) :
    let f := fun l => meanLoss (9+n) z l-meanLoss h z l
    jointExpect (9+n) m m 0 z f/Real.sqrt (m:ℝ) ≤
      (∑ j ∈ range (9-h), ((tailPayment M U (row lo hi (h+j))).2:ℝ))+1/10^9 ∧
    Real.sqrt (jointExpect (9+n) m m 0 z (fun l => (f l)^2))/Real.sqrt (m:ℝ) ≤
      (∑ j ∈ range (9-h), ((tailPayment M U (row lo hi (h+j))).1:ℝ))+1/10^9 := by
  let d := 9+n
  let f := fun j => weightedLag (ModerateNormalizedSuffix.weight z (h+j)) (h+j)
  let t : (ℕ → ℕ) → ℝ := fun l => ∑ j ∈ range (9-h), f j l
  let g := highLoss n z
  have hm0 : 0 < m := hM.trans_le hm
  have hzle : z ≤ 1 := hz1.trans (by norm_num)
  have hf : (fun l => meanLoss d z l-meanLoss h z l) = fun l => t l+g l := by
    funext l
    exact meanLoss_split_at h n z l hh
  have hrow (j : ℕ) (hj : j ∈ range (9-h)) :=
    actual_row_tailPayment d m M (h+j) lo hi z U
      (by have hj' := mem_range.mp hj; dsimp [d]; omega) hM hm hl hzl hzh hz hzle hU
  have hfirst : jointExpect d m m 0 z t/Real.sqrt (m:ℝ) ≤
      ∑ j ∈ range (9-h), ((tailPayment M U (row lo hi (h+j))).2:ℝ) := by
    change jointExpect d m m 0 z (fun l => ∑ j ∈ range (9-h), f j l)/
      Real.sqrt (m:ℝ) ≤ _
    rw [OuterDependentMoments.joint_finset_sum (range (9-h)) d m m 0
      le_rfl z hz.le f,Finset.sum_div]
    exact Finset.sum_le_sum (fun j hj => (hrow j hj).1)
  have hsecond : Real.sqrt (jointExpect d m m 0 z (fun l => (t l)^2))/Real.sqrt (m:ℝ) ≤
      ∑ j ∈ range (9-h), ((tailPayment M U (row lo hi (h+j))).1:ℝ) := by
    have hMink := OuterDependentMoments.joint_minkowski_finset
      (range (9-h)) d m m 0 le_rfl z hz.le f
    calc
      _ ≤ (∑ j ∈ range (9-h), Real.sqrt (jointExpect d m m 0 z
          (fun l => (f j l)^2)))/Real.sqrt (m:ℝ) :=
        div_le_div_of_nonneg_right hMink (Real.sqrt_nonneg _)
      _ = ∑ j ∈ range (9-h), Real.sqrt (jointExpect d m m 0 z
          (fun l => (f j l)^2))/Real.sqrt (m:ℝ) := by rw [Finset.sum_div]
      _ ≤ _ := Finset.sum_le_sum (fun j hj => (hrow j hj).2)
  have hpad := normalized_high_suffix d n m z (by rfl) hm0 hz hz1
  change jointExpect d m m 0 z (fun l => meanLoss d z l-meanLoss h z l)/
      Real.sqrt (m:ℝ) ≤ _ ∧
    Real.sqrt (jointExpect d m m 0 z (fun l => (meanLoss d z l-meanLoss h z l)^2))/
      Real.sqrt (m:ℝ) ≤ _
  have he : (fun l => (meanLoss d z l-meanLoss h z l)^2) =
      (fun l => (t l+g l)^2) := by
    funext l
    rw [show meanLoss d z l-meanLoss h z l = t l+g l from congrFun hf l]
  constructor
  · rw [hf,OuterDependentMoments.joint_add d m m 0 le_rfl z hz.le t g,add_div]
    exact add_le_add hfirst hpad.1
  · rw [he]
    calc
      _ ≤ (Real.sqrt (jointExpect d m m 0 z (fun l => (t l)^2))+
          Real.sqrt (jointExpect d m m 0 z (fun l => (g l)^2)))/Real.sqrt (m:ℝ) :=
        div_le_div_of_nonneg_right (joint_minkowski_pair d m z hz.le t g)
          (Real.sqrt_nonneg _)
      _ = _ + _ := add_div _ _ _
      _ ≤ _ := add_le_add hsecond hpad.2

end
#print axioms meanLoss_split_at
#print axioms actual_suffix_budget
end Swarm.BBFM7.ModerateTailPayment
