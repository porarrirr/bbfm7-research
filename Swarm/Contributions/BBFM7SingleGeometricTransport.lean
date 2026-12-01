import Swarm.Contributions.BBFM7SingleGeometricMoments
import Swarm.Contributions.BBFM7OuterDependentMoments

/-! Directed finite-cap moment transport for the single-geometric moderate
ledger. The prefix is taken in the literal dependent joint law; no marginal
independence or variance monotonicity is used. -/
open Finset
open scoped BigOperators

namespace Swarm.BBFM7.SingleGeometricTransport
open MultiBitMoments SingleGeometricMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
noncomputable section

def meanCap (r : ℝ) (K : ℕ) : ℝ :=
  if r = 1 then (K:ℝ) else min (K:ℝ) (r/(1-r))

def varCap (r : ℝ) (K : ℕ) : ℝ :=
  if r = 1 then 0 else min ((K:ℝ)^2/4) (r/(1-r)^2)

theorem capMean_le_meanCap (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    capMean (fun j => r^j) K ≤ meanCap r K := by
  unfold meanCap
  split_ifs with h
  · subst r
    exact (geom_one K).1.le
  · exact le_min (geomMean_le_cap r K hr hr1)
      (geomMean_le_ratio r K hr (lt_of_le_of_ne hr1 h))

theorem capVar_le_varCap (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    capVar (fun j => r^j) K ≤ varCap r K := by
  unfold varCap
  split_ifs with h
  · subst r
    exact (geom_one K).2.le
  · exact le_min (geomVar_le_cap r K hr hr1)
      (geomVar_le_ratio r K hr (lt_of_le_of_ne hr1 h))

lemma slope_nonneg (d : ℕ) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) :
    0 ≤ SingleGeometricMoments.slope d C := by
  induction d generalizing C with
  | zero => simp [SingleGeometricMoments.slope]
  | succ d ih =>
    rw [SingleGeometricMoments.slope]
    exact add_nonneg (hC 0) (div_nonneg (ih _ (fun i => hC (i+1))) (by norm_num))

/-- Replace each exact capped comparison mean by a directed upper value. -/
def meanUpper : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | d+1, C, mu =>
    meanUpper d (fun i => C (i+1)) (fun i => mu (i+1)) +
      SingleGeometricMoments.slope d (fun i => C (i+1))/2 + SingleGeometricMoments.slope (d+1) C * mu 0

/-- Replace each exact capped comparison variance by a directed upper value,
without comparing variances of stochastically ordered laws. -/
def varUpper : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | d+1, C, v =>
    varUpper d (fun i => C (i+1)) (fun i => v (i+1)) +
      SingleGeometricMoments.slope (d+1) C ^ 2 * v 0

private lemma childCap (U i : ℕ) :
    (U/2)/2^i = U/2^(i+1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm (2^i:ℕ) 2]

theorem rewardMean_le_upper (d U : ℕ) (T : ℕ → ℕ → ℝ) (C mu : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i) (hmu : ∀ i < d, capMean (T i) (U/2^i) ≤ mu i) :
    rewardMean d U T C ≤ meanUpper d C mu := by
  induction d generalizing U T C mu with
  | zero => simp [rewardMean, meanUpper]
  | succ d ih =>
    have hs : ∀ i < d,
        capMean (T (i+1)) ((U/2)/2^i) ≤ mu (i+1) := by
      intro i hi
      rw [childCap]
      exact hmu (i+1) (by omega)
    have h0 : capMean (T 0) U ≤ mu 0 := by
      simpa using hmu 0 (by omega)
    have ht := ih (U/2) (fun i => T (i+1)) (fun i => C (i+1))
      (fun i => mu (i+1)) (fun i => hC (i+1)) hs
    have hp := mul_le_mul_of_nonneg_left h0 (slope_nonneg (d+1) C hC)
    simp only [rewardMean, meanUpper]
    linarith only [ht, hp]

theorem rewardVar_le_upper (d U : ℕ) (T : ℕ → ℕ → ℝ) (C v : ℕ → ℝ)
    (hv : ∀ i < d, capVar (T i) (U/2^i) ≤ v i) :
    rewardVar d U T C ≤ varUpper d C v := by
  induction d generalizing U T C v with
  | zero => simp [rewardVar, varUpper]
  | succ d ih =>
    have hs : ∀ i < d,
        capVar (T (i+1)) ((U/2)/2^i) ≤ v (i+1) := by
      intro i hi
      rw [childCap]
      exact hv (i+1) (by omega)
    have h0 : capVar (T 0) U ≤ v 0 := by
      simpa using hv 0 (by omega)
    have ht := ih (U/2) (fun i => T (i+1)) (fun i => C (i+1))
      (fun i => v (i+1)) hs
    have hp := mul_le_mul_of_nonneg_left h0 (sq_nonneg (SingleGeometricMoments.slope (d+1) C))
    simp only [rewardVar, varUpper]
    exact add_le_add ht hp

/-- For the final row band U is the actual m. Every cap is finite, but the
ratio upper bounds are independent of U. -/
theorem reward_ratio_bounds (d U : ℕ) (R C : ℕ → ℝ)
    (hr : ∀ i < d, 0 ≤ R i ∧ R i < 1) (hC : ∀ i, 0 ≤ C i) :
    rewardMean d U (fun i j => R i^j) C ≤
      meanUpper d C (fun i => R i/(1-R i)) ∧
    rewardVar d U (fun i j => R i^j) C ≤
      varUpper d C (fun i => R i/(1-R i)^2) := by
  constructor
  · exact rewardMean_le_upper d U _ C _ hC
      (fun i hi => geomMean_le_ratio (R i) _ (hr i hi).1 (hr i hi).2)
  · exact rewardVar_le_upper d U _ C _
      (fun i hi => geomVar_le_ratio (R i) _ (hr i hi).1 (hr i hi).2)

theorem reward_cap_bounds (d U : ℕ) (R C : ℕ → ℝ)
    (hr : ∀ i < d, 0 ≤ R i ∧ R i ≤ 1) (hC : ∀ i, 0 ≤ C i) :
    rewardMean d U (fun i j => R i^j) C ≤
      meanUpper d C (fun i => meanCap (R i) (U/2^i)) ∧
    rewardVar d U (fun i j => R i^j) C ≤
      varUpper d C (fun i => varCap (R i) (U/2^i)) := by
  constructor
  · exact rewardMean_le_upper d U _ C _ hC
      (fun i hi => capMean_le_meanCap (R i) _ (hr i hi).1 (hr i hi).2)
  · exact rewardVar_le_upper d U _ C _
      (fun i hi => capVar_le_varCap (R i) _ (hr i hi).1 (hr i hi).2)

lemma lagPay_eq_sum (h : ℕ) (C : ℕ → ℝ) (l : ℕ → ℕ) :
    lagPay h C l = ∑ i ∈ range h, C i*(l i:ℝ) := by
  induction h generalizing C l with
  | zero => simp [lagPay]
  | succ h ih =>
    rw [lagPay, ih, Finset.sum_range_succ']
    ring

/-- The first h levels have exactly the same marginal law in a deeper
joint expectation. This is an equality of literal dependent laws. -/
theorem joint_prefix_payoff (h d m a b : ℕ) (hh : h ≤ d) (ha : a ≤ m)
    (z : ℝ) (hz : 0 ≤ z) (C : ℕ → ℝ) (f : ℝ → ℝ) :
    jointExpect d m a b z (fun l => f (lagPay h C l)) =
      jointExpect h m a b z (fun l => f (lagPay h C l)) := by
  induction h generalizing d m a b z C f with
  | zero =>
    simp only [lagPay]
    simpa only [jointExpect] using joint_const d m a b ha z hz (f 0)
  | succ h ih =>
    cases d with
    | zero => omega
    | succ d =>
      simp only [jointExpect, lagPay, consLag]
      apply congrArg (conditional m a b z)
      funext l
      exact ih d (m/2) ((m-l)/2) 0 (by omega) (by omega) (z^2)
        (sq_nonneg z) (fun i => C (i+1)) (fun y => f (C 0*(l:ℝ)+y))

def lossWeight (z : ℝ) (i : ℕ) : ℝ :=
  2*(2:ℝ)^i*(probability (levelTilt i z)-probability ((levelTilt i z)^2))

lemma meanLoss_eq_lagPay (d : ℕ) (z : ℝ) (l : ℕ → ℕ) :
    meanLoss d z l = lagPay d (lossWeight z) l := by
  rw [lagPay_eq_sum]; rfl

/-- The prefix of the actual source mean-loss is bounded by the single
geometric comparison at the corresponding finite capacity. -/
theorem actual_prefix_le_dom (h d m U : ℕ) (z : ℝ) (R C : ℕ → ℝ)
    (hh : h ≤ d) (hm : m ≤ U) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ R i ∧ R i ≤ 1)
    (hR : ∀ i, rho (levelTilt i z) ≤ R i)
    (hC : ∀ i, 0 ≤ C i) (hw : ∀ i < h, lossWeight z i ≤ C i)
    (f : ℝ → ℝ) (hf : Monotone f) :
    jointExpect d m m 0 z (fun l => f (meanLoss h z l)) ≤
      dom h U (fun i j => R i^j) C 0 0 f := by
  calc
    _ ≤ jointExpect d m m 0 z (fun l => f (lagPay h C l)) := by
      apply joint_mono d m m 0 le_rfl z hz.le
      intro l
      apply hf
      rw [meanLoss_eq_lagPay, lagPay_eq_sum, lagPay_eq_sum]
      exact Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_right (hw i (Finset.mem_range.mp hi)) (Nat.cast_nonneg _))
    _ = jointExpect h m m 0 z (fun l => f (lagPay h C l)) :=
      joint_prefix_payoff h d m m 0 hh le_rfl z hz.le C f
    _ ≤ _ := actual_geom_root_le_dom h m U z R C f hm hz hr hR hC hf

end
#print axioms reward_ratio_bounds
#print axioms reward_cap_bounds
#print axioms joint_prefix_payoff
#print axioms actual_prefix_le_dom
end Swarm.BBFM7.SingleGeometricTransport
