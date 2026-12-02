import Swarm.Contributions.BBFM7SingleGeometricBudget

/-! Literal prefix and suffix transport. The full path law is never
replaced by a product law; only its increasing prefix payoff is compared
to the finite geometric law. The suffix is evaluated under jointExpect. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.SingleGeometricSource
open MultiBitMoments SingleGeometricMoments SingleGeometricBudget
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
noncomputable section

lemma lagPay_eq_sum (d : ℕ) (C : ℕ → ℝ) (l : ℕ → ℕ) :
    lagPay d C l = ∑ i ∈ range d, C i*(l i:ℝ) := by
  induction d generalizing C l with
  | zero => simp [lagPay]
  | succ d ih =>
    rw [lagPay, Finset.sum_range_succ', ih]
    ring

lemma lagPay_mono_weights (d : ℕ) (C B : ℕ → ℝ) (l : ℕ → ℕ)
    (h : ∀ i < d, C i ≤ B i) : lagPay d C l ≤ lagPay d B l := by
  simp only [lagPay_eq_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (h i (mem_range.mp hi)) (Nat.cast_nonneg _)

/-- Exact marginal consistency of an arbitrary prefix reward, not merely
consistency of its separate one-dimensional marginals. -/
theorem joint_prefix_payoff (h d m a b : ℕ) (z : ℝ)
    (C : ℕ → ℝ) (f : ℝ → ℝ) (hh : h ≤ d) (ha : a ≤ m) (hz : 0 ≤ z) :
    jointExpect d m a b z (fun l => f (lagPay h C l)) =
      jointExpect h m a b z (fun l => f (lagPay h C l)) := by
  induction h generalizing d m a b z C f with
  | zero =>
    change jointExpect d m a b z (fun _ => f 0) = f 0
    exact joint_const d m a b ha z hz (f 0)
  | succ h ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [jointExpect, jointExpect]
      apply congrArg (conditional m a b z)
      funext l
      simp only [lagPay, consLag]
      exact ih d (m/2) ((m-l)/2) 0 (z^2) (fun i => C (i+1))
        (fun y => f (C 0*(l:ℝ)+y)) (by omega) (by omega) (sq_nonneg z)

def meanWeight (z : ℝ) (i : ℕ) : ℝ :=
  2*(2:ℝ)^i*(probability (levelTilt i z)-probability ((levelTilt i z)^2))

lemma meanLoss_eq_lagPay (d : ℕ) (z : ℝ) (l : ℕ → ℕ) :
    meanLoss d z l = lagPay d (meanWeight z) l := by
  rw [lagPay_eq_sum]
  unfold meanLoss
  apply Finset.sum_congr rfl
  intro i _
  unfold meanWeight
  ring

lemma meanWeight_nonneg (z : ℝ) (i : ℕ) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ meanWeight z i := by
  have ht := levelTilt_range i z hz hz1
  have hp := AllTiltDisplacement.prob_child_le (levelTilt i z) ht.1 ht.2
  change probability ((levelTilt i z)^2) ≤ probability (levelTilt i z) at hp
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hp)

/-- Real semantic enclosure of the exact weight used by the old scalar
ledger, for an entire closed tilt cell. Rounding upward can be applied
to its right hand side without changing the source law. -/
def cellWeight (lo hi : ℝ) (i : ℕ) : ℝ :=
  2*(2:ℝ)^i*min
    (probability (levelTilt i hi)-probability ((levelTilt i lo)^2))
    (levelTilt i hi*(1-levelTilt i lo)/
      ((1+levelTilt i lo)*(1+(levelTilt i lo)^2)))

theorem meanWeight_le_cell (lo z hi : ℝ) (i : ℕ) (hlo : 0 < lo)
    (hl : lo ≤ z) (hh : z ≤ hi) (hhi : hi ≤ 1) :
    meanWeight z i ≤ cellWeight lo hi i := by
  have ht := levelTilt_range i lo hlo (hl.trans (hh.trans hhi))
  have hu := levelTilt_range i hi (hlo.trans_le (hl.trans hh)) hhi
  exact mul_le_mul_of_nonneg_left
    (cell_probability_gap _ _ _ ht.1.le
      (levelTilt_mono_nonneg i lo z hlo.le hl)
      (levelTilt_mono_nonneg i z hi (hlo.trans_le hl).le hh) hu.2)
    (by positivity)

theorem actual_meanLoss_prefix_sq (h d m U : ℕ) (z s : ℝ)
    (R C M V : ℕ → ℝ) (hh : h ≤ d) (hm : m ≤ U) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ R i ∧ R i ≤ 1)
    (hR : ∀ i, rho (levelTilt i z) ≤ R i) (hC : ∀ i, 0 ≤ C i)
    (hw : ∀ i < h, meanWeight z i ≤ C i)
    (hM : ∀ i < h, capMean (fun j => R i^j) (levelRow i U) ≤ M i)
    (hV : ∀ i < h, capVar (fun j => R i^j) (levelRow i U) ≤ V i) :
    jointExpect d m m 0 z (fun l => (max 0 (meanLoss h z l-s))^2) ≤
      varBudget h C V + (max 0 (meanBudget h C M-s))^2 := by
  calc
    _ ≤ jointExpect d m m 0 z (fun l => (max 0 (lagPay h C l-s))^2) := by
      apply joint_mono d m m 0 le_rfl z hz.le
      intro l
      rw [meanLoss_eq_lagPay]
      exact positive_sq_monotone s (lagPay_mono_weights h (meanWeight z) C l hw)
    _ = jointExpect h m m 0 z (fun l => (max 0 (lagPay h C l-s))^2) :=
      joint_prefix_payoff h d m m 0 z C (fun y => (max 0 (y-s))^2) hh le_rfl hz.le
    _ ≤ _ := actual_positive_sq_budget h m U z s R C M V hm hz hr hR hC hM hV

theorem actual_meanLoss_prefix_first (h d m U : ℕ) (z s t : ℝ)
    (R C M V : ℕ → ℝ) (hh : h ≤ d) (hm : m ≤ U) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ R i ∧ R i ≤ 1)
    (hR : ∀ i, rho (levelTilt i z) ≤ R i) (hC : ∀ i, 0 ≤ C i)
    (hw : ∀ i < h, meanWeight z i ≤ C i)
    (hM : ∀ i < h, capMean (fun j => R i^j) (levelRow i U) ≤ M i)
    (hV : ∀ i < h, capVar (fun j => R i^j) (levelRow i U) ≤ V i)
    (ht : 0 < t) (hguard : varBudget h C V+(meanBudget h C M-s)^2 ≤ t^2) :
    jointExpect d m m 0 z (fun l => max 0 (meanLoss h z l-s)) ≤
      (t+meanBudget h C M-s)/2 := by
  calc
    _ ≤ jointExpect d m m 0 z (fun l => max 0 (lagPay h C l-s)) := by
      apply joint_mono d m m 0 le_rfl z hz.le
      intro l
      rw [meanLoss_eq_lagPay]
      exact max_le_max le_rfl (sub_le_sub_right
        (lagPay_mono_weights h (meanWeight z) C l hw) s)
    _ = jointExpect h m m 0 z (fun l => max 0 (lagPay h C l-s)) :=
      joint_prefix_payoff h d m m 0 z C (fun y => max 0 (y-s)) hh le_rfl hz.le
    _ ≤ _ := actual_positive_first_budget h m U z s t R C M V
      hm hz hr hR hC hM hV ht hguard

def suffixLoss (d h : ℕ) (z : ℝ) (l : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range d \ range h, meanWeight z i*(l i:ℝ)

lemma meanLoss_split (d h : ℕ) (z : ℝ) (l : ℕ → ℕ) (hh : h ≤ d) :
    meanLoss d z l = meanLoss h z l+suffixLoss d h z l := by
  simp only [meanLoss_eq_lagPay, lagPay_eq_sum, suffixLoss]
  have hs := Finset.sum_sdiff (f := fun i => meanWeight z i*(l i:ℝ)) (Finset.range_mono hh)
  linarith only [hs]

lemma suffixLoss_nonneg (d h : ℕ) (z : ℝ) (l : ℕ → ℕ)
    (hz : 0 < z) (hz1 : z ≤ 1) : 0 ≤ suffixLoss d h z l := by
  unfold suffixLoss
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (meanWeight_nonneg z i hz hz1) (Nat.cast_nonneg _))

/-- The first omitted-level payment is an exact sum of actual marginals. -/
theorem actual_suffix_first (d h m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    jointExpect d m m 0 z (suffixLoss d h z) =
      ∑ i ∈ range d \ range h, meanWeight z i*
        pathExpect i m m 0 z (fun l => (l:ℝ)) := by
  unfold suffixLoss
  rw [AggregateLoss.joint_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [joint_scale d m m 0 le_rfl z hz,
      joint_marginal d i m m 0 (mem_range.mp (mem_sdiff.mp hi).1) le_rfl z hz]
  · exact le_rfl
  · exact hz

/-- No actual-lag independence is needed for the second omitted-level
payment: use the audited L2 triangle inequality on the literal law. -/
theorem actual_suffix_L2 (d h m : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    Real.sqrt (jointExpect d m m 0 z (fun l => (suffixLoss d h z l)^2)) ≤
      ∑ i ∈ range d \ range h, meanWeight z i*
        Real.sqrt (pathExpect i m m 0 z (fun l => (l:ℝ)^2)) := by
  let g : ℕ → (ℕ → ℕ) → ℝ := fun i l => meanWeight z i*(l i:ℝ)
  have hm := OuterDependentMoments.joint_minkowski_finset
    (range d \ range h) d m m 0 le_rfl z hz.le g
  apply hm.trans_eq
  apply Finset.sum_congr rfl
  intro i hi
  have he : (fun l => (g i l)^2) =
      (fun l => (meanWeight z i)^2*(l i:ℝ)^2) := by
    funext l
    dsimp [g]
    ring
  rw [he, joint_scale d m m 0 le_rfl z hz.le,
    joint_marginal d i m m 0 (mem_range.mp (mem_sdiff.mp hi).1) le_rfl z hz.le (fun x : ℕ => (x : ℝ)^2),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (meanWeight_nonneg z i hz hz1)]

/-- Adverse phase payment: favorable shifts have no square penalty. -/
lemma adverse_quadratic_le (D s : ℝ) (hD : 0 ≤ D) (hs : 0 ≤ s) :
    max 0 (D*(D-2*s)) ≤ (max 0 (D-s))^2 := by
  by_cases h : D ≤ s
  · rw [max_eq_left (sub_nonpos.mpr h)]
    have hp : D*(D-2*s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD (by linarith)
    rw [max_eq_left hp]
    norm_num
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
    exact max_le (sq_nonneg _) (by nlinarith only [sq_nonneg s])

lemma meanLoss_nonneg (d : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (l : ℕ → ℕ) :
    0 ≤ meanLoss d z l := by
  rw [meanLoss_eq_lagPay, lagPay_eq_sum]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (meanWeight_nonneg z i hz hz1) (Nat.cast_nonneg _))

theorem actual_adverse_phase_payment (d m : ℕ) (z s : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hs : 0 ≤ s) :
    jointExpect d m m 0 z
      (fun l => max 0 (meanLoss d z l*(meanLoss d z l-2*s))) ≤
    jointExpect d m m 0 z (fun l => (max 0 (meanLoss d z l-s))^2) := by
  apply joint_mono d m m 0 le_rfl z hz.le
  intro l
  exact adverse_quadratic_le _ _ (meanLoss_nonneg d z hz hz1 l) hs

/-- Full first payment is bounded by the selected prefix and the literal
suffix, before any scalar rounding. -/
theorem actual_full_first_split (d h m : ℕ) (z s : ℝ)
    (hh : h ≤ d) (hz : 0 < z) (hz1 : z ≤ 1) :
    jointExpect d m m 0 z (fun l => max 0 (meanLoss d z l-s)) ≤
      jointExpect d m m 0 z (fun l => max 0 (meanLoss h z l-s))+
        jointExpect d m m 0 z (suffixLoss d h z) := by
  rw [← AggregateLoss.joint_add d m m 0 le_rfl z hz.le]
  apply joint_mono d m m 0 le_rfl z hz.le
  intro l
  rw [meanLoss_split d h z l hh]
  exact max_le
    (add_nonneg (le_max_left _ _) (suffixLoss_nonneg d h z l hz hz1))
    (by linarith only [le_max_right (0:ℝ) (meanLoss h z l-s)])

theorem actual_full_L2_split (d h m : ℕ) (z s : ℝ)
    (hh : h ≤ d) (hz : 0 < z) (hz1 : z ≤ 1) :
    Real.sqrt (jointExpect d m m 0 z (fun l => (max 0 (meanLoss d z l-s))^2)) ≤
      Real.sqrt (jointExpect d m m 0 z (fun l => (max 0 (meanLoss h z l-s))^2))+
      Real.sqrt (jointExpect d m m 0 z (fun l => (suffixLoss d h z l)^2)) := by
  let F : (ℕ → ℕ) → ℝ := fun l => max 0 (meanLoss h z l-s)
  let G : (ℕ → ℕ) → ℝ := suffixLoss d h z
  have hp : ∀ l, max 0 (meanLoss d z l-s) ≤ F l+G l := by
    intro l
    dsimp [F,G]
    rw [meanLoss_split d h z l hh]
    exact max_le (add_nonneg (le_max_left _ _) (suffixLoss_nonneg d h z l hz hz1))
      (by linarith only [le_max_right (0:ℝ) (meanLoss h z l-s)])
  have hE := joint_mono d m m 0 le_rfl z hz.le
    (fun l => (max 0 (meanLoss d z l-s))^2) (fun l => (F l+G l)^2)
    (fun l => pow_le_pow_left₀ (le_max_left _ _) (hp l) 2)
  have hM := OuterDependentMoments.joint_minkowski_finset ({0,1} : Finset ℕ)
    d m m 0 le_rfl z hz.le (fun i l => if i=0 then F l else G l)
  apply (Real.sqrt_le_sqrt hE).trans
  simpa [F,G] using hM

end
#print axioms joint_prefix_payoff
#print axioms actual_meanLoss_prefix_sq
#print axioms actual_meanLoss_prefix_first
#print axioms actual_suffix_first
#print axioms actual_suffix_L2
#print axioms actual_adverse_phase_payment
#print axioms actual_full_L2_split
end Swarm.BBFM7.SingleGeometricSource
