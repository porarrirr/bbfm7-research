import Swarm.Contributions.BBFM7SingleGeometricMoments

/-! Outward finite-cap moment transport on the same literal dependent law.
The comparison variance is not asserted to bound the actual variance.
Only increasing adverse-payoff expectations are transported. -/
open Finset
open scoped BigOperators

namespace Swarm.BBFM7.SingleGeometricBudget
open MultiBitMoments SingleGeometricMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
noncomputable section

lemma slope_nonneg (d : ℕ) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) :
    0 ≤ slope d C := by
  induction d generalizing C with
  | zero => simp [SingleGeometricMoments.slope]
  | succ d ih =>
    rw [SingleGeometricMoments.slope]
    exact add_nonneg (hC 0) (div_nonneg (ih _ (fun i => hC (i+1))) (by norm_num))

/-- Deterministic budgets for a chosen finite prefix. M and V are outward
bounds on the individual finite comparison means and variances. -/
def meanBudget : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | d+1, C, M =>
    meanBudget d (fun i => C (i+1)) (fun i => M (i+1)) +
    slope d (fun i => C (i+1))/2 + slope (d+1) C*M 0

def varBudget : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | d+1, C, V =>
    varBudget d (fun i => C (i+1)) (fun i => V (i+1)) +
    slope (d+1) C ^ 2 * V 0

theorem rewardMean_le_budget (d U : ℕ) (T : ℕ → ℕ → ℝ)
    (C M : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hM : ∀ i < d, capMean (T i) (levelRow i U) ≤ M i) :
    rewardMean d U T C ≤ meanBudget d C M := by
  induction d generalizing U T C M with
  | zero => simp [rewardMean, meanBudget]
  | succ d ih =>
    have h0 : capMean (T 0) U ≤ M 0 := hM 0 (Nat.zero_lt_succ d)
    have hs : ∀ i < d, capMean (T (i+1)) (levelRow i (U/2)) ≤ M (i+1) := by
      intro i hi
      exact hM (i+1) (by omega)
    have hb := ih (U/2) (fun i => T (i+1)) (fun i => C (i+1))
      (fun i => M (i+1)) (fun i => hC (i+1)) hs
    rw [rewardMean, meanBudget]
    exact add_le_add (add_le_add hb le_rfl)
      (mul_le_mul_of_nonneg_left h0 (slope_nonneg _ _ hC))

theorem rewardVar_le_budget (d U : ℕ) (T : ℕ → ℕ → ℝ)
    (C V : ℕ → ℝ)
    (hV : ∀ i < d, capVar (T i) (levelRow i U) ≤ V i) :
    rewardVar d U T C ≤ varBudget d C V := by
  induction d generalizing U T C V with
  | zero => simp [rewardVar, varBudget]
  | succ d ih =>
    have h0 : capVar (T 0) U ≤ V 0 := hV 0 (Nat.zero_lt_succ d)
    have hs : ∀ i < d, capVar (T (i+1)) (levelRow i (U/2)) ≤ V (i+1) := by
      intro i hi
      exact hV (i+1) (by omega)
    have hb := ih (U/2) (fun i => T (i+1)) (fun i => C (i+1))
      (fun i => V (i+1)) hs
    rw [rewardVar, varBudget]
    exact add_le_add hb (mul_le_mul_of_nonneg_left h0 (sq_nonneg _))

/-- The finite-cap endpoints include a ratio equal to one, without division
by zero. The final unbounded row band instead uses the cap-free estimates. -/
def finiteMean (r : ℝ) (K : ℕ) : ℝ :=
  if r = 1 then (K:ℝ) else min (K:ℝ) (r/(1-r))

def finiteVar (r : ℝ) (K : ℕ) : ℝ :=
  if r = 1 then 0 else min ((K:ℝ)^2/4) (r/(1-r)^2)

lemma geomMean_le_finite (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    capMean (fun h => r^h) K ≤ finiteMean r K := by
  by_cases h : r = 1
  · subst r
    simp only [finiteMean, ↓reduceIte]
    exact geomMean_le_cap 1 K (by norm_num) le_rfl
  · simp only [finiteMean, h, ↓reduceIte]
    exact le_min (geomMean_le_cap r K hr hr1)
      (geomMean_le_ratio r K hr (lt_of_le_of_ne hr1 h))

lemma geomVar_le_finite (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    capVar (fun h => r^h) K ≤ finiteVar r K := by
  by_cases h : r = 1
  · subst r
    simp only [finiteVar, ↓reduceIte, (geom_one K).2, le_rfl]
  · simp only [finiteVar, h, ↓reduceIte]
    exact le_min (geomVar_le_cap r K hr hr1)
      (geomVar_le_ratio r K hr (lt_of_le_of_ne hr1 h))

theorem finite_budget (d U : ℕ) (R C : ℕ → ℝ)
    (hr : ∀ i, 0 ≤ R i ∧ R i ≤ 1) (hC : ∀ i, 0 ≤ C i) :
    rewardMean d U (fun i h => R i^h) C ≤
      meanBudget d C (fun i => finiteMean (R i) (levelRow i U)) ∧
    rewardVar d U (fun i h => R i^h) C ≤
      varBudget d C (fun i => finiteVar (R i) (levelRow i U)) := by
  constructor
  · apply rewardMean_le_budget _ _ _ _ _ hC
    intro i _
    exact geomMean_le_finite (R i) _ (hr i).1 (hr i).2
  · apply rewardVar_le_budget
    intro i _
    exact geomVar_le_finite (R i) _ (hr i).1 (hr i).2

/-- This bound has no upper endpoint on U. Only the chosen prefix needs
strict ratios; the rest may have ratio one. -/
theorem unbounded_budget (d U : ℕ) (R C : ℕ → ℝ)
    (hr : ∀ i < d, 0 ≤ R i ∧ R i < 1) (hC : ∀ i, 0 ≤ C i) :
    rewardMean d U (fun i h => R i^h) C ≤
      meanBudget d C (fun i => R i/(1-R i)) ∧
    rewardVar d U (fun i h => R i^h) C ≤
      varBudget d C (fun i => R i/(1-R i)^2) := by
  constructor
  · apply rewardMean_le_budget _ _ _ _ _ hC
    intro i hi
    exact geomMean_le_ratio (R i) _ (hr i hi).1 (hr i hi).2
  · apply rewardVar_le_budget
    intro i hi
    exact geomVar_le_ratio (R i) _ (hr i hi).1 (hr i hi).2

/-- Direct source positive-part square using outward deterministic budgets,
not variance monotonicity between two different laws. -/
theorem actual_positive_sq_budget (d m U : ℕ) (z s : ℝ)
    (R C M V : ℕ → ℝ) (hm : m ≤ U) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ R i ∧ R i ≤ 1)
    (hR : ∀ i, rho (levelTilt i z) ≤ R i) (hC : ∀ i, 0 ≤ C i)
    (hM : ∀ i < d, capMean (fun h => R i^h) (levelRow i U) ≤ M i)
    (hV : ∀ i < d, capVar (fun h => R i^h) (levelRow i U) ≤ V i) :
    jointExpect d m m 0 z (fun l => (max 0 (lagPay d C l-s))^2) ≤
      varBudget d C V + (max 0 (meanBudget d C M-s))^2 := by
  have h := actual_geom_positive_sq d m U z s R C hm hz hr hR hC
  have hmu := rewardMean_le_budget d U (fun i h => R i^h) C M hC hM
  have hv := rewardVar_le_budget d U (fun i h => R i^h) C V hV
  apply h.trans
  exact add_le_add hv (pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl (sub_le_sub_right hmu s)) 2)

theorem actual_positive_first_budget (d m U : ℕ) (z s t : ℝ)
    (R C M V : ℕ → ℝ) (hm : m ≤ U) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ R i ∧ R i ≤ 1)
    (hR : ∀ i, rho (levelTilt i z) ≤ R i) (hC : ∀ i, 0 ≤ C i)
    (hM : ∀ i < d, capMean (fun h => R i^h) (levelRow i U) ≤ M i)
    (hV : ∀ i < d, capVar (fun h => R i^h) (levelRow i U) ≤ V i)
    (ht : 0 < t) (hguard : varBudget d C V+(meanBudget d C M-s)^2 ≤ t^2) :
    jointExpect d m m 0 z (fun l => max 0 (lagPay d C l-s)) ≤
      (t+meanBudget d C M-s)/2 := by
  exact actual_geom_positive_first d m U z s _ _ t R C hm hz hr hR hC
    (rewardMean_le_budget d U _ C M hC hM)
    (rewardVar_le_budget d U _ C V hV) ht hguard

/-- All intermediate tilts of a real parameter cell stay in their
corresponding endpoint intervals. -/
lemma levelTilt_mono_nonneg (i : ℕ) (a x : ℝ) (ha : 0 ≤ a) (hax : a ≤ x) :
    levelTilt i a ≤ levelTilt i x := by
  induction i generalizing a x with
  | zero => exact hax
  | succ i ih =>
    exact ih (a^2) (x^2) (sq_nonneg a) (pow_le_pow_left₀ ha hax 2)

lemma probability_mono_nonneg (a x : ℝ) (ha : 0 ≤ a) (hax : a ≤ x) :
    probability a ≤ probability x := by
  have hx := ha.trans hax
  unfold probability
  apply (div_le_div_iff₀ (show 0 < 1+a by linarith)
    (show 0 < 1+x by linarith)).2
  nlinarith only [hax]

lemma rho_antitone_unit (a x : ℝ) (ha : 0 < a) (hax : a ≤ x) (hx : x ≤ 1) :
    rho x ≤ rho a := by
  have hx0 : 0 < x := ha.trans_le hax
  have hp := probability_mono_nonneg a x ha.le hax
  have ha1 := hax.trans hx
  have hp1 := AllTiltDisplacement.prob_half a ha ha1
  have hp2 := AllTiltDisplacement.prob_half x hx0 hx
  change probability a ≤ 1/2 at hp1
  change probability x ≤ 1/2 at hp2
  have h1 := SmallTilt.rho_prob a ha
  have h2 := SmallTilt.rho_prob x hx0
  change 1-rho a = 2*probability a*(1-probability a) at h1
  change 1-rho x = 2*probability x*(1-probability x) at h2
  have h := mul_nonneg (sub_nonneg.mpr hp)
    (show 0 ≤ 1-probability x-probability a by linarith)
  nlinarith only [h1, h2, h]

theorem cell_ratio (lo z hi : ℝ) (i : ℕ) (hlo : 0 < lo)
    (hl : lo ≤ z) (hh : z ≤ hi) (hhi : hi ≤ 1) :
    rho (levelTilt i z) ≤ rho (levelTilt i lo) := by
  have h1 := levelTilt_range i lo hlo (hl.trans (hh.trans hhi))
  have h2 := levelTilt_range i z (hlo.trans_le hl) (hh.trans hhi)
  exact rho_antitone_unit _ _ h1.1 (levelTilt_mono_nonneg i lo z hlo.le hl) h2.2

/-- Both directed bounds used in the existing scalar weight ledger.
Their minimum is valid over the entire interval, not just its endpoints. -/
theorem cell_probability_gap (lo x hi : ℝ) (hlo : 0 ≤ lo)
    (hl : lo ≤ x) (hh : x ≤ hi) (hhi : hi ≤ 1) :
    probability x-probability (x^2) ≤
      min (probability hi-probability (lo^2))
        (hi*(1-lo)/((1+lo)*(1+lo^2))) := by
  have hx := hlo.trans hl
  have hx1 := hh.trans hhi
  have hp := probability_mono_nonneg x hi hx hh
  have hq := probability_mono_nonneg (lo^2) (x^2) (sq_nonneg lo)
    (pow_le_pow_left₀ hlo hl 2)
  apply le_min
  · linarith only [hp,hq]
  · have he : probability x-probability (x^2) =
        x*(1-x)/((1+x)*(1+x^2)) := by
      unfold probability
      field_simp
      ring
    rw [he]
    have hnum : x*(1-x) ≤ hi*(1-lo) :=
      mul_le_mul hh (sub_le_sub_left hl 1) (sub_nonneg.mpr hx1) (hx.trans hh)
    have hd : (1+lo)*(1+lo^2) ≤ (1+x)*(1+x^2) :=
      mul_le_mul (add_le_add le_rfl hl)
        (add_le_add le_rfl (pow_le_pow_left₀ hlo hl 2))
        (by positivity) (by positivity)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    exact (mul_le_mul_of_nonneg_right hnum (by positivity)).trans
      (mul_le_mul_of_nonneg_left hd (mul_nonneg (hx.trans hh)
        (sub_nonneg.mpr (hl.trans hx1))))

end
#print axioms finite_budget
#print axioms unbounded_budget
#print axioms actual_positive_sq_budget
#print axioms actual_positive_first_budget
#print axioms cell_ratio
#print axioms cell_probability_gap
end Swarm.BBFM7.SingleGeometricBudget
