import Swarm.Contributions.BBFM7SingleGeometricMoments

/-! Finite and unbounded row-band moment bounds for the SAME comparison
law. In the unbounded band the actual comparison cap is still finite;
only its moment upper bound ignores the cap. -/
namespace Swarm.BBFM7.SingleGeometricMoments
open MultiBitMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
noncomputable section

def meanCapUpper (finite : Bool) (r : ℝ) (K : ℕ) : ℝ :=
  if finite then
    if r = 1 then (K:ℝ) else min (K:ℝ) (r/(1-r))
  else r/(1-r)

def varCapUpper (finite : Bool) (r : ℝ) (K : ℕ) : ℝ :=
  if finite then
    if r = 1 then 0 else min ((K:ℝ)^2/4) (r/(1-r)^2)
  else r/(1-r)^2

theorem cap_mean_upper (finite : Bool) (r : ℝ) (K : ℕ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : finite = false → r < 1) :
    capMean (fun h => r^h) K ≤ meanCapUpper finite r K := by
  cases finite
  · simpa [meanCapUpper] using geomMean_le_ratio r K hr (hs rfl)
  · by_cases h : r = 1
    · subst r
      simpa [meanCapUpper] using le_of_eq (geom_one K).1
    · have hh : r < 1 := lt_of_le_of_ne hr1 h
      simpa [meanCapUpper, h] using
        le_min (geomMean_le_cap r K hr hr1) (geomMean_le_ratio r K hr hh)

theorem cap_var_upper (finite : Bool) (r : ℝ) (K : ℕ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : finite = false → r < 1) :
    capVar (fun h => r^h) K ≤ varCapUpper finite r K := by
  cases finite
  · simpa [varCapUpper] using geomVar_le_ratio r K hr (hs rfl)
  · by_cases h : r = 1
    · subst r
      simpa [varCapUpper] using le_of_eq (geom_one K).2
    · have hh : r < 1 := lt_of_le_of_ne hr1 h
      simpa [varCapUpper, h] using
        le_min (geomVar_le_cap r K hr hr1) (geomVar_le_ratio r K hr hh)

lemma slope_nonneg (d : ℕ) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) :
    0 ≤ slope d C := by
  induction d generalizing C with
  | zero => simp [slope]
  | succ d ih =>
    exact add_nonneg (hC 0) (div_nonneg (ih _ (fun i => hC (i+1))) (by norm_num))

def meanUpper (finite : Bool) : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _, _ => 0
  | d+1, U, R, C =>
    meanUpper finite d (U/2) (fun i => R (i+1)) (fun i => C (i+1)) +
    slope d (fun i => C (i+1))/2 +
    slope (d+1) C * meanCapUpper finite (R 0) U

def varUpper (finite : Bool) : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _, _ => 0
  | d+1, U, R, C =>
    varUpper finite d (U/2) (fun i => R (i+1)) (fun i => C (i+1)) +
    slope (d+1) C ^ 2 * varCapUpper finite (R 0) U

theorem reward_mean_upper (finite : Bool) (d U : ℕ) (R C : ℕ → ℝ)
    (hR : ∀ i < d, 0 ≤ R i ∧ R i ≤ 1 ∧ (finite = false → R i < 1))
    (hC : ∀ i, 0 ≤ C i) :
    rewardMean d U (fun i h => R i^h) C ≤ meanUpper finite d U R C := by
  induction d generalizing U R C with
  | zero => simp [rewardMean, meanUpper]
  | succ d ih =>
    have h0 := hR 0 (by omega)
    have htail : ∀ i < d, 0 ≤ R (i+1) ∧ R (i+1) ≤ 1 ∧
        (finite = false → R (i+1) < 1) := fun i hi => hR (i+1) (by omega)
    have ht := ih (U/2) (fun i => R (i+1)) (fun i => C (i+1))
      htail (fun i => hC (i+1))
    have hh := mul_le_mul_of_nonneg_left (cap_mean_upper finite (R 0) U h0.1 h0.2.1 h0.2.2)
      (slope_nonneg (d+1) C hC)
    simp only [rewardMean, meanUpper]
    linarith only [ht, hh]

theorem reward_var_upper (finite : Bool) (d U : ℕ) (R C : ℕ → ℝ)
    (hR : ∀ i < d, 0 ≤ R i ∧ R i ≤ 1 ∧ (finite = false → R i < 1)) :
    rewardVar d U (fun i h => R i^h) C ≤ varUpper finite d U R C := by
  induction d generalizing U R C with
  | zero => simp [rewardVar, varUpper]
  | succ d ih =>
    have h0 := hR 0 (by omega)
    have htail : ∀ i < d, 0 ≤ R (i+1) ∧ R (i+1) ≤ 1 ∧
        (finite = false → R (i+1) < 1) := fun i hi => hR (i+1) (by omega)
    have ht := ih (U/2) (fun i => R (i+1)) (fun i => C (i+1)) htail
    have hh := mul_le_mul_of_nonneg_left (cap_var_upper finite (R 0) U h0.1 h0.2.1 h0.2.2)
      (sq_nonneg (slope (d+1) C))
    simp only [rewardVar, varUpper]
    exact add_le_add ht hh

/-- The explicit cap budgets bound the adverse square on the actual
dependent law, without a supplied comparison mean/variance premise. -/
theorem actual_geom_positive_sq_budget (finite : Bool) (d m U : ℕ) (z s : ℝ)
    (R C : ℕ → ℝ) (hm : m ≤ U) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ R i ∧ R i ≤ 1)
    (hstrict : ∀ i < d, finite = false → R i < 1)
    (hR : ∀ i, rho (levelTilt i z) ≤ R i) (hC : ∀ i, 0 ≤ C i) :
    jointExpect d m m 0 z (fun l => (max 0 (lagPay d C l-s))^2) ≤
      varUpper finite d U R C + (max 0 (meanUpper finite d U R C-s))^2 := by
  have h := actual_geom_positive_sq d m U z s R C hm hz hr hR hC
  have hcond : ∀ i < d, 0 ≤ R i ∧ R i ≤ 1 ∧ (finite = false → R i < 1) :=
    fun i hi => ⟨(hr i).1, (hr i).2, hstrict i hi⟩
  have hmu := reward_mean_upper finite d U R C hcond hC
  have hv := reward_var_upper finite d U R C hcond
  exact h.trans (add_le_add hv (pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl (sub_le_sub_right hmu s)) 2))

/-- Directed first moment using only the explicit cap budget and a
deterministic outward square-root guard. -/
theorem actual_geom_positive_first_budget (finite : Bool) (d m U : ℕ) (z s t : ℝ)
    (R C : ℕ → ℝ) (hm : m ≤ U) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ R i ∧ R i ≤ 1)
    (hstrict : ∀ i < d, finite = false → R i < 1)
    (hR : ∀ i, rho (levelTilt i z) ≤ R i) (hC : ∀ i, 0 ≤ C i)
    (ht : 0 < t)
    (hguard : varUpper finite d U R C+(meanUpper finite d U R C-s)^2 ≤ t^2) :
    jointExpect d m m 0 z (fun l => max 0 (lagPay d C l-s)) ≤
      (t+meanUpper finite d U R C-s)/2 := by
  have hcond : ∀ i < d, 0 ≤ R i ∧ R i ≤ 1 ∧ (finite = false → R i < 1) :=
    fun i hi => ⟨(hr i).1, (hr i).2, hstrict i hi⟩
  exact actual_geom_positive_first d m U z s (meanUpper finite d U R C)
    (varUpper finite d U R C) t R C hm hz hr hR hC
    (reward_mean_upper finite d U R C hcond hC)
    (reward_var_upper finite d U R C hcond) ht hguard

end
#print axioms reward_mean_upper
#print axioms reward_var_upper
#print axioms actual_geom_positive_sq_budget
#print axioms actual_geom_positive_first_budget
end Swarm.BBFM7.SingleGeometricMoments
