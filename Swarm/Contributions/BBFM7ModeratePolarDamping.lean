import Swarm.Contributions.BBFM7ModeratePolarSource

/-! Recover damping on the actual good event, while clipping the adverse
phase cost on its complement. All probability bounds are marginal
bounds for the actual dependent law; no independence is used. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModeratePolar
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath

noncomputable section

lemma layer_recover (M l : ℕ) (A B p b : ℝ) (hl : l ≤ M)
    (hp : 0 < p) (hg : p*(l:ℝ) ≤ b) :
    (M:ℝ)*min A B + max 0 (A-B)*max 0 ((M:ℝ)-b/p) ≤
      ((M-l:ℕ):ℝ)*A+(l:ℝ)*B := by
  have hL : (l:ℝ) ≤ (M:ℝ) := by exact_mod_cast hl
  have hbp : (l:ℝ) ≤ b/p := (le_div_iff₀ hp).2 (by simpa [mul_comm] using hg)
  rw [Nat.cast_sub hl]
  by_cases h : A ≤ B
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),zero_mul,add_zero]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) ((Nat.cast_nonneg l : (0:ℝ) ≤ l))]
  · have hBA : B ≤ A := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right hBA,max_eq_right (sub_nonneg.mpr hBA)]
    by_cases hcap : (M:ℝ) ≤ b/p
    · rw [max_eq_left (sub_nonpos.mpr hcap),mul_zero,add_zero]
      nlinarith [mul_nonneg (sub_nonneg.mpr hBA) (sub_nonneg.mpr hL)]
    · rw [max_eq_right (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hcap)))]
      nlinarith [mul_nonneg (sub_nonneg.mpr hBA) (sub_nonneg.mpr hbp)]

def originalCost (i : ℕ) (z theta : ℝ) : ℝ :=
  2*angularCost (probability (levelTilt i z)) ((2:ℝ)^i*theta)

def mergedCost (i : ℕ) (z theta : ℝ) : ℝ :=
  angularCost (probability ((levelTilt i z)^2)) (2*(2:ℝ)^i*theta)

def allAngular (d m : ℕ) (z theta : ℝ) : ℝ :=
  ∑ i ∈ range d, (levelRow i m:ℝ)*min (originalCost i z theta) (mergedCost i z theta)

def goodAngular (d m : ℕ) (z theta b : ℝ) (s : Finset ℕ) : ℝ :=
  ∑ i ∈ range d, ((levelRow i m:ℝ)*min (originalCost i z theta) (mergedCost i z theta) +
    if i ∈ s then max 0 (originalCost i z theta-mergedCost i z theta) *
      max 0 ((levelRow i m:ℝ)-b/prob (levelTilt i z)) else 0)

lemma literal_angular (d m : ℕ) (z theta : ℝ) (l : ℕ → ℕ) :
    angularList (actualBits d m z l) theta =
      ∑ i ∈ range d, (((levelRow i m-l i:ℕ):ℝ)*originalCost i z theta +
        (l i:ℝ)*mergedCost i z theta) := by
  unfold angularList
  rw [actual_bitSum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [originalCost,mergedCost,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma allAngular_le (d m : ℕ) (z theta : ℝ) (l : ℕ → ℕ)
    (hl : CapOK d m l) :
    allAngular d m z theta ≤ angularList (actualBits d m z l) theta := by
  rw [literal_angular]
  apply Finset.sum_le_sum
  intro i hi
  have h := group_linear (levelRow i m) (l i) (levelTilt i z) ((2:ℝ)^i*theta)
    (by simpa only [levelRow_div] using hl i (Finset.mem_range.mp hi))
  simpa only [originalCost,mergedCost,groupCost,mul_assoc] using h

lemma goodAngular_le (d m : ℕ) (z theta b : ℝ) (s : Finset ℕ) (l : ℕ → ℕ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hl : CapOK d m l)
    (hg : ∀ i ∈ s, prob (levelTilt i z)*(l i:ℝ) ≤ b) :
    goodAngular d m z theta b s ≤ angularList (actualBits d m z l) theta := by
  rw [literal_angular]
  apply Finset.sum_le_sum
  intro i hi
  have hc : l i ≤ levelRow i m := by
    simpa only [levelRow_div] using hl i (Finset.mem_range.mp hi)
  by_cases hs : i ∈ s
  · simp only [ite_eq_left hs]
    have hp : 0 < prob (levelTilt i z) := by
      unfold prob
      have h := (levelTilt_range i z hz hz1).1
      positivity
    exact layer_recover (levelRow i m) (l i) _ _ _ b hc hp (hg i hs)
  · simp only [ite_eq_right hs,add_zero]
    have h := group_linear (levelRow i m) (l i) (levelTilt i z) ((2:ℝ)^i*theta) hc
    simpa only [originalCost,mergedCost,groupCost,mul_assoc] using h

def badAt (z b : ℝ) (i : ℕ) (l : ℕ → ℕ) : ℝ :=
  if b < prob (levelTilt i z)*(l i:ℝ) then 1 else 0

def badEvent (z b : ℝ) (s : Finset ℕ) (l : ℕ → ℕ) : ℝ := by
  classical
  exact if ∃ i ∈ s, b < prob (levelTilt i z)*(l i:ℝ) then 1 else 0

lemma badAt_bound (d m i : ℕ) (z b : ℝ) (hi : i < d)
    (hz : 0 < z) (hz1 : z ≤ 1) :
    jointExpect d m m 0 z (badAt z b i) ≤ 3*Real.exp (-b/2) := by
  have hh : ∀ l, badAt z b i l ≤ Real.exp (-b/2) *
      Real.exp (prob (levelTilt i z)*(l i:ℝ)/2) := by
    intro l
    unfold badAt
    split_ifs with h
    · rw [←Real.exp_add]
      exact (Real.one_le_exp_iff).2 (by linarith)
    · positivity
  have h := joint_mono d m m 0 le_rfl z hz.le _ _ hh
  rw [joint_scale d m m 0 le_rfl z hz.le,
    joint_marginal d i m m 0 hi le_rfl z hz.le
      (fun x => Real.exp (prob (levelTilt i z)*(x:ℝ)/2))] at h
  exact h.trans (by
    have H := mul_le_mul_of_nonneg_left (actual_scaled_lag_mgf i m 0 z hz hz1)
      (Real.exp_pos (-b/2)).le
    linarith only [H])

/-- A union bound under the actual path law, including all dependence. -/
theorem badEvent_bound (d m : ℕ) (z b : ℝ) (s : Finset ℕ)
    (hs : s ⊆ range d) (hz : 0 < z) (hz1 : z ≤ 1) :
    jointExpect d m m 0 z (badEvent z b s) ≤
      (s.card:ℝ)*3*Real.exp (-b/2) := by
  classical
  have h : ∀ l, badEvent z b s l ≤ ∑ i ∈ s, badAt z b i l := by
    intro l
    unfold badEvent
    split_ifs with he
    · obtain ⟨i,hi,hh⟩ := he
      calc
        1 = badAt z b i l := by simp [badAt,hh]
        _ ≤ ∑ j ∈ s, badAt z b j l :=
          Finset.single_le_sum (f := fun j => badAt z b j l)
            (fun j _ => by unfold badAt; split_ifs <;> norm_num) hi
    · apply Finset.sum_nonneg
      intro i _
      unfold badAt
      split_ifs <;> norm_num
  calc
    _ ≤ jointExpect d m m 0 z (fun l => ∑ i ∈ s, badAt z b i l) :=
      joint_mono d m m 0 le_rfl z hz.le _ _ h
    _ = ∑ i ∈ s, jointExpect d m m 0 z (badAt z b i) :=
      joint_sum d m m 0 le_rfl z hz.le s _
    _ ≤ ∑ i ∈ s, (3:ℝ)*Real.exp (-b/2) :=
      Finset.sum_le_sum (fun i hi => badAt_bound d m i z b (Finset.mem_range.mp (hs hi)) hz hz1)
    _ = _ := by simp [mul_assoc]

/-- The exact adverse payment is damped at the recovered rate on the
good event. On its complement only its absolute range (two) is paid.
This removes any need for an L4 bound or conditional Gaussian. -/
theorem actual_clipped_damping (d m : ℕ) (z S theta b : ℝ) (s : Finset ℕ)
    (hs : s ⊆ range d) (hz : 0 < z) (hz1 : z ≤ 8/9) (ht : 0 ≤ theta) :
    jointExpect d m m 0 z (fun l => pathAmp d m z 1 theta l *
      min 2 (pathPayment d m z S theta l)) ≤
    Real.exp (-goodAngular d m z theta b s) *
      jointExpect d m m 0 z (pathPayment d m z S theta) +
      2*Real.exp (-allAngular d m z theta) * ((s.card:ℝ)*3*Real.exp (-b/2)) := by
  classical
  let A := Real.exp (-goodAngular d m z theta b s)
  let B := 2*Real.exp (-allAngular d m z theta)
  let P := pathPayment d m z S theta
  have h1 : ∀ l, CapOK d m l →
      pathAmp d m z 1 theta l * min 2 (P l) ≤ A*P l+B*badEvent z b s l := by
    intro l hl
    have hp : 0 ≤ P l := pathPayment_nonneg d m z S theta l hz.le hz1 ht
    have hc : 0 ≤ min 2 (P l) := le_min (by norm_num) hp
    have ha : 0 ≤ pathAmp d m z 1 theta l := ampList_nonneg _ _
    have hu : pathAmp d m z 1 theta l ≤
        Real.exp (-angularList (actualBits d m z l) theta) := ampList_upper _ _
    by_cases he : ∃ i ∈ s, b < prob (levelTilt i z)*(l i:ℝ)
    · have H := hu.trans (Real.exp_le_exp.mpr (neg_le_neg (allAngular_le d m z theta l hl)))
      have H' := mul_le_mul H (min_le_left (2:ℝ) (P l)) hc (Real.exp_pos _).le
      simp only [badEvent,ite_eq_left he,mul_one]
      have H'' : 0 ≤ A*P l := mul_nonneg (Real.exp_pos _).le hp
      dsimp [B]
      linarith only [H',H'']
    · have hg : ∀ i ∈ s, prob (levelTilt i z)*(l i:ℝ) ≤ b :=
        fun i hi => le_of_not_gt (fun h => he ⟨i,hi,h⟩)
      have H := hu.trans (Real.exp_le_exp.mpr
        (neg_le_neg (goodAngular_le d m z theta b s l hz (by linarith) hl hg)))
      simp only [badEvent,ite_eq_right he,mul_zero,add_zero]
      exact mul_le_mul H (min_le_right (2:ℝ) (P l)) hc (Real.exp_pos _).le
  have hh := joint_mono_cap d m m 0 le_rfl z hz.le _ _ h1
  rw [AggregateLoss.joint_add d m m 0 le_rfl z hz.le,
    joint_scale d m m 0 le_rfl z hz.le,joint_scale d m m 0 le_rfl z hz.le] at hh
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (Real.exp_pos _).le
  exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (badEvent_bound d m z b s hs hz (by linarith)) hB) _)

end
#print axioms badEvent_bound
#print axioms actual_clipped_damping
end Swarm.BBFM7.ModeratePolar
