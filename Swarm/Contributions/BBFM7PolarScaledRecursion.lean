import Swarm.Contributions.BBFM7WeightedQuadraticRecursion

/-! Scaling removes the vanishing-tilt denominators from the actual
finite two-moment recurrence. The same rational invariant applies at
every dyadic depth, including beyond the last explicit scalar cell. -/

namespace Swarm.BBFM7.WeightedQuadraticRecursion

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss

noncomputable section
set_option maxHeartbeats 2000000

def polarQ (z : ℝ) : ℝ := 1/(1-prob z*(1-prob z)/16)

def scaledFirst (z q : ℝ) (i : ℕ) : ℝ :=
  prob (levelTilt i z)*firstBudget z q i

def scaledSecond (z q : ℝ) (i : ℕ) : ℝ :=
  (prob (levelTilt i z))^2*secondBudget z q i

lemma prob_le_fourth (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1/3) :
    prob z ≤ 1/4 := by
  unfold prob
  apply (div_le_iff₀ (show 0 < 1+z by positivity)).2
  linarith

lemma prob_le_tenth (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1/9) :
    prob z ≤ 1/10 := by
  unfold prob
  apply (div_le_iff₀ (show 0 < 1+z by positivity)).2
  linarith

lemma tilt_third (i : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1/3) :
    0 < levelTilt i z ∧ levelTilt i z ≤ 1/3 := by
  induction i with
  | zero => exact ⟨hz,hz1⟩
  | succ i ih =>
    rw [levelTilt_step]
    exact ⟨sq_pos_of_pos ih.1,by
      nlinarith only [ih.2,mul_nonneg ih.1.le (sub_nonneg.mpr ih.2)]⟩

lemma child_ratio (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1/3) :
    0 ≤ prob (z^2)/(2*prob z) ∧ prob (z^2)/(2*prob z) ≤ 1/5 := by
  have hp := prob_pos z hz
  have hc := prob_pos (z^2) (sq_pos_of_pos hz)
  have he : prob (z^2)/(2*prob z) = z*(1+z)/(2*(1+z^2)) := by
    unfold prob
    field_simp [hz.ne',show 1+z ≠ 0 by positivity,show 1+z^2 ≠ 0 by positivity]
  constructor
  · exact div_nonneg hc.le (by positivity)
  · rw [he]
    apply (div_le_iff₀ (show 0 < 2*(1+z^2) by positivity)).2
    nlinarith only [hz1,mul_nonneg (sub_nonneg.mpr hz1)
      (show 0 ≤ 1/3+z by positivity)]

lemma scaled_excess (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1/9) :
    0 ≤ prob z*geomFirst (rho z) ∧
    prob z*geomFirst (rho z) ≤ 5/9 ∧
    0 ≤ (prob z)^2*geomSecond (rho z) ∧
    (prob z)^2*geomSecond (rho z) ≤ 50/81 := by
  let p := prob z
  let r := rho z
  have hp : 0 < p := prob_pos z hz
  have hp1 : p ≤ 1/10 := prob_le_tenth z hz hz1
  have hpn : 0 < 1-p := by linarith
  have hr0 : 0 ≤ r := rho_nonneg z
  have hr1 : r < 1 := rho_lt_one z hz
  have hid : 1-r = 2*p*(1-p) := by
    have h := rho_prob z hz
    change r = 1-2*p*(1-p) at h
    linarith only [h]
  have h1 : p*geomFirst r = r/(2*(1-p)) := by
    unfold geomFirst
    rw [hid]
    field_simp [hp.ne',hpn.ne']
  have h2 : p^2*geomSecond r = r*(1+r)/(4*(1-p)^2) := by
    unfold geomSecond
    rw [hid]
    field_simp [hp.ne',hpn.ne']
    ring
  change 0 ≤ p*geomFirst r ∧ p*geomFirst r ≤ 5/9 ∧
    0 ≤ p^2*geomSecond r ∧ p^2*geomSecond r ≤ 50/81
  rw [h1,h2]
  refine ⟨by positivity,?_,by positivity,?_⟩
  · apply (div_le_iff₀ (show 0 < 2*(1-p) by positivity)).2
    linarith only [hr1,hp1]
  · apply (div_le_iff₀ (show 0 < 4*(1-p)^2 by positivity)).2
    have hrr := mul_le_mul hr1.le (show 1+r ≤ 2 by linarith)
      (show 0 ≤ 1+r by positivity) (by norm_num : (0:ℝ) ≤ 1)
    have hs := mul_nonneg (show 0 ≤ 1-p-9/10 by linarith)
      (show 0 ≤ 1-p+9/10 by linarith)
    nlinarith only [hrr,hs]

/-- At the actual polar cutoff q, the reweighted root is normalizable
and its scaled moments are already at most one. -/
theorem polar_root (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1/3) :
    0 ≤ polarQ z ∧ rho z*polarQ z < 1 ∧
      0 ≤ scaledFirst z (polarQ z) 0 ∧ scaledFirst z (polarQ z) 0 ≤ 1 ∧
      0 ≤ scaledSecond z (polarQ z) 0 ∧ scaledSecond z (polarQ z) 0 ≤ 1 := by
  let p := prob z
  let r := rho z
  let v := p*(1-p)
  let D := 1-v/16
  let q := polarQ z
  have hp : 0 < p := prob_pos z hz
  have hp1 : p ≤ 1/4 := prob_le_fourth z hz hz1
  have hpn : 0 < 1-p := by linarith
  have hv : 0 < v := mul_pos hp hpn
  have hv1 : v ≤ 1/4 := by dsimp [v]; nlinarith only [sq_nonneg (p-1/2)]
  have hD : 0 < D := by dsimp [D]; linarith
  have hD1 : D ≤ 1 := by dsimp [D]; linarith
  have hr0 : 0 ≤ r := rho_nonneg z
  have hr1 : r < 1 := rho_lt_one z hz
  have hr : r = 1-2*v := by
    dsimp [r,v,p]
    rw [rho_prob z hz]
    ring
  have hq : q = 1/D := rfl
  have hR : r*q < 1 := by
    rw [hq,mul_one_div]
    apply (div_lt_iff₀ hD).2
    dsimp [D]
    linarith only [hr,hv]
  have hdiff : D-r = (31/16)*p*(1-p) := by
    dsimp [D,v] at *
    linarith only [hr]
  have hdiffp : 0 < D-r := by rw [hdiff]; positivity
  have hRden : 1-r*q = (D-r)/D := by
    rw [hq]
    field_simp [hD.ne']
  have h1 : p*geomFirst (r*q) = r/((31/16)*(1-p)) := by
    unfold geomFirst
    rw [hRden,hdiff,hq]
    field_simp [hD.ne',hp.ne',hpn.ne']
  have h2 : p^2*geomSecond (r*q) = r*(D+r)/((31/16)^2*(1-p)^2) := by
    unfold geomSecond
    rw [hRden,hdiff,hq]
    field_simp [hD.ne',hp.ne',hpn.ne']
  change 0 ≤ q ∧ r*q < 1 ∧ 0 ≤ p*geomFirst (r*q) ∧
    p*geomFirst (r*q) ≤ 1 ∧ 0 ≤ p^2*geomSecond (r*q) ∧
    p^2*geomSecond (r*q) ≤ 1
  rw [h1,h2]
  refine ⟨by rw [hq]; positivity,hR,by positivity,?_,by positivity,?_⟩
  · apply (div_le_iff₀ (show 0 < (31/16)*(1-p) by positivity)).2
    linarith only [hp1,hr1]
  · apply (div_le_iff₀ (show 0 < (31/16)^2*(1-p)^2 by positivity)).2
    have hn := mul_le_mul hr1.le (show D+r ≤ 2 by linarith)
      (show 0 ≤ D+r by positivity) (by norm_num : (0:ℝ) ≤ 1)
    have hs := mul_nonneg (show 0 ≤ 1-p-3/4 by linarith)
      (show 0 ≤ 1-p+3/4 by linarith)
    nlinarith only [hn,hs]

lemma scaled_recursion (i : ℕ) (z q : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    let p := prob ((levelTilt i z)^2)
    let t := p/(2*prob (levelTilt i z))
    let e := p*geomFirst (rho ((levelTilt i z)^2))
    let E := p^2*geomSecond (rho ((levelTilt i z)^2))
    scaledFirst z q (i+1) = t*scaledFirst z q i+(p/2+e) ∧
    scaledSecond z q (i+1) =
      t^2*scaledSecond z q i+2*t*(p/2+e)*scaledFirst z q i+
        (p^2/4+p*e+E) := by
  have hp := prob_pos (levelTilt i z) (levelTilt_range i z hz hz1).1
  dsimp only
  simp only [scaledFirst,scaledSecond,firstBudget,secondBudget,levelTilt_step]
  constructor <;> field_simp [hp.ne'] <;> ring

/-- The exact polar root-weighted scaled budgets are bounded by one at
every dyadic depth, without any finite-depth truncation. -/
theorem all_scaled_budgets (i : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1/3) :
    0 ≤ scaledFirst z (polarQ z) i ∧ scaledFirst z (polarQ z) i ≤ 1 ∧
    0 ≤ scaledSecond z (polarQ z) i ∧ scaledSecond z (polarQ z) i ≤ 1 := by
  induction i with
  | zero => exact (polar_root z hz hz1).2.2
  | succ i ih =>
    let x := levelTilt i z
    let p := prob (x^2)
    let t := p/(2*prob x)
    let e := p*geomFirst (rho (x^2))
    let E := p^2*geomSecond (rho (x^2))
    have hx : 0 < x ∧ x ≤ 1/3 := tilt_third i z hz hz1
    have hx2 : x^2 ≤ 1/9 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2)
        (show 0 ≤ 1/3+x by linarith only [hx.1])]
    have hp : 0 ≤ p := (prob_pos _ (sq_pos_of_pos hx.1)).le
    have hp1 : p ≤ 1/10 := prob_le_tenth _ (sq_pos_of_pos hx.1) hx2
    have ht : 0 ≤ t ∧ t ≤ 1/5 := child_ratio x hx.1 hx.2
    have he : 0 ≤ e ∧ e ≤ 5/9 ∧ 0 ≤ E ∧ E ≤ 50/81 :=
      scaled_excess (x^2) (sq_pos_of_pos hx.1) hx2
    have hrec := scaled_recursion i z (polarQ z) hz (by linarith)
    change scaledFirst z (polarQ z) (i+1) =
        t*scaledFirst z (polarQ z) i+(p/2+e) ∧
      scaledSecond z (polarQ z) (i+1) =
        t^2*scaledSecond z (polarQ z) i+
          2*t*(p/2+e)*scaledFirst z (polarQ z) i+(p^2/4+p*e+E) at hrec
    have h := scaled_step_invariant _ _ p t e E ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
      hp hp1 ht.1 ht.2 he.1 he.2.1 he.2.2.1 he.2.2.2
    have hAn := ih.1
    have hBn := ih.2.2.1
    have htn := ht.1
    have hen := he.1
    have hEn := he.2.2.1
    rw [hrec.1,hrec.2]
    exact ⟨by positivity,h.1,by positivity,h.2⟩

/-- Actual-law endpoint used in the polar large-tilt budget: both
scaled moments are bounded by their actual root mass, not by a
hypothetical independent geometric law. -/
theorem actual_polar_scaled_moments (d i m : ℕ) (hi : i < d) (z : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1/3) :
    jointExpect d m m 0 z (fun l => polarQ z^(l 0)*
        (prob (levelTilt i z)*(l i:ℝ))) ≤
      jointExpect d m m 0 z (fun l => polarQ z^(l 0)) ∧
    jointExpect d m m 0 z (fun l => polarQ z^(l 0)*
        (prob (levelTilt i z)*(l i:ℝ))^2) ≤
      jointExpect d m m 0 z (fun l => polarQ z^(l 0)) := by
  let q := polarQ z
  let p := prob (levelTilt i z)
  let S := jointExpect d m m 0 z (fun l => q^(l 0))
  have hr := polar_root z hz hz1
  have hp : 0 < p := prob_pos _ (tilt_third i z hz hz1).1
  have h := actual_joint_root_weighted_moments d i m hi z q hz (by linarith)
    hr.1 hr.2.1
  change jointExpect d m m 0 z (fun l => q^(l 0)*(l i:ℝ)) ≤
      firstBudget z q i*S ∧
    jointExpect d m m 0 z (fun l => q^(l 0)*(l i:ℝ)^2) ≤ secondBudget z q i*S at h
  have hS : 0 ≤ S := OuterDependentMoments.joint_nonneg_all d m m 0 le_rfl z hz.le _
    (fun l => pow_nonneg hr.1 _)
  have hb := all_scaled_budgets i z hz hz1
  change _ ∧ p*firstBudget z q i ≤ 1 ∧ _ ∧ p^2*secondBudget z q i ≤ 1 at hb
  constructor
  · change jointExpect d m m 0 z (fun l => q^(l 0)*(p*(l i:ℝ))) ≤ S
    have he : (fun l : ℕ → ℕ => q^(l 0)*(p*(l i:ℝ))) =
        (fun l => p*(q^(l 0)*(l i:ℝ))) := by funext l; ring
    rw [he,joint_scale d m m 0 le_rfl z hz.le]
    have hmul := mul_le_mul_of_nonneg_left h.1 hp.le
    nlinarith only [hmul,mul_le_mul_of_nonneg_right hb.2.1 hS]
  · change jointExpect d m m 0 z (fun l => q^(l 0)*(p*(l i:ℝ))^2) ≤ S
    have he : (fun l : ℕ → ℕ => q^(l 0)*(p*(l i:ℝ))^2) =
        (fun l => p^2*(q^(l 0)*(l i:ℝ)^2)) := by funext l; ring
    rw [he,joint_scale d m m 0 le_rfl z hz.le]
    have hmul := mul_le_mul_of_nonneg_left h.2 (sq_nonneg p)
    nlinarith only [hmul,mul_le_mul_of_nonneg_right hb.2.2.2 hS]

#print axioms all_scaled_budgets
#print axioms actual_polar_scaled_moments

end

end Swarm.BBFM7.WeightedQuadraticRecursion
