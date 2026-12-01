import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

noncomputable section
namespace Swarm.BBFM7.FinePhase
open Set

def phase (z x : ℝ) : ℝ :=
  Real.arctan (z * Real.sin x / (1 + z * Real.cos x))

def prob (z : ℝ) : ℝ := z / (1 + z)
def variance (z : ℝ) : ℝ := z / (1 + z)^2
def skew (z : ℝ) : ℝ := z * (1-z) / (1+z)^3
def deficit (z x : ℝ) : ℝ := prob z * x - phase z x

private theorem endpoint_nonneg {f g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf : ∀ u ∈ Icc 0 x, HasDerivAt f (g u) u)
    (hg : ∀ u ∈ Icc 0 x, 0 ≤ g u) (h0 : 0 ≤ f 0) : 0 ≤ f x := by
  have hm : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun u hu => (hf u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hf u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hf u (interior_subset hu)).deriv]
      exact hg u (interior_subset hu)
  exact h0.trans (hm ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx)

private theorem cos_fourth {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x^2/2 + x^4/24 := by
  have h : 0 ≤ (fun u : ℝ => 1 - u^2/2 + u^4/24 - Real.cos u) x := by
    apply endpoint_nonneg (g := fun u => -u+u^3/6+Real.sin u) hx
    · intro u _
      have h₂ := ((hasDerivAt_id u).pow 2).div_const 2
      have h₄ := ((hasDerivAt_id u).pow 4).div_const 24
      have h₀ := ((h₂.const_sub 1).add h₄).sub (Real.hasDerivAt_cos u)
      apply h₀.congr_deriv
      simp only [id_eq]
      ring
    · intro u hu
      linarith [Real.sin_ge_sub_cube hu.1]
    · norm_num
  exact sub_nonneg.mp h

theorem phase_hasDerivAt {z x : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ Real.cos x) :
    HasDerivAt (phase z) (z*(z+Real.cos x)/(1+2*z*Real.cos x+z^2)) x := by
  have hD : 0 < 1+z*Real.cos x := by positivity
  have hA : 0 < 1+2*z*Real.cos x+z^2 := by positivity
  have hden : (1+z*Real.cos x)^2+(z*Real.sin x)^2 =
      1+2*z*Real.cos x+z^2 := by
    linear_combination z^2 * Real.sin_sq_add_cos_sq x
  have hnum : z*Real.cos x*(1+z*Real.cos x) -
      z*Real.sin x*(z*(-Real.sin x)) = z*(z+Real.cos x) := by
    linear_combination z^2 * Real.sin_sq_add_cos_sq x
  have hd := ((Real.hasDerivAt_cos x).const_mul z).const_add 1
  have hn := (Real.hasDerivAt_sin x).const_mul z
  have hh := (hn.div hd hD.ne').arctan
  unfold phase
  apply hh.congr_deriv
  change 1/(1+(z*Real.sin x/(1+z*Real.cos x))^2)*
      ((z*Real.cos x*(1+z*Real.cos x)-z*Real.sin x*(z*(-Real.sin x)))/
        (1+z*Real.cos x)^2) =
    z*(z+Real.cos x)/(1+2*z*Real.cos x+z^2)
  rw [hnum, ← hden]
  field_simp [hD.ne', show 1+(z*Real.sin x/(1+z*Real.cos x))^2 ≠ 0 by positivity,
    show (1+z*Real.cos x)^2+(z*Real.sin x)^2 ≠ 0 by
    rw [hden]; exact hA.ne']

theorem deficit_hasDerivAt {z x : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ Real.cos x) :
    HasDerivAt (deficit z)
      (skew z*(1-Real.cos x)/(1-2*variance z*(1-Real.cos x))) x := by
  have h1 : 0 < 1+z := by positivity
  have hA : 0 < 1+2*z*Real.cos x+z^2 := by positivity
  have he : 1-2*variance z*(1-Real.cos x) =
      (1+2*z*Real.cos x+z^2)/(1+z)^2 := by
    unfold variance
    field_simp [h1.ne']
    ring
  have hh := ((hasDerivAt_id x).const_mul (prob z)).sub (phase_hasDerivAt hz hc)
  unfold deficit
  apply hh.congr_deriv
  simp only [mul_one]
  rw [he]
  unfold skew prob
  field_simp [h1.ne', hA.ne']
  ring

theorem variance_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ variance z ∧ variance z ≤ 1/4 := by
  unfold variance
  have h : 0 < (1+z)^2 := by positivity
  constructor
  · positivity
  · apply (div_le_iff₀ h).2
    nlinarith [sq_nonneg (1-z)]

theorem skew_bounds {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ skew z ∧ skew z ≤ variance z := by
  have h : 0 < 1+z := by positivity
  have he : skew z = variance z * ((1-z)/(1+z)) := by
    unfold skew variance
    field_simp [h.ne']
  have hr0 : 0 ≤ (1-z)/(1+z) := div_nonneg (sub_nonneg.mpr hz1) h.le
  have hr1 : (1-z)/(1+z) ≤ 1 := (div_le_iff₀ h).2 (by linarith)
  rw [he]
  exact ⟨mul_nonneg (variance_bounds hz).1 hr0,
    by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1 (variance_bounds hz).1⟩

/-- Signed deficit bounds for the actual tilted Bernoulli factor. -/
theorem deficit_interval {z x : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/2) :
    skew z*(x^3/6-x^5/120) ≤ deficit z x ∧
      deficit z x ≤ skew z*x^3/(6*(1-variance z*x^2)) := by
  have hv := variance_bounds hz
  have hs := skew_bounds hz hz1
  have hx2 : x^2 ≤ 1/4 := by nlinarith
  have hvx : variance z*x^2 ≤ 1/16 := by
    calc
      variance z*x^2 ≤ (1/4)*x^2 := mul_le_mul_of_nonneg_right hv.2 (sq_nonneg _)
      _ ≤ 1/16 := by linarith
  have hB : 0 < 1-variance z*x^2 := by linarith
  have bounds : ∀ u ∈ Icc 0 x,
      0 ≤ Real.cos u ∧
      0 ≤ 1-Real.cos u ∧
      1-variance z*x^2 ≤ 1-2*variance z*(1-Real.cos u) ∧
      1-2*variance z*(1-Real.cos u) ≤ 1 := by
    intro u hu
    have hu2 : u^2 ≤ x^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (add_nonneg hx hu.1)]
    have hc := Real.one_sub_sq_div_two_le_cos (x := u)
    have hnc : 0 ≤ 1-Real.cos u := sub_nonneg.mpr (Real.cos_le_one u)
    have hq : 2*(1-Real.cos u) ≤ x^2 := by linarith
    refine ⟨by linarith, hnc, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hq hv.1]
    · nlinarith [mul_nonneg hv.1 hnc]
  constructor
  · have h : 0 ≤ (fun u => deficit z u-skew z*(u^3/6-u^5/120)) x := by
      apply endpoint_nonneg (g := fun u => skew z*(1-Real.cos u)/
        (1-2*variance z*(1-Real.cos u))-skew z*(u^2/2-u^4/24)) hx
      · intro u hu
        have h₃ := ((hasDerivAt_id u).pow 3).div_const 6
        have h₅ := ((hasDerivAt_id u).pow 5).div_const 120
        have hh := (deficit_hasDerivAt hz (bounds u hu).1).sub
          ((h₃.sub h₅).const_mul (skew z))
        apply hh.congr_deriv
        simp only [id_eq]
        ring
      · intro u hu
        obtain ⟨_, hnc, hlo, hhi⟩ := bounds u hu
        have hp : 0 < 1-2*variance z*(1-Real.cos u) := hB.trans_le hlo
        have hh : skew z*(1-Real.cos u) ≤
            skew z*(1-Real.cos u)/(1-2*variance z*(1-Real.cos u)) := by
          apply (le_div_iff₀ hp).2
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hhi (mul_nonneg hs.1 hnc)
        have hc := cos_fourth hu.1
        have hh2 := mul_le_mul_of_nonneg_left (show u^2/2-u^4/24 ≤
          1-Real.cos u by linarith) hs.1
        linarith
      · simp [deficit, phase]
    exact sub_nonneg.mp h
  · let C := skew z/(1-variance z*x^2)
    have hC : 0 ≤ C := div_nonneg hs.1 hB.le
    have h : 0 ≤ (fun u => C*u^3/6-deficit z u) x := by
      apply endpoint_nonneg (g := fun u => C*u^2/2-skew z*(1-Real.cos u)/
        (1-2*variance z*(1-Real.cos u))) hx
      · intro u hu
        have h₃ := (((hasDerivAt_id u).pow 3).const_mul C).div_const 6
        have hh := h₃.sub (deficit_hasDerivAt hz (bounds u hu).1)
        apply hh.congr_deriv
        simp only [id_eq]
        ring
      · intro u hu
        obtain ⟨_, _, hlo, _⟩ := bounds u hu
        have hp : 0 < 1-2*variance z*(1-Real.cos u) := hB.trans_le hlo
        have h1 : skew z*(1-Real.cos u) ≤ skew z*(u^2/2) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.one_sub_sq_div_two_le_cos (x := u)]) hs.1
        have h2 : skew z*(u^2/2) = (C*u^2/2)*(1-variance z*x^2) := by
          dsimp [C]
          field_simp [hB.ne']
        have h3 : (C*u^2/2)*(1-variance z*x^2) ≤
            (C*u^2/2)*(1-2*variance z*(1-Real.cos u)) :=
          mul_le_mul_of_nonneg_left hlo (by positivity)
        exact sub_nonneg.mpr ((div_le_iff₀ hp).2 (h1.trans (h2.le.trans h3)))
      · simp [deficit, phase]
    have he : C*x^3/6 = skew z*x^3/(6*(1-variance z*x^2)) := by
      dsimp [C]
      field_simp [hB.ne']
    rw [← he]
    exact sub_nonneg.mp h

theorem deficit_small {z x : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/2) :
    0 ≤ deficit z x ∧ deficit z x ≤ x^3/6 := by
  have h := deficit_interval hz hz1 hx hx1
  have hv := variance_bounds hz
  have hs := skew_bounds hz hz1
  have hx2 : x^2 ≤ 1/4 := by nlinarith
  have hvx : variance z*x^2 ≤ 1/16 := by
    calc
      variance z*x^2 ≤ (1/4)*x^2 := mul_le_mul_of_nonneg_right hv.2 (sq_nonneg _)
      _ ≤ 1/16 := by linarith
  have hpoly : 0 ≤ x^3/6-x^5/120 := by
    have hh := mul_nonneg (show 0 ≤ x^3 by positivity) (show 0 ≤ 20-x^2 by linarith)
    nlinarith
  refine ⟨(mul_nonneg hs.1 hpoly).trans h.1, h.2.trans ?_⟩
  apply (div_le_iff₀ (show 0 < 6*(1-variance z*x^2) by linarith)).2
  have hm := mul_le_mul_of_nonneg_right
    (show skew z ≤ 1-variance z*x^2 by linarith [hs.2, hv.2]) (show 0 ≤ x^3 by positivity)
  nlinarith

private theorem arctan_le {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have h : 0 ≤ (fun u => u-Real.arctan u) x := by
    apply endpoint_nonneg (g := fun u => 1-1/(1+u^2)) hx
    · intro u _
      exact (hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)
    · intro u _
      have hp : 0 < 1+u^2 := by positivity
      exact sub_nonneg.mpr ((div_le_iff₀ hp).2 (by nlinarith [sq_nonneg u]))
    · simp
  exact sub_nonneg.mp h

/-- Double-angle difference with its quadrant checked by the tangent-addition identity. -/
theorem phase_increment {z x : ℝ} (hz : 0 ≤ z) (hz1 : z < 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 3/2) :
    2*phase z x-phase (z^2) (2*x) =
      Real.arctan ((2*z*(1-z^2)*Real.sin x)/
        (1+z^4+2*z^2*Real.cos (2*x)+2*z*(1+z^2)*Real.cos x)) := by
  let s := Real.sin x
  let c := Real.cos x
  let A := z*s
  let B := 1+z*c
  let E := z^2*Real.sin (2*x)
  let F := 1+z^2*Real.cos (2*x)
  have hc : 0 ≤ c := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
  have hs : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_gt_three])
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 ≤ A := mul_nonneg hz hs
  have hAB : A < B := by
    have h := mul_le_mul_of_nonneg_left (Real.sin_le_one x) hz
    change z*s ≤ z*1 at h
    have hb : 0 ≤ z*c := mul_nonneg hz hc
    dsimp [A, B]
    linarith
  have hF : 0 < F := by
    have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2*x)) (sq_nonneg z)
    have hz2 : z^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hz1) (show 0 < 1+z by positivity)]
    dsimp [F]
    linarith
  have hE : 0 ≤ E := mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith) (by linarith [Real.pi_gt_three]))
  have hD : 0 < B^2-A^2 := by
    nlinarith [mul_pos (sub_pos.mpr hAB) (show 0 < B+A by linarith)]
  have ha0 : 0 ≤ A/B := div_nonneg hA hB.le
  have ha1 : A/B < 1 := (div_lt_iff₀ hB).2 (by simpa only [one_mul] using hAB)
  have hdouble : 2*(A/B)/(1-(A/B)^2) = 2*A*B/(B^2-A^2) := by
    have h : 0 < 1-(A/B)^2 := by nlinarith
    field_simp [hB.ne', hD.ne', h.ne']
  have hq : 0 ≤ 2*A*B/(B^2-A^2) := by positivity
  have he : 0 ≤ E/F := div_nonneg hE hF.le
  have hqE : (2*A*B/(B^2-A^2)) * -(E/F) < 1 := by
    have hh := mul_nonneg hq he
    linarith
  have hden : 0 < (B^2-A^2)*F+2*A*B*E := by positivity
  have hfrac : (2*A*B/(B^2-A^2)+ -(E/F))/(1-(2*A*B/(B^2-A^2))* -(E/F)) =
      (2*A*B*F-(B^2-A^2)*E)/((B^2-A^2)*F+2*A*B*E) := by
    have hp : 0 < 1-(2*A*B/(B^2-A^2))* -(E/F) := by linarith
    field_simp [hD.ne', hF.ne', hden.ne', hp.ne']
    ring
  have hnum : 2*A*B*F-(B^2-A^2)*E = 2*z*(1-z^2)*s := by
    dsimp [A, B, E, F, s, c]
    rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (2*Real.cos x*Real.sin x*z^4) * Real.sin_sq_add_cos_sq x
  have hden_eq : (B^2-A^2)*F+2*A*B*E =
      1+z^4+2*z^2*Real.cos (2*x)+2*z*(1+z^2)*c := by
    dsimp [A, B, E, F, s, c]
    rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (z^2*(2*(Real.cos x)^2*z^2+4*Real.cos x*z+z^2-1)) *
      Real.sin_sq_add_cos_sq x
  change 2*Real.arctan (A/B)-Real.arctan (E/F) = _
  rw [Real.two_mul_arctan (by linarith [ha0]) ha1, hdouble, sub_eq_add_neg,
    ← Real.arctan_neg, Real.arctan_add hqE, hfrac, hnum, hden_eq]

/-- The signed phase increment at the actual exponential tilt, without a numerical grid. -/
theorem increment_fine {t x : ℝ} (ht : 0 < t) (ht1 : t ≤ 1/4)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/2) :
    0 ≤ 2*phase (Real.exp (-t)) x-phase (Real.exp (-t)^2) (2*x) ∧
      2*phase (Real.exp (-t)) x-phase (Real.exp (-t)^2) (2*x) ≤ 2*t*x := by
  let z := Real.exp (-t)
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hzlo : 3/4 ≤ z := by
    have h := Real.add_one_le_exp (-t)
    linarith
  have hz2 : z^2 = Real.exp (-2*t) := by
    dsimp [z]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hgap : 1-z^2 ≤ 2*t := by
    rw [hz2]
    linarith [Real.add_one_le_exp (-2*t)]
  have hx2 : x^2 ≤ 1/4 := by nlinarith
  have hc : 7/8 ≤ Real.cos x := by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hc2 : 1/2 ≤ Real.cos (2*x) := by nlinarith [Real.one_sub_sq_div_two_le_cos (x := 2*x)]
  have hs : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_gt_three])
  let D := 1+z^4+2*z^2*Real.cos (2*x)+2*z*(1+z^2)*Real.cos x
  have hD : 2 ≤ D := by
    have h1 : (3/4 : ℝ)*(7/8) ≤ z*Real.cos x :=
      mul_le_mul hzlo hc (by norm_num) hz.le
    have h2 : 0 ≤ 2*z^2*Real.cos (2*x) := by positivity
    have h3 : 0 ≤ 2*z^3*Real.cos x := by positivity
    dsimp [D]
    nlinarith [pow_nonneg hz.le 4]
  have hgap0 : 0 ≤ 1-z^2 := by nlinarith
  have hN : 0 ≤ 2*z*(1-z^2)*Real.sin x := by positivity
  have hNhi : 2*z*(1-z^2)*Real.sin x ≤ 4*t*x := by
    calc
      2*z*(1-z^2)*Real.sin x ≤ 2*(1-z^2)*Real.sin x := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hz1.le)
          (mul_nonneg hgap0 hs)]
      _ ≤ 2*(2*t)*Real.sin x := by
        nlinarith [mul_le_mul_of_nonneg_right hgap hs]
      _ ≤ 4*t*x := by
        nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le hx) ht.le]
  have harg0 : 0 ≤ 2*z*(1-z^2)*Real.sin x/D := div_nonneg hN (by linarith)
  have harg : 2*z*(1-z^2)*Real.sin x/D ≤ 2*t*x := by
    apply (div_le_iff₀ (show 0 < D by linarith)).2
    have hscale : 4*t*x ≤ 2*t*x*D := by
      have hnn : 0 ≤ 2*t*x := by positivity
      have hmul := mul_le_mul_of_nonneg_left hD hnn
      nlinarith only [hmul]
    exact hNhi.trans hscale
  change 0 ≤ 2*phase z x-phase (z^2) (2*x) ∧
    2*phase z x-phase (z^2) (2*x) ≤ 2*t*x
  rw [phase_increment hz.le hz1 hx (by linarith)]
  exact ⟨Real.arctan_nonneg.mpr harg0, (arctan_le harg0).trans harg⟩

end Swarm.BBFM7.FinePhase
