import BBFM.Binary.Results
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.TiltedMixedCertificate

def mixedScore (a x y : ℝ) : ℝ := -x^2+4*a*x-2*a^2-y

/-- A concave quadratic is bounded below on an interval by its endpoint
bounds. This lets us keep the correlation between score and curvature. -/
lemma quadratic_box (c b d K l u x : ℝ) (hc : 0 ≤ c)
    (hl : l ≤ x) (hu : x ≤ u)
    (h1 : K ≤ -c*l^2+b*l+d) (h2 : K ≤ -c*u^2+b*u+d) :
    K ≤ -c*x^2+b*x+d := by
  by_cases he : l = u
  · have hx : x = l := by linarith
    rwa [hx]
  have hp : 0 < u-l := by
    have hle : l ≤ u := hl.trans hu
    exact sub_pos.mpr (lt_of_le_of_ne hle he)
  have hL := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h1)
  have hU := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h2)
  have hC := mul_nonneg (mul_nonneg (mul_nonneg hc hp.le) (sub_nonneg.mpr hl))
    (sub_nonneg.mpr hu)
  have hprod : 0 ≤ (u-l)*(-c*x^2+b*x+d-K) := by
    nlinarith only [hL,hU,hC]
  by_contra! hn
  have hn' := mul_neg_of_pos_of_neg hp (sub_neg.mpr hn)
  linarith only [hprod,hn']

/-- It suffices to certify the four corners of each score rectangle.
The second-coordinate upper bound stays attached to that same rectangle. -/
theorem mixed_box (K L U l u a x Y y : ℝ)
    (ha : L ≤ a ∧ a ≤ U) (hx : l ≤ x ∧ x ≤ u) (hy : y ≤ Y)
    (hLL : K ≤ mixedScore L l Y) (hLU : K ≤ mixedScore L u Y)
    (hUL : K ≤ mixedScore U l Y) (hUU : K ≤ mixedScore U u Y) :
    K ≤ mixedScore a x y := by
  have atL : K ≤ mixedScore L x Y := by
    unfold mixedScore at hLL hLU ⊢
    have h := quadratic_box 1 (4*L) (-2*L^2-Y) K l u x
      (by norm_num) hx.1 hx.2 (by linarith only [hLL]) (by linarith only [hLU])
    linarith only [h]
  have atU : K ≤ mixedScore U x Y := by
    unfold mixedScore at hUL hUU ⊢
    have h := quadratic_box 1 (4*U) (-2*U^2-Y) K l u x
      (by norm_num) hx.1 hx.2 (by linarith only [hUL]) (by linarith only [hUU])
    linarith only [h]
  unfold mixedScore at atL atU ⊢
  have h := quadratic_box 2 (4*x) (-x^2-Y) K L U a
    (by norm_num) ha.1 ha.2 (by nlinarith only [atL]) (by nlinarith only [atU])
  nlinarith only [h,hy]

/-- For each fixed competitor score, mixing the second sequence only
increases the mixed margin by the variance of its scores. -/
theorem mixedScore_mixture {α : Type*} (I : Finset α)
    (w x y : α → ℝ) (a K : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i = 1)
    (h : ∀ i ∈ I, K ≤ mixedScore a (x i) (y i)) :
    K ≤ mixedScore a (∑ i ∈ I, w i*x i) (∑ i ∈ I, w i*y i) := by
  let mu := ∑ i ∈ I, w i*x i
  have hv0 : 0 ≤ ∑ i ∈ I, w i*(x i-mu)^2 :=
    sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hvexp (i : α) : w i*(x i-mu)^2 =
      w i*(x i)^2 - 2*mu*(w i*x i)+mu^2*w i := by ring
  simp_rw [hvexp] at hv0
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hs,mul_one] at hv0
  change 0 ≤ (∑ i ∈ I, w i*(x i)^2)-2*mu*mu+mu^2 at hv0
  have hv : 0 ≤ (∑ i ∈ I, w i*(x i)^2)-mu^2 := by nlinarith only [hv0]
  have hh : (∑ i ∈ I, w i*K) ≤ ∑ i ∈ I, w i*mixedScore a (x i) (y i) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
  have hrex (i : α) : w i*mixedScore a (x i) (y i) =
      -(w i*(x i)^2)+4*a*(w i*x i)-2*a^2*w i-w i*y i := by
    unfold mixedScore
    ring
  simp_rw [hrex] at hh
  rw [← sum_mul,hs,one_mul,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,
    sum_neg_distrib,← mul_sum,← mul_sum,hs,mul_one] at hh
  change K ≤ -(∑ i ∈ I, w i*(x i)^2)+4*a*mu-2*a^2-
    (∑ i ∈ I, w i*y i) at hh
  change K ≤ mixedScore a mu (∑ i ∈ I, w i*y i)
  unfold mixedScore
  linarith only [hh,hv]

/-- Exact normalized mixed determinant after exponential untilting.
The tilt factor cancels, and the difference of second scores helps. -/
lemma detilt_grid_identity (H z a x A Y : ℝ) (hH : H ≠ 0) (hz : z ≠ 0) :
    H^2*(1-(z*(1+x/H+Y/(2*H^2)))*((1-x/H+Y/(2*H^2))/z)
      -2*(z*(1+a/H+A/(2*H^2))-z*(1+x/H+Y/(2*H^2)))*
        (((1-x/H+Y/(2*H^2))/z)-((1-a/H+A/(2*H^2))/z))) =
      mixedScore a x Y-Y^2/(4*H^2)+2*(A-Y)^2/(4*H^2) := by
  unfold mixedScore
  field_simp [hH,hz]
  <;> ring

/-- The certified continuous margin pays the finite-grid correction. -/
lemma strict_grid_payment (H a x A Y : ℝ) (hH : 1000 ≤ H)
    (hy : Y^2 ≤ 10000) (h : 1/100 ≤ mixedScore a x Y) :
    1/200 < mixedScore a x Y-Y^2/(4*H^2)+2*(A-Y)^2/(4*H^2) := by
  have hpos : 0 < 4*H^2 := by positivity
  have hsq : (1000:ℝ)^2 ≤ H^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ H+1000 by linarith)]
  have hd : Y^2/(4*H^2) ≤ 1/400 := by
    apply (div_le_iff₀ hpos).2
    linarith only [hsq,hy]
  have hg : 0 ≤ 2*(A-Y)^2/(4*H^2) := by positivity
  linarith only [h,hd,hg]

#print axioms quadratic_box
#print axioms mixed_box
#print axioms mixedScore_mixture
#print axioms detilt_grid_identity
#print axioms strict_grid_payment

end Swarm.BBFM7.TiltedMixedCertificate
