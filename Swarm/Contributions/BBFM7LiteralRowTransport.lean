import Swarm.Contributions.BBFM7DirectedScalarReplay
import Swarm.Contributions.BBFM7OuterUnconditionalCurvature

/-! Soundness of the literal row formulas used by DirectedScalarReplay.
The endpoints are not assumed to enclose logistic probabilities or
signed Taylor costs: the enclosure is derived from the directed exp
primitive and algebra on the actual logistic functions. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.LiteralRowTransport

open ReferenceVariance
open RetainedFourier RetainedFourier.SignedError
open OuterReferenceMoments
open DirectedScalarReplay

noncomputable section

lemma rd (x : ℚ) : (down x:ℝ) ≤ (x:ℝ) := by
  exact_mod_cast down_le x

lemma ru (x : ℚ) : (x:ℝ) ≤ (up x:ℝ) := by
  exact_mod_cast le_up x

lemma down_nonneg' (x : ℚ) (hx : 0 ≤ x) : 0 ≤ down x := by
  unfold down
  have h : (0:ℤ) ≤ ⌊x*(grid:ℚ)⌋ :=
    Int.le_floor.mpr (by push_cast; positivity)
  exact div_nonneg (by exact_mod_cast h) (by unfold grid; positivity)

lemma expLo_nonneg (x : ℚ) : 0 ≤ (expBox x).1 := by
  unfold expBox expBoxR
  split
  · exact le_rfl
  · change 0 ≤ ((DirectedExp.expBounds grid x.num.toNat x.den 32).1:ℚ)/(grid:ℚ)
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

def plow (y : ℚ) : ℚ := down (y/(1+y))
def phigh (y : ℚ) : ℚ := up (y/(1+y))
def vlow (l : ℚ) : ℚ := down (l*(1-l))
def vhigh (h : ℚ) : ℚ := min (1/4) (up (min (1/2) h*(1-min (1/2) h)))

lemma prob_bounds_from_exp (t : ℝ) (l h : ℚ)
    (hl : 0 ≤ l) (hle : (l:ℝ) ≤ Real.exp (-t))
    (hge : Real.exp (-t) ≤ (h:ℝ)) :
    0 ≤ plow l ∧ (plow l:ℝ) ≤ p t ∧ p t ≤ (phigh h:ℝ) := by
  have hLR : (0:ℝ) ≤ l := by exact_mod_cast hl
  have hd : (0:ℝ) ≤ h := (Real.exp_pos _).le.trans hge
  have h1 := ActualSignedArc128.prob_mono' (l:ℝ) (Real.exp (-t)) hLR hle
  have h2 := ActualSignedArc128.prob_mono' (Real.exp (-t)) (h:ℝ) (Real.exp_pos _).le hge
  rw [probability_exp_neg] at h1 h2
  change (l:ℝ)/(1+(l:ℝ)) ≤ p t at h1
  change p t ≤ (h:ℝ)/(1+(h:ℝ)) at h2
  refine ⟨down_nonneg' _ (by positivity), ?_, ?_⟩
  · exact (rd _).trans (by push_cast; exact h1)
  · exact (show p t ≤ ((h/(1+h):ℚ):ℝ) by push_cast; exact h2).trans (ru _)

lemma variance_bounds_from_prob (t : ℝ) (l h : ℚ) (ht : 0 ≤ t)
    (hl : 0 ≤ l) (hle : (l:ℝ) ≤ p t) (hge : p t ≤ (h:ℝ)) :
    0 ≤ vlow l ∧ (vlow l:ℝ) ≤ v t ∧ v t ≤ (vhigh h:ℝ) ∧
      vhigh h ≤ 1/4 := by
  have hp0 := p_nonneg t
  have hp1 := p_le_half t ht
  have hlR : (0:ℝ) ≤ l := by exact_mod_cast hl
  have hlhalfR : (l:ℝ) ≤ ((1/2:ℚ):ℝ) := by
    rw [show ((1/2:ℚ):ℝ) = (1/2:ℝ) by norm_num]
    exact hle.trans hp1
  have hlhalf : l ≤ 1/2 := by exact_mod_cast hlhalfR
  have hl' : 0 ≤ vlow l := down_nonneg' _ (mul_nonneg hl (by linarith))
  have hv1 : (l:ℝ)*(1-(l:ℝ)) ≤ v t := by
    unfold v
    nlinarith only [mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ 1-p t-(l:ℝ) by linarith)]
  let u : ℝ := min (1/2) (h:ℝ)
  have hu : p t ≤ u := le_min hp1 hge
  have hu1 : u ≤ 1/2 := min_le_left _ _
  have hv2 : v t ≤ u*(1-u) := by
    unfold v
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 1-u-p t by linarith)]
  refine ⟨hl', (rd _).trans (by push_cast; exact hv1), ?_, min_le_left _ _⟩
  unfold vhigh
  push_cast [Rat.cast_min]
  apply le_min (v_le_quarter t)
  have hupper : v t ≤ (((min (1/2) h*(1-min (1/2) h)):ℚ):ℝ) := by
    push_cast [Rat.cast_min]
    exact hv2
  exact hupper.trans (ru _)

/-- The actual third signed Taylor coefficient, without the 1/6. -/
def c3 (t : ℝ) : ℝ := v t*(1-2*p t)
def c4 (t : ℝ) : ℝ := fourthCost (v t)

def K3 (t : ℝ) : ℝ := t^2*max (2*c3 t) (8*c3 (2*t))
def K4 (t : ℝ) : ℝ := t^3*max (2*c4 t) (16*c4 (2*t))
def KV (t : ℝ) : ℝ := 2*t*v t

lemma c3_nonneg' (t : ℝ) (ht : 0 ≤ t) : 0 ≤ c3 t :=
  mul_nonneg (v_nonneg t ht) (by linarith only [p_le_half t ht])

lemma c4_nonneg' (t : ℝ) : 0 ≤ c4 t := by
  unfold c4 fourthCost
  exact (show 0 ≤ 3*(v t)^2 by positivity).trans (le_max_right _ _)

lemma c3_le_v (t : ℝ) (ht : 0 ≤ t) : c3 t ≤ v t := by
  unfold c3
  nlinarith only [mul_nonneg (v_nonneg t ht) (p_nonneg t)]

lemma c4_le_v (t : ℝ) (ht : 0 ≤ t) : c4 t ≤ v t := by
  unfold c4 fourthCost
  apply max_le
  · nlinarith only [sq_nonneg (v t)]
  · nlinarith only [mul_nonneg (v_nonneg t ht)
        (show 0 ≤ 1-3*v t by linarith only [v_le_quarter t])]

lemma c3_bound (t l h : ℝ) (ht : 0 ≤ t)
    (hl : l ≤ p t) (hh : v t ≤ h) (hh1 : h ≤ 1/4) :
    c3 t ≤ min (h*(1-2*l)) (h*(1-2*h)) := by
  have hv := v_nonneg t ht
  have hh0 := hv.trans hh
  have hp := p_nonneg t
  have hp1 := p_le_half t ht
  have hvp : v t ≤ p t := by unfold v; nlinarith only [sq_nonneg (p t)]
  unfold c3
  apply le_min
  · exact mul_le_mul hh (by linarith only [hl]) (by linarith only [hp1]) hh0
  · calc
      _ ≤ v t*(1-2*v t) := mul_le_mul_of_nonneg_left (by linarith only [hvp]) hv
      _ ≤ _ := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hh)
          (show 0 ≤ 1-2*(h+v t) by linarith only [hh,hh1])]

lemma quad_vertex_bound (x l h : ℝ) (hl : l ≤ x) (hh : x ≤ h) :
    x*(1-3*x) ≤
      (max l (min h (1/6)))*(1-3*(max l (min h (1/6)))) := by
  by_cases h1 : h ≤ 1/6
  · rw [min_eq_left h1,max_eq_right (hl.trans hh)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 1-3*(h+x) by linarith)]
  · have h1' : (1/6:ℝ) ≤ h := le_of_not_ge h1
    rw [min_eq_right h1']
    by_cases h2 : (1/6:ℝ) ≤ l
    · rw [max_eq_left h2]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl)
        (show 0 ≤ 3*(l+x)-1 by linarith)]
    · rw [max_eq_right (le_of_not_ge h2)]
      nlinarith only [sq_nonneg (x-1/6)]

lemma c4_bound (t l h : ℝ) (ht : 0 ≤ t)
    (hl : l ≤ v t) (hh : v t ≤ h) :
    c4 t ≤ min h (max
      ((max l (min h (1/6)))*(1-3*(max l (min h (1/6)))))
      (3*h*h)) := by
  apply le_min ((c4_le_v t ht).trans hh)
  unfold c4 fourthCost
  apply max_le
  · exact (quad_vertex_bound _ _ _ hl hh).trans (le_max_left _ _)
  · have hp := pow_le_pow_left₀ (v_nonneg t ht) hh 2
    apply le_trans _ (le_max_right _ _)
    nlinarith only [hp]

lemma exp_double_neg (t : ℝ) : Real.exp (-(2*t)) = (Real.exp (-t))^2 := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

lemma prob_diff_formula (t : ℝ) :
    p t-p (2*t) =
      Real.exp (-t)*(1-Real.exp (-t))/
        ((1+Real.exp (-t))*(1+(Real.exp (-t))^2)) := by
  rw [← probability_exp_neg, ← probability_exp_neg, exp_double_neg]
  change Real.exp (-t)/(1+Real.exp (-t)) -
    (Real.exp (-t))^2/(1+(Real.exp (-t))^2) = _
  field_simp [show 1+Real.exp (-t) ≠ 0 by positivity,
    show 1+(Real.exp (-t))^2 ≠ 0 by positivity]
  ring

lemma prob_diff_box (t : ℝ) (l h : ℚ) (ht : 0 ≤ t)
    (hl : 0 ≤ l) (hle : (l:ℝ) ≤ Real.exp (-t))
    (hge : Real.exp (-t) ≤ (h:ℝ)) :
    p t-p (2*t) ≤ ((h*(1-l)/((1+l)*(1+l*l)):ℚ):ℝ) := by
  let y := Real.exp (-t)
  have hy : 0 < y := Real.exp_pos _
  have hy1 : y ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hl0 : (0:ℝ) ≤ l := by exact_mod_cast hl
  have hl1 : (l:ℝ) ≤ 1 := hle.trans hy1
  have hnum : y*(1-y) ≤ (h:ℝ)*(1-(l:ℝ)) :=
    mul_le_mul hge (by linarith only [hle]) (by linarith) (hy.le.trans hge)
  have hden : (1+(l:ℝ))*(1+(l:ℝ)^2) ≤ (1+y)*(1+y^2) :=
    mul_le_mul (by linarith only [hle])
      (by linarith only [pow_le_pow_left₀ hl0 hle 2]) (by positivity) (by positivity)
  rw [prob_diff_formula]
  push_cast
  change y*(1-y)/((1+y)*(1+y^2)) ≤
    (h:ℝ)*(1-(l:ℝ))/((1+(l:ℝ))*(1+(l:ℝ)*(l:ℝ)))
  rw [← pow_two (l:ℝ)]
  calc
    _ ≤ (h:ℝ)*(1-(l:ℝ))/((1+y)*(1+y^2)) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left
      (mul_nonneg (hy.le.trans hge) (by linarith)) (by positivity) hden

lemma rho_formula (t : ℝ) :
    SourcePathKernel.rho (Real.exp (-t)) = 1-2*v t := by
  rw [v_neg_formula]
  unfold SourcePathKernel.rho
  field_simp [show 1+Real.exp (-t) ≠ 0 by positivity]
  ring

/-- All the numerical fields required by the actual-source transport,
including the signed third/fourth weights and the excess ratio. -/
structure RowSound (r : Row) (t : ℝ) : Prop where
  tl_le : (r.tl:ℝ) ≤ t
  le_tu : t ≤ (r.tu:ℝ)
  pl_nonneg : 0 ≤ r.pl
  pl_le : (r.pl:ℝ) ≤ p t
  vl_nonneg : 0 ≤ r.vl
  vl_le : (r.vl:ℝ) ≤ v t
  le_vh : v t ≤ (r.vh:ℝ)
  v2l_nonneg : 0 ≤ r.v2l
  v2l_le : (r.v2l:ℝ) ≤ v (2*t)
  le_v2h : v (2*t) ≤ (r.v2h:ℝ)
  ac_le : 2*t*(p t-p (2*t)) ≤ (r.ac:ℝ)
  rho_le : SourcePathKernel.rho (Real.exp (-t)) ≤ (r.rho:ℝ)
  b3_le : K3 t ≤ (r.b3:ℝ)
  b4_le : K4 t ≤ (r.b4:ℝ)
  vd_le : t^2*max 0 (4*v (2*t)-2*v t) ≤ (r.vd:ℝ)

theorem row_sound (a b : ℚ) (u : ℝ) (j : ℕ)
    (ha : 0 ≤ a) (hau : (a:ℝ) ≤ u) (hub : u ≤ (b:ℝ)) :
    RowSound (row a b j) (u*(2:ℝ)^j/4096) := by
  let w : ℚ := (2:ℚ)^j/4096
  let tl := a*w
  let tu := b*w
  let t : ℝ := u*(2:ℝ)^j/4096
  let yl := (expBox tu).1
  let yh := (expBox tl).2
  let pl := plow yl
  let ph := phigh yh
  let p2l := plow (yl*yl)
  let p2h := phigh (yh*yh)
  let vl := vlow pl
  let vh := vhigh ph
  let v2l := vlow p2l
  let v2h := vhigh p2h
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hb : 0 ≤ b := by exact_mod_cast (show (0:ℝ) ≤ b by
    exact (show (0:ℝ) ≤ a by exact_mod_cast ha).trans (hau.trans hub))
  have htl0 : 0 ≤ tl := mul_nonneg ha hw
  have htu0 : 0 ≤ tu := mul_nonneg hb hw
  have htl : (tl:ℝ) ≤ t := by
    dsimp [tl,w,t]
    push_cast
    have h := mul_le_mul_of_nonneg_right hau (show 0≤(2:ℝ)^j/4096 by positivity)
    rw [mul_div_assoc]
    exact h
  have htu : t ≤ (tu:ℝ) := by
    dsimp [tu,w,t]
    push_cast
    have h := mul_le_mul_of_nonneg_right hub (show 0≤(2:ℝ)^j/4096 by positivity)
    rw [mul_div_assoc]
    exact h
  have ht : 0 ≤ t := (show (0:ℝ) ≤ tl by exact_mod_cast htl0).trans htl
  have hyl0 : 0 ≤ yl := expLo_nonneg tu
  have hyl : (yl:ℝ) ≤ Real.exp (-t) :=
    (expBox_sound tu htu0).1.trans (Real.exp_le_exp.mpr (neg_le_neg htu))
  have hyh : Real.exp (-t) ≤ (yh:ℝ) :=
    (Real.exp_le_exp.mpr (neg_le_neg htl)).trans (expBox_sound tl htl0).2
  have hpl := prob_bounds_from_exp t yl yh hyl0 hyl hyh
  have hpl2 := prob_bounds_from_exp (2*t) (yl*yl) (yh*yh)
    (mul_nonneg hyl0 hyl0) (by
      rw [exp_double_neg, pow_two]; push_cast
      exact mul_le_mul hyl hyl (by exact_mod_cast hyl0) (Real.exp_pos _).le)
    (by
      rw [exp_double_neg, pow_two]; push_cast
      exact mul_le_mul hyh hyh (Real.exp_pos _).le ((Real.exp_pos _).le.trans hyh))
  have hv := variance_bounds_from_prob t pl ph ht hpl.1 hpl.2.1 hpl.2.2
  have hv2 := variance_bounds_from_prob (2*t) p2l p2h (by positivity)
    hpl2.1 hpl2.2.1 hpl2.2.2
  have hvq : vh ≤ (1/4:ℚ) := hv.2.2.2
  have hv2q : v2h ≤ (1/4:ℚ) := hv2.2.2.2
  have hvR : (vh:ℝ) ≤ (1/4:ℝ) := by
    have h : (vh:ℝ) ≤ ((1/4:ℚ):ℝ) := by exact_mod_cast hvq
    simpa only [show ((1/4:ℚ):ℝ) = (1/4:ℝ) by norm_num] using h
  have hv2R : (v2h:ℝ) ≤ (1/4:ℝ) := by
    have h : (v2h:ℝ) ≤ ((1/4:ℚ):ℝ) := by exact_mod_cast hv2q
    simpa only [show ((1/4:ℚ):ℝ) = (1/4:ℝ) by norm_num] using h
  have hcv : c3 t ≤ min ((vh:ℝ)*(1-2*(pl:ℝ))) ((vh:ℝ)*(1-2*(vh:ℝ))) :=
    c3_bound t pl vh ht hpl.2.1 hv.2.2.1 hvR
  have hcv2 : c3 (2*t) ≤ min ((v2h:ℝ)*(1-2*(p2l:ℝ))) ((v2h:ℝ)*(1-2*(v2h:ℝ))) :=
    c3_bound (2*t) p2l v2h (by positivity) hpl2.2.1 hv2.2.2.1 hv2R
  have hfv := c4_bound t (vl:ℝ) (vh:ℝ) ht hv.2.1 hv.2.2.1
  have hfv2 := c4_bound (2*t) (v2l:ℝ) (v2h:ℝ) (by positivity) hv2.2.1 hv2.2.2.1
  have htuR : 0 ≤ (tu:ℝ) := ht.trans htu
  have hdrop0 : 0 ≤ p t-p (2*t) := sub_nonneg.mpr (p_antitone (by linarith))
  have hdrop1 : p t-p (2*t) ≤ (ph:ℝ)-(p2l:ℝ) := by
    linarith only [hpl.2.2,hpl2.2.1]
  have hdrop2 := prob_diff_box t yl yh ht hyl0 hyl hyh
  have hdrop3 : p t-p (2*t) ≤ (tu:ℝ)/4 := by
    have h := ReferenceVariance.logistic_double_drop t ht
    have h1 := mul_le_mul_of_nonneg_left (v_le_quarter t) ht
    linarith only [h,h1,htu]
  refine ⟨htl,htu,hpl.1,hpl.2.1,hv.1,hv.2.1,hv.2.2.1,
    hv2.1,hv2.2.1,hv2.2.2.1,?_,?_,?_,?_,?_⟩
  · change 2*t*(p t-p (2*t)) ≤
      (max 0 (up (2*tu*min (min (ph-p2l) (yh*(1-yl)/((1+yl)*(1+yl*yl)))) (tu/4))):ℚ)
    rw [Rat.cast_max]
    apply le_trans _ (le_max_right _ _)
    apply le_trans _ (ru _)
    push_cast [Rat.cast_min] at hdrop2 ⊢
    have hh := le_min (le_min hdrop1 hdrop2) hdrop3
    exact mul_le_mul (by linarith only [htu] : 2*t ≤ 2*(tu:ℝ)) hh hdrop0 (by positivity)
  · change SourcePathKernel.rho (Real.exp (-t)) ≤ (up (1-2*vl):ℝ)
    rw [rho_formula]
    apply le_trans _ (ru _)
    push_cast
    linarith only [hv.2.1]
  · change K3 t ≤ (up (tu^2*max (2*min (vh*(1-2*pl)) (vh*(1-2*vh)))
      (8*min (v2h*(1-2*p2l)) (v2h*(1-2*v2h)))):ℝ)
    apply le_trans _ (ru _)
    push_cast [Rat.cast_min,Rat.cast_max]
    unfold K3
    apply mul_le_mul (pow_le_pow_left₀ ht htu 2)
    · exact max_le_max (mul_le_mul_of_nonneg_left hcv (by norm_num))
        (mul_le_mul_of_nonneg_left hcv2 (by norm_num))
    · exact (mul_nonneg (by norm_num) (c3_nonneg' t ht)).trans (le_max_left _ _)
    · positivity
  · change K4 t ≤ (up (tu^3*max
      (2*min vh (max ((max vl (min vh (1/6)))*(1-3*(max vl (min vh (1/6)))))
        (3*vh*vh)))
      (16*min v2h (max ((max v2l (min v2h (1/6)))*(1-3*(max v2l (min v2h (1/6)))))
        (3*v2h*v2h)))):ℝ)
    apply le_trans _ (ru _)
    push_cast [Rat.cast_min,Rat.cast_max]
    unfold K4
    apply mul_le_mul (pow_le_pow_left₀ ht htu 3)
    · apply max_le_max
      · exact mul_le_mul_of_nonneg_left hfv (by norm_num)
      · exact mul_le_mul_of_nonneg_left hfv2 (by norm_num)
    · exact (mul_nonneg (by norm_num) (c4_nonneg' t)).trans (le_max_left _ _)
    · positivity
  · change t^2*max 0 (4*v (2*t)-2*v t) ≤
      (up (tu^2*max 0 (4*v2h-2*vl)):ℝ)
    apply le_trans _ (ru _)
    push_cast [Rat.cast_max]
    apply mul_le_mul (pow_le_pow_left₀ ht htu 2)
    · exact max_le_max le_rfl (by linarith only [hv2.2.2.1,hv.2.1])
    · exact le_max_left _ _
    · positivity

#print axioms row_sound

end
end Swarm.BBFM7.LiteralRowTransport
