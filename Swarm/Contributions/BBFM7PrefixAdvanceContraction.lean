import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! A local contraction for the leading prefix odds. Unlike a bound on
the product of adjacent differences alone, this controls a SINGLE
advance using the previously available mixed-slope and LC inequalities.
The curvature is measured in the full lower source, not only its last
binomial block. See the accompanying research note for the source proof
of the small-curvature regime and the remaining transport obstruction. -/

namespace Swarm.BBFM7.PrefixAdvanceContraction

/-- The full mixture has strictly more curvature than the amount needed
to pay for its leading prefix. Variables are normalized by their central
coefficients. -/
theorem mixture_margin (l r s t w : ℝ)
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hA : l*r ≤ 1) (_hB : s*t ≤ 1)
    (hmix : 2*(l-s)*(t-r) ≤ 1-s*t) :
    (1-w)*(1-w/2)*(1-s*t) ≤
      1-(w*l+(1-w)*s)*(w*r+(1-w)*t) := by
  have h₁ := mul_nonneg hw (sub_nonneg.mpr hA)
  have h₂ := mul_le_mul_of_nonneg_left hmix
    (mul_nonneg hw (sub_nonneg.mpr hw1))
  nlinarith only [h₁,h₂]

/-- A signed mixed budget at one index plus ordinary LC of A controls
a single forward odds discrepancy whenever A grows at least as fast
as B. Reflection deals with the opposite orientation. -/
theorem one_step_odds (l r s t g : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hrt : t ≤ r)
    (hA : l*r ≤ 1)
    (hmix : 2*(l-s)*(t-r) ≤ 1-s*t)
    (hgeq : g*s*t=1-s*t) :
    2*(r-t)^2 ≤ g*t*(r+2*(r-t)) := by
  have h₁ := mul_le_mul_of_nonneg_right hmix hr.le
  have h₂ := mul_nonneg (sub_nonneg.mpr hrt) (sub_nonneg.mpr hA)
  have h₃ : 2*s*(r-t)^2 ≤ (1-s*t)*(r+2*(r-t)) := by
    nlinarith only [h₁,h₂]
  have h₄ := congrArg (fun x : ℝ => x*(r+2*(r-t))) hgeq
  have h₅ : s*(2*(r-t)^2) ≤ s*(g*t*(r+2*(r-t))) := by
    nlinarith only [h₃,h₄]
  exact le_of_mul_le_mul_left h₅ hs

/-- Quantitative single-advance contraction. If w=A/(A+B) at the
chosen endpoint, qprev and qnext are the normalized adjacent values
of A+B. After dividing by the positive denominators, the conclusion is
2*((w_next-w)^2/(w_next*w)) <= (1-w/4)*gamma_(A+B).
The opposite sign of the odds change uses the reflected triple at
the other endpoint. -/
theorem leading_prefix_contract (l r s t w g : ℝ)
    (hl : 0 < l) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hA : l*r ≤ 1) (hB : s*t ≤ 1)
    (hmix : 2*(l-s)*(t-r) ≤ 1-s*t)
    (hrt : t ≤ r) (hg : 0 ≤ g)
    (hgeq : g*s*t=1-s*t) (hsmall : 1024*g ≤ w^2) :
    2*(r-t)^2*(1-w)^2*(w*l+(1-w)*s) ≤
      (1-w/4)*r*(1-(w*l+(1-w)*s)*(w*r+(1-w)*t)) := by
  let a := w*l+(1-w)*s
  let b := w*r+(1-w)*t
  let d := 1-a*b
  have hw' : 0 ≤ 1-w := sub_nonneg.mpr hw1
  have ha : 0 ≤ a := add_nonneg (mul_nonneg hw hl.le) (mul_nonneg hw' hs.le)
  have hraw := one_step_odds l r s t g hr hs hrt hA hmix hgeq
  have hbound : g*t*(r+2*(r-t)) ≤ 3*g*r^2 := by
    have h₁ := mul_le_mul_of_nonneg_left
      (show r+2*(r-t) ≤ 3*r by linarith [ht.le]) (mul_nonneg hg ht.le)
    have h₂ := mul_le_mul_of_nonneg_left hrt
      (mul_nonneg (show 0 ≤ 3*g by linarith) hr.le)
    nlinarith only [h₁,h₂]
  have h₄ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg r)
  have h16 : 16*(r-t) ≤ w*r := by
    by_contra! hbad
    have hpos : 0 < 16*(r-t)+w*r := by
      linarith [mul_nonneg hw hr.le]
    have hh := mul_pos (sub_pos.mpr hbad) hpos
    nlinarith only [hraw,hbound,h₄,hh,sq_nonneg (w*r)]
  have henergy : 2*(r-t)^2 ≤ g*r*t*(1+w/8) := by
    have hh := mul_le_mul_of_nonneg_left
      (show r+2*(r-t) ≤ r*(1+w/8) by nlinarith only [h16])
      (mul_nonneg hg ht.le)
    nlinarith only [hraw,hh]
  have hprev : t*a ≤ 1 := by
    have hlt : l*t ≤ 1 := (mul_le_mul_of_nonneg_left hrt hl.le).trans hA
    have h₁ := mul_le_mul_of_nonneg_left hlt hw
    have h₂ := mul_le_mul_of_nonneg_left hB hw'
    dsimp [a]
    nlinarith only [h₁,h₂]
  have hgpay : g*t*a ≤ (1+g)*(1-s*t) := by
    have hh := mul_le_mul_of_nonneg_left hprev hg
    nlinarith only [hh,hgeq]
  have hcoef : (1+g)*(1+w/8) ≤ 1+w/4 := by
    have hw2 := mul_nonneg hw hw'
    have hgw : 1024*g ≤ w := by nlinarith only [hsmall,hw2]
    have hh := mul_le_mul_of_nonneg_right hgw
      (show 0 ≤ 1+w/8 by linarith)
    nlinarith only [hh,hw2]
  have hcontract : (1-w)*(1+w/4) ≤ (1-w/4)*(1-w/2) := by
    nlinarith only [sq_nonneg w]
  have hmargin : (1-w)*(1-w/2)*(1-s*t) ≤ d :=
    mixture_margin l r s t w hw hw1 hA hB hmix
  have hwb : 0 ≤ 1+w/8 := by linarith
  have hwd : 0 ≤ 1-w/4 := by linarith
  have hdb : 0 ≤ 1-s*t := sub_nonneg.mpr hB
  change 2*(r-t)^2*(1-w)^2*a ≤ (1-w/4)*r*d
  calc
    _ ≤ (g*r*t*(1+w/8))*((1-w)^2*a) := by
      have hh := mul_le_mul_of_nonneg_right henergy (mul_nonneg (sq_nonneg (1-w)) ha)
      nlinarith only [hh]
    _ = (g*t*a)*(r*(1+w/8)*(1-w)^2) := by ring
    _ ≤ ((1+g)*(1-s*t))*(r*(1+w/8)*(1-w)^2) :=
      mul_le_mul_of_nonneg_right hgpay
        (mul_nonneg (mul_nonneg hr.le hwb) (sq_nonneg (1-w)))
    _ = ((1+g)*(1+w/8))*(r*(1-w)^2*(1-s*t)) := by ring
    _ ≤ (1+w/4)*(r*(1-w)^2*(1-s*t)) :=
      mul_le_mul_of_nonneg_right hcoef
        (mul_nonneg (mul_nonneg hr.le (sq_nonneg (1-w))) hdb)
    _ = ((1-w)*(1+w/4))*(r*(1-w)*(1-s*t)) := by ring
    _ ≤ ((1-w/4)*(1-w/2))*(r*(1-w)*(1-s*t)) :=
      mul_le_mul_of_nonneg_right hcontract (mul_nonneg (mul_nonneg hr.le hw') hdb)
    _ = (1-w/4)*r*((1-w)*(1-w/2)*(1-s*t)) := by ring
    _ ≤ (1-w/4)*r*d := mul_le_mul_of_nonneg_left hmargin (mul_nonneg hwd hr.le)

/-- In the even-even source case the second-to-last lower block
is at least 99/200 times the last one. Combining their distinct
two- and four-mask masses gives the improved 4/5 coefficient. -/
theorem paired_mass_upgrade (x y : ℝ) (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (99/200 : ℝ)*x ≤ y) :
    (4/5 : ℝ)*(x+y) ≤ (29601/40000 : ℝ)*x
      +(1474159401/1600000000 : ℝ)*y := by
  nlinarith only [_hx,hy,h]

theorem improved_mass_recurrence (s u : ℝ) (h : s ≤ 1+(5/4 : ℝ)*u) :
    s+4 ≤ (5/4 : ℝ)*(u+4) := by linarith

#print axioms leading_prefix_contract
#print axioms paired_mass_upgrade

end Swarm.BBFM7.PrefixAdvanceContraction
