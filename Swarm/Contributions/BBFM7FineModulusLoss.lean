import BBFM.Binary.Results
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Direct rational small-angle bounds for the literal modulus-reweighted
transition and the log-amplitude loss in #160. No square-root evaluation,
logarithm evaluation, or subtraction of two separately enclosed logarithms
is needed for these two one-sided budgets. -/

namespace Swarm.BBFM7.FineModulusLoss

noncomputable def variance (z : ℝ) : ℝ := z / (1+z)^2

private theorem variance_mono {l z : ℝ} (hl : 0 ≤ l) (hlz : l ≤ z)
    (hz1 : z ≤ 1) : variance l ≤ variance z := by
  have hz := hl.trans hlz
  have hl1 := hlz.trans hz1
  have hp : l*z ≤ 1 := by
    have h := mul_le_mul hl1 hz1 hz (by norm_num : (0:ℝ) ≤ 1)
    simpa using h
  have h := mul_nonneg (sub_nonneg.mpr hlz) (sub_nonneg.mpr hp)
  unfold variance
  apply (div_le_div_iff₀ (by positivity : 0 < (1+l)^2)
    (by positivity : 0 < (1+z)^2)).2
  nlinarith only [h]

private theorem variance_upper {z : ℝ} (hz : 0 ≤ z) :
    variance z ≤ 1/4 := by
  unfold variance
  apply (div_le_iff₀ (by positivity : 0 < (1+z)^2)).2
  nlinarith only [sq_nonneg (1-z)]

private theorem variance_relation {z : ℝ} (hz : 0 ≤ z) :
    (1-2*variance z)^2 * variance (z^2) = variance z^2 := by
  unfold variance
  have hd : (1+z) ≠ 0 := ne_of_gt (by positivity)
  have hd2 : (1+z^2) ≠ 0 := ne_of_gt (by positivity)
  field_simp [hd, hd2]
  ring

/-- Write h=sin(x/2)^2, v=p(1-p), w=p₂(1-p₂).
The exact two squared moduli are A=1-4vh and B=1-16wh(1-h).
On this domain B≤A²: the reweighted ratio is no larger than the
real ratio. The gap upper bound retains its factor h. -/
theorem scalar_estimates (v w h : ℝ)
    (hv0 : 2/9 ≤ v) (hv1 : v ≤ 1/4)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1/4)
    (hrel : (1-2*v)^2*w = v^2)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1/16) :
    let A := 1-4*v*h
    let B := 1-16*w*h*(1-h)
    0 < A ∧ 1-4*h ≤ B ∧ B ≤ A^2 ∧ A^2-B ≤ (4-8*v)*h := by
  dsimp only
  have hr0 : 0 ≤ 1-2*v := by linarith
  have hr1 : 1-2*v ≤ 5/9 := by linarith
  have hr2 : (1-2*v)^2 ≤ (25/81:ℝ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr1)
      (show 0 ≤ 5/9+(1-2*v) by linarith)]
  have hmargin : (1-2*v)^2 ≤ 2*v*(1-h) := by
    have hm := mul_le_mul hv0 (show 15/16 ≤ 1-h by linarith)
      (by norm_num : (0:ℝ) ≤ 15/16) (show 0 ≤ v by linarith)
    nlinarith only [hm, hr2]
  have hvw : v ≤ 2*w*(1-h) := by
    have hm := mul_le_mul_of_nonneg_right hmargin hw0
    by_contra! hn
    have hp := mul_pos (show 0 < v by linarith) (sub_pos.mpr hn)
    nlinarith only [hm, hrel, hp]
  have hv2w : v^2 ≤ w := by
    have hr : (1-2*v)^2 ≤ 1 := by linarith only [hr2]
    have hm := mul_le_mul_of_nonneg_right hr hw0
    nlinarith only [hm, hrel]
  have hvh := mul_le_mul_of_nonneg_right hv1 hh0
  have hwh : w*(1-h) ≤ 1/4 := by
    have hm := mul_le_mul hw1 (show 1-h ≤ 1 by linarith)
      (show 0 ≤ 1-h by linarith) (by norm_num : (0:ℝ) ≤ 1/4)
    simpa using hm
  have hwhh := mul_le_mul_of_nonneg_right hwh hh0
  have hlow := mul_le_mul_of_nonneg_right hvw hh0
  have hquad := mul_nonneg (sub_nonneg.mpr hv2w) (sq_nonneg h)
  have hu := mul_le_mul_of_nonneg_right hw1 hh0
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hvh, hh1]
  · nlinarith only [hwhh]
  · nlinarith only [hlow, sq_nonneg (v*h)]
  · nlinarith only [hquad, hu]

/-- One logarithm difference can be bounded directly by an algebraic gap
and a positive denominator, without evaluating either logarithm. -/
theorem log_gap (A B C D : ℝ)
    (hA : 0 < A) (hD : 0 < D) (hDB : D ≤ B)
    (hBA : B ≤ A^2) (hgap : A^2-B ≤ C) :
    -C/(2*D) ≤ Real.log B/2-Real.log A ∧
      Real.log B/2-Real.log A ≤ 0 := by
  have hB := hD.trans_le hDB
  have hC : 0 ≤ C := (sub_nonneg.mpr hBA).trans hgap
  have hfrac : (A^2-B)/B ≤ C/D := by
    apply (div_le_div_iff₀ hB hD).2
    exact (mul_le_mul_of_nonneg_right hgap hD.le).trans
      (mul_le_mul_of_nonneg_left hDB hC)
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hB (pow_pos hA 2))
  have he : 1-(B/A^2)⁻¹ = -(A^2-B)/B := by
    field_simp [hA.ne', hB.ne']
    ring
  rw [he, Real.log_div hB.ne' (pow_pos hA 2).ne', Real.log_pow] at hlog
  have hu := Real.log_le_log hB hBA
  rw [Real.log_pow] at hu
  have hhalf : -C/(2*D) = -(C/D)/2 := by
    field_simp [hD.ne']
  rw [hhalf]
  have hneg := neg_le_neg hfrac
  rw [neg_div] at hlog
  have htarget := hneg.trans hlog
  norm_num at htarget hu
  constructor
  · linarith only [htarget]
  · linarith only [hu]

/-- The literal fields of #160, at every point of a continuous box with
1/2≤l≤z≤1 and 0≤x≤b≤1/2. The first field is L₂-L₁, the last is R.
The upper bound on R needs no computed square root. -/
theorem literal_bounds (l z x b : ℝ)
    (hl : 1/2 ≤ l) (hlz : l ≤ z) (hz1 : z ≤ 1)
    (hx : 0 ≤ x) (hxb : x ≤ b) (hb : b ≤ 1/2) :
    let v := variance z
    let w := variance (z^2)
    let A := 1-4*v*Real.sin (x/2)^2
    let B := 1-4*w*Real.sin x^2
    let H := b^2/4
    (-((4-8*variance l)*H)/(2*(1-4*H))) ≤ Real.log B/2-Real.log A ∧
    Real.log B/2-Real.log A ≤ 0 ∧
    ((1-2*v)*Real.sqrt B)/A ≤ 1-2*variance l := by
  dsimp only
  have hl0 : 0 ≤ l := by linarith
  have hz := hl0.trans hlz
  have hb0 := hx.trans hxb
  let v := variance z
  let w := variance (z^2)
  let h := Real.sin (x/2)^2
  let H := b^2/4
  let A := 1-4*v*h
  let B := 1-16*w*h*(1-h)
  have hv0 : 2/9 ≤ v := by
    have ht := variance_mono (show (0:ℝ) ≤ 1/2 by norm_num)
      (hl.trans hlz) hz1
    norm_num [variance] at ht
    simpa [v, variance] using ht
  have hv1 : v ≤ 1/4 := variance_upper hz
  have hw0 : 0 ≤ w := by dsimp [w, variance]; positivity
  have hw1 : w ≤ 1/4 := variance_upper (sq_nonneg z)
  have hrel : (1-2*v)^2*w = v^2 := variance_relation hz
  have hh0 : 0 ≤ h := sq_nonneg _
  have hhH : h ≤ H := by
    have hs := Real.sin_sq_le_sq (x := x/2)
    have hxx := mul_nonneg (sub_nonneg.mpr hxb) (show 0 ≤ b+x by linarith)
    dsimp [h,H]
    nlinarith only [hs,hxx]
  have hH : H ≤ 1/16 := by
    dsimp [H]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb)
      (show 0 ≤ 1/2+b by linarith)]
  obtain ⟨hA,hB,hBA,hgap⟩ :=
    scalar_estimates v w h hv0 hv1 hw0 hw1 hrel hh0 (hhH.trans hH)
  have hA' : 0 < A := hA
  have hB' : 1-4*h ≤ B := hB
  have hBA' : B ≤ A^2 := hBA
  have hgap' : A^2-B ≤ (4-8*v)*h := hgap
  have hvL : variance l ≤ v := variance_mono hl0 hlz hz1
  have hC : A^2-B ≤ (4-8*variance l)*H := by
    exact hgap'.trans (mul_le_mul (show 4-8*v ≤ 4-8*variance l by linarith)
      hhH hh0 (show 0 ≤ 4-8*variance l by linarith))
  have hD : 0 < 1-4*H := by linarith
  have hDB : 1-4*H ≤ B := by linarith
  obtain ⟨hlo,hhi⟩ := log_gap A B _ _ hA' hD hDB hBA' hC
  have hBpos := hD.trans_le hDB
  have hs : Real.sqrt B ≤ A := by
    have hsq := Real.sq_sqrt hBpos.le
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn)
      (show 0 < Real.sqrt B+A by positivity)
    nlinarith only [hsq,hBA',hp]
  have hr0 : 0 ≤ 1-2*v := by linarith
  have hr : (1-2*v)*Real.sqrt B/A ≤ 1-2*variance l := by
    apply (div_le_iff₀ hA').2
    exact (mul_le_mul_of_nonneg_left hs hr0).trans
      (mul_le_mul_of_nonneg_right (show 1-2*v ≤ 1-2*variance l by linarith) hA'.le)
  have hsin : Real.sin x^2 = 4*h*(1-h) := by
    have he : Real.sin x = 2*Real.sin (x/2)*Real.cos (x/2) := by
      calc
        _ = Real.sin (x/2+x/2) := congrArg Real.sin (by ring)
        _ = _ := by rw [Real.sin_add]; ring
    rw [he]
    dsimp [h]
    linear_combination 4*Real.sin (x/2)^2*Real.sin_sq_add_cos_sq (x/2)
  have hB_eq : 1-4*variance (z^2)*Real.sin x^2 = B := by
    rw [hsin]
    dsimp [B,w]
    ring
  rw [hB_eq]
  exact ⟨hlo,hhi,hr⟩

def eligible (l b : ℚ) : Bool :=
  decide (1/2 ≤ l ∧ l ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1/2)

def lossLower (l b : ℚ) : ℚ :=
  -((4-8*(l/(1+l)^2))*(b^2/4))/(2*(1-4*(b^2/4)))

def ratioUpper (l : ℚ) : ℚ := 1-2*(l/(1+l)^2)

theorem rational_bounds (l b : ℚ) (z x : ℝ)
    (hc : eligible l b = true) (hlz : (l:ℝ) ≤ z) (hz : z ≤ 1)
    (hx : 0 ≤ x) (hxb : x ≤ (b:ℝ)) :
    let v := variance z
    let w := variance (z^2)
    let A := 1-4*v*Real.sin (x/2)^2
    let B := 1-4*w*Real.sin x^2
    (lossLower l b : ℝ) ≤ Real.log B/2-Real.log A ∧
    Real.log B/2-Real.log A ≤ 0 ∧
    (1-2*v)*Real.sqrt B/A ≤ (ratioUpper l : ℝ) := by
  obtain ⟨hl,_,_,hb⟩ := of_decide_eq_true hc
  have hl' : (1/2:ℝ) ≤ (l:ℝ) := by
    have h := Rat.cast_mono (K:=ℝ) hl
    norm_num at h
    exact h
  have hb' : (b:ℝ) ≤ 1/2 := by
    have h := Rat.cast_mono (K:=ℝ) hb
    norm_num at h
    exact h
  have h := literal_bounds (l:ℝ) z x (b:ℝ) hl' hlz hz hx hxb hb'
  unfold lossLower ratioUpper
  push_cast
  simpa [variance] using h

/-- Exact rational sample at an actual fine scale. If 0<t≤1/8192,
exp(-t)≥1-t≥8191/8192 by the exponential tangent inequality. -/
theorem sample_guard : eligible (8191/8192) (1/1024) = true := by norm_num [eligible]

theorem sample_ratio : ratioUpper (8191/8192) < 1/2+1/100000000 := by norm_num [ratioUpper]

theorem sample_loss : -(1/1000000:ℚ) ≤ lossLower (8191/8192) (1/1024) := by norm_num [lossLower]

end Swarm.BBFM7.FineModulusLoss
