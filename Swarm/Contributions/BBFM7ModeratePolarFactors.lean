import Swarm.Contributions.BBFM7ActualMixtureError
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Direct signed polar comparison on the entire moderate-tilt interval.
The polar factor formulas are adapted from the #462 candidate to the
strict probability cap 8/17. The one-sided merge loss and shifted
reference cosine inequality are new. No conditional Gaussian is used.
-/
namespace Swarm.BBFM7.ModeratePolar
open RetainedFourier RetainedFourier.GoodPath
open SourcePathKernel.JointFourier.CenteredBits

noncomputable section
set_option maxHeartbeats 2000000

def realPart (p t : ℝ) : ℝ := 1-p+p*Real.cos t
def imagPart (p t : ℝ) : ℝ := p*Real.sin t
def amplitude (p t : ℝ) : ℝ :=
  Real.sqrt (realPart p t ^ 2 + imagPart p t ^ 2)
def argument (p t : ℝ) : ℝ :=
  Real.arctan (imagPart p t / realPart p t)
def phaseError (p t : ℝ) : ℝ := argument p t-p*t
def angularCost (p t : ℝ) : ℝ := variance p*(1-Real.cos t)
def denominator (p T : ℝ) : ℝ := 1-variance p*min 4 (T^2)
def phaseCost (p t : ℝ) : ℝ :=
  variance p*(1-2*p)*t^3/(6*denominator p t)
def amplitudeCost (p t : ℝ) : ℝ :=
  variance p^2*t^4/(2*denominator p t)

lemma realPart_pos (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 8/17) :
    0 < realPart p t := by
  unfold realPart
  have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos t) hp
  linarith

lemma amplitude_nonneg (p t : ℝ) : 0 ≤ amplitude p t := Real.sqrt_nonneg _
lemma amplitude_pos (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 8/17) :
    0 < amplitude p t := by
  have hr := realPart_pos p t hp hp1
  unfold amplitude
  positivity

lemma amplitude_sq (p t : ℝ) :
    amplitude p t ^ 2 = 1-2*angularCost p t := by
  unfold amplitude
  rw [Real.sq_sqrt (by positivity)]
  unfold realPart imagPart angularCost variance
  linear_combination p^2*(Real.sin_sq_add_cos_sq t)

lemma variance_cap (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 8/17) :
    0 ≤ variance p ∧ variance p ≤ 72/289 := by
  refine ⟨mul_nonneg hp (by linarith), ?_⟩
  unfold variance
  nlinarith only [mul_nonneg (show 0 ≤ 8/17-p by linarith)
    (show 0 ≤ 9/17-p by linarith)]

lemma denominator_pos (p T : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 8/17) :
    0 < denominator p T := by
  obtain ⟨hv,hv'⟩ := variance_cap p hp hp1
  have h := mul_le_mul_of_nonneg_left (min_le_left (4:ℝ) (T^2)) hv
  unfold denominator
  linarith

lemma angularCost_nonneg (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 8/17) :
    0 ≤ angularCost p t :=
  mul_nonneg (variance_cap p hp hp1).1 (sub_nonneg.mpr (Real.cos_le_one t))

lemma angle_den_bound (p t T : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 8/17)
    (ht : 0 ≤ t) (hT : t ≤ T) :
    denominator p T ≤ 1-2*angularCost p t := by
  have ht2 : t^2 ≤ T^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hT) (show 0 ≤ T+t by linarith)]
  have hc : 2*(1-Real.cos t) ≤ t^2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hm : 2*(1-Real.cos t) ≤ min 4 (T^2) :=
    le_min (by linarith [Real.neg_one_le_cos t]) (hc.trans ht2)
  have hh := mul_le_mul_of_nonneg_left hm (variance_cap p hp hp1).1
  unfold denominator angularCost
  nlinarith only [hh]

/-- Positive real part fixes a single arctangent branch globally. -/
theorem raw_polar (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 8/17) :
    raw p t = (amplitude p t : ℂ)*cis (argument p t) := by
  have hr := realPart_pos p t hp hp1
  have ha := amplitude_pos p t hp hp1
  have hroot : Real.sqrt (1+(imagPart p t/realPart p t)^2) =
      amplitude p t/realPart p t := by
    rw [show 1+(imagPart p t/realPart p t)^2 =
        (realPart p t^2+imagPart p t^2)/realPart p t^2 by
          field_simp [hr.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, abs_of_pos hr]
    rfl
  apply Complex.ext
  · simp only [raw, Complex.add_re, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, zero_mul, sub_zero,
      cis_re, argument, Real.cos_arctan, hroot]
    change realPart p t = amplitude p t*(1/(amplitude p t/realPart p t))
    field_simp [hr.ne',ha.ne']
  · simp only [raw, Complex.add_im, Complex.sub_im, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul,
      add_zero, zero_sub, neg_zero, zero_add, cis_im, argument,
      Real.sin_arctan, hroot]
    change imagPart p t = amplitude p t*((imagPart p t/realPart p t)/
      (amplitude p t/realPart p t))
    field_simp [hr.ne',ha.ne']

/-- Exact centered angular derivative. This contains the signed third moment
rather than the absolute third moment and no omitted damping factors. -/
theorem phaseError_deriv (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 8/17) :
    HasDerivAt (phaseError p)
      (-(variance p*(1-2*p)*(1-Real.cos t))/(1-2*angularCost p t)) t := by
  have hr := realPart_pos p t hp hp1
  have hden : 0 < realPart p t^2+imagPart p t^2 := by positivity
  have hd : realPart p t^2+imagPart p t^2 = 1-2*angularCost p t := by
    rw [← amplitude_sq, amplitude, Real.sq_sqrt (by positivity)]
  have hR : HasDerivAt (realPart p) (-p*Real.sin t) t := by
    convert (hasDerivAt_const t (1-p)).add
      ((Real.hasDerivAt_cos t).const_mul p) using 1 <;> first | rfl | ring
  have hI : HasDerivAt (imagPart p) (p*Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul p
  have hh := ((hI.div hR hr.ne').arctan).sub ((hasDerivAt_id t).const_mul p)
  have hnum : p*Real.cos t*realPart p t+imagPart p t*(p*Real.sin t)-
      p*(realPart p t^2+imagPart p t^2) =
      -(variance p*(1-2*p)*(1-Real.cos t)) := by
    unfold realPart imagPart variance
    linear_combination (p^2-p^3)*(Real.sin_sq_add_cos_sq t)
  have he : (1/(1+(imagPart p t/realPart p t)^2))*
      ((p*Real.cos t*realPart p t-imagPart p t*(-p*Real.sin t))/
        realPart p t^2)-p =
      -(variance p*(1-2*p)*(1-Real.cos t))/(1-2*angularCost p t) := by
    calc
      _ = (p*Real.cos t*realPart p t+imagPart p t*(p*Real.sin t)-
          p*(realPart p t^2+imagPart p t^2))/
          (realPart p t^2+imagPart p t^2) := by
        field_simp [hr.ne',hden.ne', show 0 < 1+(imagPart p t/realPart p t)^2 by positivity]
        ring
      _ = _ := by rw [hnum,hd]
  convert hh using 1 <;> first | rfl | simpa using he.symm

/-- Integrate the derivative on [0,t] by monotonicity. This bound holds
at every t>=0, including high-stride bits outside the low-angle arc. -/
theorem phaseError_bounds (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 8/17)
    (ht : 0 ≤ t) : -phaseCost p t ≤ phaseError p t ∧ phaseError p t ≤ 0 := by
  let K := variance p*(1-2*p)/denominator p t
  have hv := (variance_cap p hp hp1).1
  have hc : 0 ≤ variance p*(1-2*p) := mul_nonneg hv (by linarith)
  have hd := denominator_pos p t hp hp1
  have hzero : phaseError p 0 = 0 := by simp [phaseError,argument,imagPart]
  have hdiff : Differentiable ℝ (phaseError p) :=
    fun s => (phaseError_deriv p s hp hp1).differentiableAt
  have hanti : Antitone (phaseError p) := by
    apply antitone_of_deriv_nonpos hdiff
    intro s
    rw [(phaseError_deriv p s hp hp1).deriv]
    have hden : 0 < 1-2*angularCost p s := by
      rw [← amplitude_sq]
      have := amplitude_pos p s hp hp1
      positivity
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg hc (sub_nonneg.mpr (Real.cos_le_one s)))) hden.le
  let f : ℝ → ℝ := fun s => phaseError p s+K*s^3/6
  have hfd (s : ℝ) : HasDerivAt f
      (-(variance p*(1-2*p)*(1-Real.cos s))/(1-2*angularCost p s)+K*s^2/2) s := by
    have hpow : HasDerivAt (fun y : ℝ => K*y^3/6) (K*s^2/2) s := by
      have hh := ((hasDerivAt_id s).pow 3).const_smul (K/6)
      have hf : (fun y : ℝ => K*y^3/6) = (K/6) • id^3 := by
        funext x
        simp [smul_eq_mul]
        ring
      have hd : K*s^2/2 = (K/6) • (↑3*id s^(3-1)*1) := by
        simp [smul_eq_mul]
        ring
      rw [hf,hd]
      exact hh
    exact (phaseError_deriv p s hp hp1).add hpow
  have hf : Differentiable ℝ f := fun s => (hfd s).differentiableAt
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf.continuous.continuousOn
      hf.differentiableOn
    intro s hs
    have hst : s ∈ Set.Icc 0 t := interior_subset hs
    have hds := angle_den_bound p s t hp hp1 hst.1 hst.2
    have hcos : 1-Real.cos s ≤ s^2/2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := s)]
    have hh : variance p*(1-2*p)*(1-Real.cos s)/(1-2*angularCost p s)
        ≤ K*s^2/2 := calc
      _ ≤ (variance p*(1-2*p)*(s^2/2))/(1-2*angularCost p s) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcos hc) (hd.le.trans hds)
      _ ≤ (variance p*(1-2*p)*(s^2/2))/denominator p t :=
        div_le_div_of_nonneg_left (mul_nonneg hc (by positivity)) hd hds
      _ = _ := by dsimp [K]; ring
    rw [(hfd s).deriv,neg_div]
    linarith
  have h := hmono ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  have hu := hanti ht
  change phaseError p 0+K*0^3/6 ≤ phaseError p t+K*t^3/6 at h
  rw [hzero] at h hu
  refine ⟨?_,hu⟩
  have he : K*t^3/6 = phaseCost p t := by
    unfold phaseCost K
    ring
  rw [he] at h
  linarith

lemma square_order (a b : ℝ) (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra! hn
  have hh := mul_pos (sub_pos.mpr hn) (show 0 < a+b by linarith)
  nlinarith only [hh,h]

/-- Upper modulus bound directly on the polar amplitude. -/
theorem amplitude_upper (p t : ℝ) :
    amplitude p t ≤ Real.exp (-angularCost p t) := by
  apply square_order _ _ (amplitude_nonneg _ _) (Real.exp_pos _).le
  rw [amplitude_sq, pow_two, ← Real.exp_add]
  linarith [Real.add_one_le_exp (-angularCost p t + -angularCost p t)]

/-- A deliberately simple logarithmic lower bound: log(1-x)>=-x/(1-x).
This is slightly weaker than the half-remainder Taylor bound but avoids
any additional Taylor or derivative theorem for the modulus. -/
theorem log_one_sub_lower (x : ℝ) (hx : x < 1) :
    -x/(1-x) ≤ Real.log (1-x) := by
  have hp : 0 < 1-x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have he : (1-x)⁻¹-1=x/(1-x) := by field_simp [hp.ne']; ring
  rw [he] at h
  rw [neg_div]
  simpa only [neg_neg] using (neg_le_neg h)

theorem amplitude_lower (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 8/17)
    (ht : 0 ≤ t) :
    Real.exp (-(variance p*t^2/2+amplitudeCost p t)) ≤ amplitude p t := by
  let x := 2*angularCost p t
  let y := variance p*t^2
  have hx0 : 0 ≤ x := mul_nonneg (by norm_num) (angularCost_nonneg p t hp hp1)
  have hxy : x ≤ y := by
    have hh := mul_le_mul_of_nonneg_left
      (Real.one_sub_sq_div_two_le_cos (x := t)) (variance_cap p hp hp1).1
    dsimp [x,y,angularCost]
    nlinarith only [hh]
  have hd := denominator_pos p t hp hp1
  have hb : denominator p t ≤ 1-x := angle_den_bound p t t hp hp1 ht le_rfl
  have hpos : 0 < 1-x := hd.trans_le hb
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hsq : x^2 ≤ y^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx0 hy0)]
  have hquot : x^2/(1-x) ≤ y^2/denominator p t :=
    (div_le_div_of_nonneg_right hsq hpos.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hd hb)
  have hlog := log_one_sub_lower x (by linarith)
  have he : -x/(1-x) = -x-x^2/(1-x) := by field_simp [hpos.ne']; ring
  rw [he] at hlog
  have hpayment : -(y+y^2/denominator p t) ≤ Real.log (1-x) := by linarith
  have hExp := (Real.le_log_iff_exp_le hpos).mp hpayment
  apply square_order _ _ (Real.exp_pos _).le (amplitude_nonneg _ _)
  rw [pow_two,←Real.exp_add,amplitude_sq]
  change _ ≤ 1-x
  have he' : -(variance p*t^2/2+amplitudeCost p t)+
      -(variance p*t^2/2+amplitudeCost p t) =
      -(y+y^2/denominator p t) := by
    dsimp [y,amplitudeCost]
    ring
  rw [he']
  exact hExp

lemma probability_cap (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 8/9) :
    0 ≤ probability z ∧ probability z ≤ 8/17 := by
  refine ⟨(probability_bounds z hz).1,?_⟩
  unfold probability
  apply (div_le_iff₀ (show 0 < 1+z by linarith)).2
  linarith

lemma child_tilt (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 8/9) :
    z^2 ≤ 8/9 := by
  have h := mul_nonneg hz (show 0 ≤ 1-z by linarith)
  nlinarith only [h,hz1]

lemma variance_probability (z : ℝ) (hz : 0 ≤ z) :
    variance (probability z) = z/(1+z)^2 := by
  unfold variance probability
  field_simp [show 1+z ≠ 0 by linarith]
  ring

lemma merge_variance_square (z : ℝ) (hz : 0 ≤ z) :
    variance (probability z)^2 ≤ variance (probability (z^2)) := by
  rw [variance_probability z hz,variance_probability (z^2) (sq_nonneg z),div_pow]
  have h : 1+z^2 ≤ (1+z)^2 := by nlinarith only [hz]
  have hh : (1+z^2)^2 ≤ ((1+z)^2)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (1+z)^2+(1+z^2) by positivity)]
  exact div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) hh

/-- Exact one-sided log-modulus loss of a merge, including the regime
where the merged bit has larger variance. Unlike the large-tilt order,
this holds for all 0 <= z <= 8/9 and every nonnegative angle. -/
def mergeLoss (z t : ℝ) : ℝ :=
  max 0 (2*variance (probability (z^2))-variance (probability z)) *
    t^2 / denominator (probability (z^2)) (2*t)

theorem mergeLoss_nonneg (z t : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 8/9) :
    0 ≤ mergeLoss z t := by
  have hp := probability_cap (z^2) (sq_nonneg z) (child_tilt z hz hz1)
  exact div_nonneg (mul_nonneg (le_max_left _ _) (sq_nonneg _))
    (denominator_pos _ _ hp.1 hp.2).le

theorem merge_amplitude_loss (z t : ℝ) (hz : 0 ≤ z)
    (hz1 : z ≤ 8/9) (ht : 0 ≤ t) :
    amplitude (probability z) t ^ 2 * Real.exp (-mergeLoss z t) ≤
      amplitude (probability (z^2)) (2*t) := by
  let A := amplitude (probability z) t
  let B := amplitude (probability (z^2)) (2*t)
  let v := variance (probability z)
  let u := variance (probability (z^2))
  let c := max 0 (2*u-v)
  let D := denominator (probability (z^2)) (2*t)
  let L := mergeLoss z t
  have hp := probability_cap (z^2) (sq_nonneg z) (child_tilt z hz hz1)
  have hD : 0 < D := denominator_pos _ _ hp.1 hp.2
  have hDB : D ≤ B^2 := by
    dsimp [D,B]
    rw [amplitude_sq]
    exact angle_den_bound _ _ _ hp.1 hp.2 (by linarith) le_rfl
  have hL : 0 ≤ L := mergeLoss_nonneg z t hz hz1
  have hLD : L*D=c*t^2 := by
    change c*t^2/D*D=c*t^2
    field_simp [hD.ne']
  have hc : 0 ≤ c := le_max_left _ _
  have hvu : v^2 ≤ u := merge_variance_square z hz
  have hdiff : B^2-(A^2)^2 =
      (4*v-8*u)*(1-Real.cos t)+4*(u-v^2)*(1-Real.cos t)^2 := by
    dsimp [A,B,v,u]
    simp only [amplitude_sq,angularCost,Real.cos_two_mul]
    ring
  have hcos : 0 ≤ 1-Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
  have hpos := mul_nonneg (show 0 ≤ 4*(u-v^2) by linarith) (sq_nonneg (1-Real.cos t))
  have hmax := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (2*u-v)) hcos
  have htheta : 2*(1-Real.cos t) ≤ t^2 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := t)
    linarith only [h]
  have hcost := mul_le_mul_of_nonneg_left htheta hc
  have hAB : (A^2)^2 ≤ B^2+2*c*t^2 := by
    nlinarith only [hdiff,hpos,hmax,hcost]
  have hscale := mul_le_mul_of_nonneg_left hDB hL
  have hAB' : (A^2)^2 ≤ B^2*(1+2*L) := by
    nlinarith only [hAB,hLD,hscale]
  have hExp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*L)) (sq_nonneg B)
  have hAB'' : (A^2)^2 ≤ B^2*Real.exp (2*L) := by
    nlinarith only [hAB',hExp]
  change A^2*Real.exp (-L) ≤ B
  apply square_order _ _ (mul_nonneg (sq_nonneg A) (Real.exp_pos _).le)
    (amplitude_nonneg _ _)
  calc
    _ = (A^2)^2*Real.exp (-(2*L)) := by
      rw [mul_pow,pow_two (Real.exp (-L)),← Real.exp_add]
      congr 1
      ring
    _ ≤ (B^2*Real.exp (2*L))*Real.exp (-(2*L)) :=
      mul_le_mul_of_nonneg_right hAB'' (Real.exp_pos _).le
    _ = B^2 := by rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

/-- A quadratic majorant of the loss from a fixed shifted reference
cosine, rather than from 1. Favorable shifts in [0,2*a] cost nothing. -/
def adverse (S x : ℝ) : ℝ := max 0 (x*(x-2*S))

theorem cosine_shift (a y : ℝ) (ha : 0 ≤ a) (haπ : a ≤ Real.pi)
    (hy : 0 ≤ y) : Real.cos a-adverse a y/2 ≤ Real.cos (a-y) := by
  by_cases h : y ≤ 2*a
  · have hq : y*(y-2*a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy (by linarith)
    rw [adverse,max_eq_left hq,zero_div,sub_zero,← Real.cos_abs (a-y)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) haπ
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · let b := y-a
    have hab : a ≤ b := by dsimp [b]; linarith
    have hq : 0 ≤ y*(y-2*a) := mul_nonneg hy (by linarith)
    let f : ℝ → ℝ := fun t => Real.cos t+t^2/2
    have hd (t : ℝ) : HasDerivAt f (t-Real.sin t) t := by
      have hp2 : HasDerivAt (fun y : ℝ => y^2/2) t t := by
        simpa using (((hasDerivAt_id t).pow 2).div_const 2)
      have hh := (Real.hasDerivAt_cos t).add hp2
      have hf : f = Real.cos+(fun y : ℝ => y^2/2) := by
        funext x
        rfl
      have hd : t-Real.sin t = -Real.sin t+t := by ring
      rw [hf,hd]
      exact hh
    have hf : Differentiable ℝ f := fun t => (hd t).differentiableAt
    have hm : MonotoneOn f (Set.Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf.continuous.continuousOn
        hf.differentiableOn
      intro t ht
      have ht' : t ∈ Set.Icc a b := interior_subset ht
      rw [(hd t).deriv]
      exact sub_nonneg.mpr (Real.sin_le (ha.trans ht'.1))
    have hh := hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
    have hc : Real.cos (a-y)=Real.cos b := by
      rw [show a-y= -b by dsimp [b]; ring,Real.cos_neg]
    rw [adverse,max_eq_right hq,hc]
    dsimp [f,b] at hh
    nlinarith only [hh]

theorem adverse_add (S x y : ℝ) (hy : 0 ≤ y) :
    adverse S (x+y) ≤ adverse S x+2*y*max 0 (x-S)+y^2 := by
  have h0 : 0 ≤ adverse S x := le_max_left _ _
  have h1 : x*(x-2*S) ≤ adverse S x := le_max_right _ _
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (x-S))
    (show 0 ≤ 2*y by positivity)
  apply max_le
  · positivity
  · nlinarith only [h1,h2]

theorem adverse_scale (S x t : ℝ) :
    adverse (S*t) (x*t)=t^2*adverse S x := by
  unfold adverse
  have h : x*t*(x*t-2*(S*t))=t^2*(x*(x-2*S)) := by ring
  rw [h]
  by_cases h' : 0 ≤ x*(x-2*S)
  · rw [max_eq_right h',max_eq_right (mul_nonneg (sq_nonneg t) h')]
  · have hn : x*(x-2*S) ≤ 0 := le_of_not_ge h'
    rw [max_eq_left hn,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hn),mul_zero]

def signedPayment (S D t T : ℝ) : ℝ :=
  t^2*adverse S D/2+t*max 0 (D-S)*T+T^2/2

theorem signedPayment_nonneg (S D t T : ℝ) (ht : 0 ≤ t) (hT : 0 ≤ T) :
    0 ≤ signedPayment S D t T := by
  unfold signedPayment adverse
  positivity

theorem signed_reference_cosine (S D t T e : ℝ)
    (hS : 0 ≤ S) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hπ : S*t ≤ Real.pi) (he : -T ≤ e) (he0 : e ≤ 0) :
    Real.cos (S*t)-signedPayment S D t T ≤ Real.cos ((S-D)*t+e) := by
  have hc := cosine_shift (S*t) (D*t-e) (mul_nonneg hS ht) hπ (sub_nonneg.mpr (he0.trans (mul_nonneg hD ht)))
  have hq := adverse_add (S*t) (D*t) (-e) (by linarith)
  rw [show D*t-e=D*t+(-e) by ring] at hc
  rw [adverse_scale S D t] at hq
  have hmax : max 0 (D*t-S*t)=t*max 0 (D-S) := by
    rw [show D*t-S*t=t*(D-S) by ring]
    by_cases h : 0 ≤ D-S
    · rw [max_eq_right h,max_eq_right (mul_nonneg ht h)]
    · have h' : D-S ≤ 0 := le_of_not_ge h
      rw [max_eq_left h',max_eq_left (mul_nonpos_of_nonneg_of_nonpos ht h'),mul_zero]
  rw [hmax] at hq
  have hcross := mul_le_mul_of_nonneg_right (show -e ≤ T by linarith)
    (show 0 ≤ 2*t*max 0 (D-S) by positivity)
  have hsq : (-e)^2 ≤ T^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ T+e by linarith) (show 0 ≤ T-e by linarith)]
  rw [show S*t-(D*t+(-e))=(S-D)*t+e by ring] at hc
  unfold signedPayment
  nlinarith only [hc,hq,hcross,hsq]

/-- Products of three nonnegative factors bounded by 1: the total
deficit is bounded by the sum of the three individual deficits. -/
theorem deficit_product (a b c A B C : ℝ)
    (_ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (_hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hA : 1-A ≤ a) (hB : 1-B ≤ b) (hC : 1-C ≤ c) :
    1-A-B-C ≤ a*b*c := by
  have h1 := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)
  have hab : a*b ≤ 1 := by
    calc
      a*b ≤ 1*b := mul_le_mul_of_nonneg_right ha1 hb
      _ ≤ 1 := by simpa only [one_mul] using hb1
  have h2 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hc1)
  nlinarith only [h1,h2,hA,hB,hC]

end

#print axioms merge_amplitude_loss
#print axioms signed_reference_cosine
#print axioms deficit_product

end Swarm.BBFM7.ModeratePolar
