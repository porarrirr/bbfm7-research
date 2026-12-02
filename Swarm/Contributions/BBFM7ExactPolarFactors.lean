import Swarm.Contributions.BBFM7ActualMixtureError
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Exact polar coordinates of the literal Bernoulli factors, in the large-tilt
range p <= 1/4. No Gaussian approximation of a path is used. Binary merges
increase the modulus at *every* angle. The signed angular error has an
explicit derivative with a strictly positive denominator.
-/
namespace Swarm.BBFM7.ExactPolar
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

lemma realPart_pos (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1/4) :
    0 < realPart p t := by
  unfold realPart
  have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos t) hp
  linarith

lemma amplitude_nonneg (p t : ℝ) : 0 ≤ amplitude p t := Real.sqrt_nonneg _
lemma amplitude_pos (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1/4) :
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

lemma variance_cap (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1/4) :
    0 ≤ variance p ∧ variance p ≤ 3/16 := by
  refine ⟨mul_nonneg hp (by linarith), ?_⟩
  unfold variance
  nlinarith only [mul_nonneg (show 0 ≤ 1/4-p by linarith)
    (show 0 ≤ 3/4-p by linarith)]

lemma denominator_pos (p T : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1/4) :
    0 < denominator p T := by
  obtain ⟨hv,hv'⟩ := variance_cap p hp hp1
  have h := mul_le_mul_of_nonneg_left (min_le_left (4:ℝ) (T^2)) hv
  unfold denominator
  linarith

lemma angularCost_nonneg (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1/4) :
    0 ≤ angularCost p t :=
  mul_nonneg (variance_cap p hp hp1).1 (sub_nonneg.mpr (Real.cos_le_one t))

lemma angle_den_bound (p t T : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1/4)
    (ht : 0 ≤ t) (hT : t ≤ T) :
    denominator p T ≤ 1-2*angularCost p t := by
  have ht2 : t^2 ≤ T^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hT) (show 0 ≤ T+t by linarith)]
  have hc : 2*(1-Real.cos t) ≤ t^2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hm : 2*(1-Real.cos t) ≤ min 4 (T^2) :=
    le_min (by linarith [Real.neg_one_le_cos t]) (hc.trans ht2)
  have hh := mul_le_mul_of_nonneg_left hm (variance_cap p hp hp1).1
  unfold denominator angularCost
  nlinarith only [hh]

/-- Positive real part fixes a single arctangent branch globally. -/
theorem raw_polar (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1/4) :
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
theorem phaseError_deriv (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1/4) :
    HasDerivAt (phaseError p)
      (-(variance p*(1-2*p)*(1-Real.cos t))/(1-2*angularCost p t)) t := by
  have hr := realPart_pos p t hp hp1
  have hden : 0 < realPart p t^2+imagPart p t^2 := by positivity
  have hd : realPart p t^2+imagPart p t^2 = 1-2*angularCost p t := by
    rw [← amplitude_sq, amplitude, Real.sq_sqrt (by positivity)]
  have hR : HasDerivAt (realPart p) (-p*Real.sin t) t := by
    change HasDerivAt (fun x : ℝ => (1-p)+p*Real.cos x) (-p*Real.sin t) t
    have hc : HasDerivAt (fun x : ℝ => p*Real.cos x) (-p*Real.sin t) t := by
      simpa using (Real.hasDerivAt_cos t).const_mul p
    exact hc.const_add (1-p)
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
  have hder : 1/(1+(imagPart p t/realPart p t)^2)*
      ((p*Real.cos t*realPart p t-imagPart p t*(-p*Real.sin t))/
        realPart p t^2)-p*1 =
      -(variance p*(1-2*p)*(1-Real.cos t))/(1-2*angularCost p t) := by
    rw [show p*1=p by ring]
    exact he
  exact hh.congr_deriv hder

/-- Integrate the derivative on [0,t] by monotonicity. This bound holds
at every t>=0, including high-stride bits outside the low-angle arc. -/
theorem phaseError_bounds (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1/4)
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
      have hfun : (fun y : ℝ => K*y^3/6) = (fun y : ℝ => (K/6)*y^3) := by
        funext y
        ring
      rw [hfun]
      have hh := ((hasDerivAt_id s).pow 3).const_mul (K/6)
      have hf : (fun y : ℝ => K/6*(id^3) y) = (fun y : ℝ => (K/6)*y^3) := by
        funext y
        rfl
      rw [hf] at hh
      have hd : K/6*(↑3*id s^(3-1)*1) = K*s^2/2 := by
        simp only [id_eq]
        ring
      exact hh.congr_deriv hd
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
  have hh := mul_pos (sub_pos.mpr hn) (show 0 < a+b by linarith only [hb,hn])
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
  linarith only [h]

theorem amplitude_lower (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1/4)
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

lemma probability_quarter (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1/3) :
    0 ≤ probability z ∧ probability z ≤ 1/4 := by
  refine ⟨(probability_bounds z hz).1,?_⟩
  unfold probability
  apply (div_le_iff₀ (show 0 < 1+z by linarith)).2
  linarith

lemma child_tilt (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1/3) :
    z^2 ≤ 1/3 := by
  have h := mul_nonneg hz (show 0 ≤ 1-z by linarith)
  nlinarith only [h,hz1]

lemma variance_probability (z : ℝ) (hz : 0 ≤ z) :
    variance (probability z) = z/(1+z)^2 := by
  unfold variance probability
  field_simp [show 1+z ≠ 0 by linarith]
  ring

lemma merge_variance (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1/3) :
    2*variance (probability (z^2)) ≤ variance (probability z) := by
  have h2 : z^2 ≤ (1/3:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz1) (show 0 ≤ 1/3+z by linarith)]
  have h3 : z^3 ≤ (1/3:ℝ)^3 := by
    calc
      z^3 = z^2*z := by ring
      _ ≤ (1/3:ℝ)^2*(1/3) :=
        mul_le_mul h2 hz1 hz (by norm_num)
      _ = _ := by ring
  have h : 2*z*(1+z)^2 ≤ (1+z^2)^2 := by
    nlinarith only [hz1,h2,h3,sq_nonneg (z^2)]
  have hh := mul_le_mul_of_nonneg_left h hz
  rw [variance_probability z hz,variance_probability (z^2) (sq_nonneg z)]
  apply (le_div_iff₀ (show 0 < (1+z)^2 by positivity)).2
  calc
    _ = (2*z^2*(1+z)^2)/(1+z^2)^2 := by ring
    _ ≤ _ := (div_le_iff₀ (show 0 < (1+z^2)^2 by positivity)).2
      (by nlinarith only [hh])

lemma merge_variance_square (z : ℝ) (hz : 0 ≤ z) :
    variance (probability z)^2 ≤ variance (probability (z^2)) := by
  rw [variance_probability z hz,variance_probability (z^2) (sq_nonneg z),div_pow]
  have h : 1+z^2 ≤ (1+z)^2 := by nlinarith only [hz]
  have hh : (1+z^2)^2 ≤ ((1+z)^2)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (1+z)^2+(1+z^2) by positivity)]
  exact div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) hh

/-- The key new fact: a binary merge never decreases the modulus, even
when the angle aliases the lattice. No variance replacement is involved. -/
theorem merge_amplitude (z t : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1/3) :
    amplitude (probability z) t ^ 2 ≤ amplitude (probability (z^2)) (2*t) := by
  apply square_order _ _ (sq_nonneg _) (amplitude_nonneg _ _)
  have hdiff : amplitude (probability (z^2)) (2*t)^2-
      (amplitude (probability z) t^2)^2 =
      (4*variance (probability z)-8*variance (probability (z^2)))*
        (1-Real.cos t)+4*(variance (probability (z^2))-
        variance (probability z)^2)*(1-Real.cos t)^2 := by
    rw [amplitude_sq,amplitude_sq]
    unfold angularCost
    rw [Real.cos_two_mul]
    ring
  have h1 := merge_variance z hz hz1
  have h2 := merge_variance_square z hz
  have ha : 0 ≤ (4*variance (probability z)-8*variance (probability (z^2)))*
      (1-Real.cos t) := mul_nonneg (by linarith) (sub_nonneg.mpr (Real.cos_le_one t))
  have hb : 0 ≤ 4*(variance (probability (z^2))-variance (probability z)^2)*
      (1-Real.cos t)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith only [hdiff,ha,hb]

end
end Swarm.BBFM7.ExactPolar
#print axioms Swarm.BBFM7.ExactPolar.raw_polar
#print axioms Swarm.BBFM7.ExactPolar.phaseError_bounds
#print axioms Swarm.BBFM7.ExactPolar.amplitude_lower
#print axioms Swarm.BBFM7.ExactPolar.merge_amplitude
