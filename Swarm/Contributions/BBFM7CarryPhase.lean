import Swarm.Contributions.BBFM7PhasePrimitives

namespace Swarm.BBFM7.PhasePrimitives

noncomputable def carryPhase (z x : ℝ) : ℝ := 2*angle z x - angle (z^2) (2*x)
noncomputable def carryDen (z x : ℝ) : ℝ :=
  1+z^4+2*z^2*Real.cos (2*x)+2*z*(1+z^2)*Real.cos x

private theorem arctan_carry (a b c d : ℝ) (hb : 0 ≤ b) (hba : b < a)
    (hc : 0 < c) (hd : 0 ≤ d) :
    2*Real.arctan (b/a)-Real.arctan (d/c) =
      Real.arctan ((2*a*b*c-(a^2-b^2)*d)/((a^2-b^2)*c+2*a*b*d)) := by
  have ha : 0 < a := lt_of_le_of_lt hb hba
  have hab : 0 < a^2-b^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hba) (show 0 < a+b by linarith)]
  have hu0 : 0 ≤ b/a := div_nonneg hb ha.le
  have hu1 : b/a < 1 := (div_lt_iff₀ ha).2 (by simpa using hba)
  have hu : 0 < 1-(b/a)^2 := by
    nlinarith only [mul_pos (show 0 < 1-b/a by linarith) (show 0 < 1+b/a by linarith)]
  have hU : 2*(b/a)/(1-(b/a)^2) = 2*a*b/(a^2-b^2) := by
    field_simp [ha.ne', hu.ne', hab.ne'] <;> ring
  have hA : 0 ≤ 2*a*b/(a^2-b^2) := by positivity
  have hB : 0 ≤ d/c := by positivity
  have hmul : (2*a*b/(a^2-b^2)) * (-(d/c)) < 1 :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hA (neg_nonpos.mpr hB)) (by norm_num)
  have hpos : 0 < (a^2-b^2)*c+2*a*b*d := by positivity
  have hpos' : 0 < 1-(2*a*b/(a^2-b^2))*(-(d/c)) := by linarith
  calc
    _ = Real.arctan (2*a*b/(a^2-b^2)) + Real.arctan (-(d/c)) := by
      rw [Real.two_mul_arctan (by linarith : -1 < b/a) hu1, hU,
        Real.arctan_neg, sub_eq_add_neg]
    _ = _ := by
      rw [Real.arctan_add hmul]
      congr 1
      field_simp [ha.ne', hc.ne', hab.ne', hpos.ne', hpos'.ne'] <;> ring

/-- Branch-safe form of the actual dyadic phase. Positive real denominators
and nonnegative first-quadrant sine/cosine suffice; no computed angle is
assumed to lie on the correct branch. -/
theorem carry_identity (z x : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (hs : 0 ≤ Real.sin x) (hc : 0 ≤ Real.cos x) :
    carryPhase z x =
      Real.arctan (2*z*(1-z^2)*Real.sin x/carryDen z x) := by
  have hcircle := Real.sin_sq_add_cos_sq x
  have hz2 : z^2 < 1 := by
    nlinarith only [mul_pos (show 0 < 1-z by linarith) (show 0 < 1+z by linarith)]
  have hsin2 : Real.sin (2*x) = 2*Real.sin x*Real.cos x := by
    rw [two_mul, Real.sin_add]; ring
  have hcos2 : Real.cos (2*x) = Real.cos x^2-Real.sin x^2 := by
    rw [two_mul, Real.cos_add]; ring
  have hb : 0 ≤ z*Real.sin x := mul_nonneg hz hs
  have hba : z*Real.sin x < 1+z*Real.cos x := by
    have hle := mul_le_mul_of_nonneg_left (Real.sin_le_one x) hz
    linarith [mul_nonneg hz hc]
  have hcp : 0 < 1+z^2*Real.cos (2*x) := by
    have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2*x)) (sq_nonneg z)
    linarith
  have hdp : 0 ≤ z^2*Real.sin (2*x) := by
    rw [hsin2]; positivity
  unfold carryPhase angle
  rw [arctan_carry (1+z*Real.cos x) (z*Real.sin x)
    (1+z^2*Real.cos (2*x)) (z^2*Real.sin (2*x)) hb hba hcp hdp]
  have hn :
      2*(1+z*Real.cos x)*(z*Real.sin x)*(1+z^2*Real.cos (2*x)) -
        ((1+z*Real.cos x)^2-(z*Real.sin x)^2)*(z^2*Real.sin (2*x)) =
      2*z*(1-z^2)*Real.sin x := by
    rw [hsin2, hcos2]
    linear_combination (-2*z^3*Real.sin x)*hcircle
  have hd :
      ((1+z*Real.cos x)^2-(z*Real.sin x)^2)*(1+z^2*Real.cos (2*x)) +
        2*(1+z*Real.cos x)*(z*Real.sin x)*(z^2*Real.sin (2*x)) =
      carryDen z x := by
    unfold carryDen
    rw [hsin2, hcos2]
    linear_combination (z^4*(Real.cos x^2+Real.sin x^2+1)+2*z^3*Real.cos x)*hcircle
  rw [hn, hd]

/-- Actual omitted-fine dyadic phase bound, with z=exp(-t). -/
theorem fine_carry_bound (t x : ℝ) (ht : 0 < t) (ht1 : t ≤ 1/8192)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/1024) :
    0 ≤ carryPhase (Real.exp (-t)) x ∧
    carryPhase (Real.exp (-t)) x ≤ 2*t*x := by
  let z := Real.exp (-t)
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := by
    change Real.exp (-t) < 1
    simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr ht)
  have hzlo : 3/4 ≤ z := by
    have h := Real.add_one_le_exp (-t)
    change 3/4 ≤ Real.exp (-t)
    linarith
  have hxx : x^2 ≤ (1/1024 : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1/1024+x by linarith)]
  have hs : 0 ≤ Real.sin x := by
    have h := Real.sin_ge_sub_cube hx
    nlinarith only [h, mul_nonneg hx (show 0 ≤ 1-x^2/6 by linarith)]
  have hc : 0 ≤ Real.cos x := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hc2 : 9/10 ≤ Real.cos (2*x) := by
    nlinarith only [Real.one_sub_sq_div_two_le_cos (x := 2*x), hxx]
  have hzsq : 9/16 ≤ z^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzlo) (show 0 ≤ z+3/4 by linarith)]
  have hden : 2 ≤ carryDen z x := by
    unfold carryDen
    have hprod : (9/16:ℝ)*(9/10) ≤ z^2*Real.cos (2*x) :=
      mul_le_mul hzsq hc2 (by norm_num) (sq_nonneg z)
    have hh : 0 ≤ 2*z*(1+z^2)*Real.cos x := by positivity
    nlinarith only [hprod, hh, pow_nonneg hz.le 4]
  have hdenpos : 0 < carryDen z x := by linarith
  have hzs : 0 ≤ 1-z^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-z by linarith) (show 0 ≤ 1+z by positivity)]
  have hzpay : 1-z^2 ≤ 2*t := by
    have he := Real.add_one_le_exp (-2*t)
    have hzexp : z^2 = Real.exp (-2*t) := by
      change Real.exp (-t)^2 = Real.exp (-2*t)
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [hzexp]
    linarith
  have hnum : 0 ≤ 2*z*(1-z^2)*Real.sin x := by positivity
  have hnum' : 2*z*(1-z^2)*Real.sin x ≤ 4*t*x := by
    have h1 : z*(1-z^2) ≤ 2*t := by
      calc
        _ ≤ 1*(1-z^2) := mul_le_mul_of_nonneg_right hz1.le hzs
        _ ≤ _ := by simpa using hzpay
    have h2 := mul_le_mul h1 (Real.sin_le hx) hs (by linarith : 0 ≤ 2*t)
    nlinarith only [h2]
  change 0 ≤ carryPhase z x ∧ carryPhase z x ≤ 2*t*x
  rw [carry_identity z x hz.le hz1 hs hc]
  have harg := div_nonneg hnum hdenpos.le
  refine ⟨Real.arctan_nonneg.mpr harg, (arctan_le_argument _ harg).trans ?_⟩
  apply (div_le_iff₀ hdenpos).2
  have hprod := mul_le_mul_of_nonneg_left hden (show 0 ≤ 2*t*x by positivity)
  nlinarith only [hprod, hnum']

end Swarm.BBFM7.PhasePrimitives
