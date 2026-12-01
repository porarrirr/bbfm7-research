import Swarm.Contributions.BBFM7OuterDependentMoments

/-! A derivative-free clipped Gaussian plane, with exact rational
polynomial certificates. The reference scale may be decreased
continuously to the literal deterministic reserve. -/
open MeasureTheory Set
namespace Swarm.BBFM7.ActualRescaledGaussian
open ExactShiftedGaussian

noncomputable section
set_option maxHeartbeats 2000000

lemma tangent_fifth (r : ℝ) (hr : 0 ≤ r) :
    (5/2)*r^2-3/2 ≤ r^5 := by
  have h : 0 ≤ (r-1)^2*(r^3+2*r^2+3*r+3/2) := by positivity
  have he : r^5-(5/2)*r^2+3/2 =
      (r-1)^2*(r^3+2*r^2+3*r+3/2) := by ring
  linarith only [h,he]

lemma exp_quadratic (x : ℝ) (hx : 0 ≤ x) :
    1+x/2+3*x^2/32 ≤ Real.exp (x/2) := by
  have h := Real.add_one_le_exp (x/8)
  have hp : (1+x/8)^4 ≤ (Real.exp (x/8))^4 :=
    pow_le_pow_left₀ (by linarith) (by linarith only [h]) 4
  have h2 : Real.exp (x/8)*Real.exp (x/8)=Real.exp (x/4) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  have h4 : (Real.exp (x/8))^4=Real.exp (x/2) := by
    calc
      _ = (Real.exp (x/8)*Real.exp (x/8))*
          (Real.exp (x/8)*Real.exp (x/8)) := by ring
      _ = Real.exp (x/4)*Real.exp (x/4) := by rw [h2]
      _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring
  rw [h4] at hp
  have he : (1+x/8)^4-(1+x/2+3*x^2/32)=x^3/128+x^4/4096 := by ring
  have hn : 0 ≤ x^3/128+x^4/4096 := by positivity
  linarith only [hp,he,hn]

/-- For positive cosine curvature, the lower polynomial is affine in
r^2, so two scalar endpoint quadratics suffice. No derivative or
partition of the (r,x) rectangle is needed. -/
lemma small_plane_poly (r x : ℝ) (hr : 1 ≤ r) (hr1 : r ≤ 5/4)
    (hx : 0 ≤ x) :
    r^2-(8/5)*x ≤ ((5/2)*r^2-3/2)*(1-x)*(1-x/2) := by
  have h0 : 0 ≤ x/10+x^2/2 := by positivity
  have h1 : 0 ≤ (77/64:ℝ)*x^2-(643/320)*x+27/32 := by
    nlinarith only [sq_nonneg (770*x-643)]
  have hr2 : 1 ≤ r^2 := by nlinarith only [sq_nonneg (r-1),hr]
  have hr3 : r^2 ≤ (25/16:ℝ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr1)
      (show 0 ≤ 5/4+r by linarith)]
  let t := (r^2-1)*16/9
  have ht : 0 ≤ t := by dsimp [t]; linarith only [hr2]
  have ht1 : t ≤ 1 := by dsimp [t]; linarith only [hr3]
  have he : ((5/2)*r^2-3/2)*(1-x)*(1-x/2)-r^2+(8/5)*x =
      (1-t)*(x/10+x^2/2)+t*((77/64)*x^2-(643/320)*x+27/32) := by
    dsimp [t]; ring
  have hn := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) h0)
    (mul_nonneg ht h1)
  linarith only [he,hn]

/-- On the negative branch, an elementary lower exponential
polynomial suffices. The shifted cubic is the sum of a nonnegative
monomial and a quadratic with negative discriminant. -/
lemma large_plane_poly (x : ℝ) (hx : 1 ≤ x) :
    (3125/1024)*(x-1) ≤ ((8/5)*x-25/16)*(1+x/2+3*x^2/32) := by
  let y := x-1
  have hy : 0 ≤ y := sub_nonneg.mpr hx
  have hq : 0 ≤ (565/512:ℝ)*y^2-(2437/5120)*y+153/2560 := by
    nlinarith only [sq_nonneg (11300*y-2437)]
  have he : ((8/5)*x-25/16)*(1+x/2+3*x^2/32)-(3125/1024)*(x-1) =
      3*y^3/20+((565/512)*y^2-(2437/5120)*y+153/2560) := by
    dsimp [y]; ring
  have hn : 0 ≤ 3*y^3/20 := by positivity
  linarith only [he,hq,hn]

lemma signed_tangent (x : ℝ) (hx : 0 ≤ x) :
    1-(3/2)*x ≤ (1-x)*Real.exp (-x/2) := by
  by_cases h : x ≤ 1
  · have he : 1-x/2 ≤ Real.exp (-x/2) := by
      linarith only [Real.add_one_le_exp (-x/2)]
    have hh := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h)
    nlinarith only [hh,sq_nonneg x]
  · have hx1 : 1 ≤ x := le_of_not_ge h
    have he : Real.exp (-x/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hh := mul_le_mul_of_nonpos_left he (sub_nonpos.mpr hx1)
    linarith only [hh,hx]

/-- The complete clipped supporting plane in polynomial coordinates.
The r=1 boundary is shared by both analytic branches. -/
theorem clipped_polynomial_plane (r x : ℝ) (hr : 0 ≤ r)
    (hr1 : r ≤ 5/4) (hx : 0 ≤ x) :
    r^2-(3/2)*max 0 (1-r^2)-(8/5)*x ≤
      r^5*(1-x)*Real.exp (-x/2) := by
  by_cases h : r ≤ 1
  · have hs : r^2 ≤ 1 := by nlinarith only
      [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+r by linarith)]
    have hp : r^5 ≤ 1 := by
      calc
        r^5 ≤ (1:ℝ)^5 := pow_le_pow_left₀ hr h 5
        _ = 1 := by norm_num
    rw [max_eq_right (sub_nonneg.mpr hs)]
    have ht := tangent_fifth r hr
    have h1 := mul_le_mul_of_nonneg_left (signed_tangent x hx)
      (pow_nonneg hr 5)
    have h2 := mul_nonneg (sub_nonneg.mpr hp) hx
    nlinarith only [ht,h1,h2,hx]
  · have hrlo : 1 ≤ r := le_of_not_ge h
    have hs : 1 ≤ r^2 := by nlinarith only [sq_nonneg (r-1),hrlo]
    rw [max_eq_left (sub_nonpos.mpr hs)]
    by_cases hsmall : x ≤ 1
    · have ht := tangent_fifth r hr
      have he : 1-x/2 ≤ Real.exp (-x/2) := by
        linarith only [Real.add_one_le_exp (-x/2)]
      have hprod := mul_le_mul_of_nonneg_right ht
        (mul_nonneg (sub_nonneg.mpr hsmall) (show 0 ≤ 1-x/2 by linarith))
      have hlast := mul_le_mul_of_nonneg_left he
        (mul_nonneg (pow_nonneg hr 5) (sub_nonneg.mpr hsmall))
      have hpoly := small_plane_poly r x hrlo hr1 hx
      linarith only [hprod,hlast,hpoly]
    · have hx1 : 1 ≤ x := le_of_not_ge hsmall
      have hs2 : r^2 ≤ 25/16 := by nlinarith only
        [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ 5/4+r by linarith)]
      have hp : r^5 ≤ 3125/1024 := by
        have hp' := pow_le_pow_left₀ hr hr1 5
        norm_num at hp' ⊢
        exact hp'
      have hcoef : 0 ≤ (8/5)*x-25/16 := by linarith
      have h1 := mul_le_mul_of_nonneg_left (exp_quadratic x hx) hcoef
      have h2 := (large_plane_poly x hx1).trans h1
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-x/2)).le
      have he : Real.exp (x/2)*Real.exp (-x/2)=1 := by
        rw [←Real.exp_add,show x/2+ -x/2=0 by ring,Real.exp_zero]
      have he' : ((8/5)*x-25/16)*Real.exp (x/2)*Real.exp (-x/2)=
          (8/5)*x-25/16 := by rw [mul_assoc,he,mul_one]
      rw [he'] at h3
      have h4 := mul_le_mul_of_nonneg_right hp
        (mul_nonneg (sub_nonneg.mpr hx1) (Real.exp_pos _).le)
      linarith only [hs2,h3,h4]

lemma clipped_plane_r (r b : ℝ) (hr : 0 < r) (hr1 : r ≤ 5/4) :
    1-(3/2)*max 0 (1/r^2-1)-(8/5)*b^2 ≤
      r^3*(1-b^2*r^2)*Real.exp (-(b^2*r^2)/2) := by
  have h := clipped_polynomial_plane r (b^2*r^2) hr.le hr1 (by positivity)
  have hm : max 0 (1/r^2-1)*r^2=max 0 (1-r^2) := by
    have he : (1/r^2-1)*r^2=1-r^2 := by field_simp [hr.ne']; ring
    by_cases h1 : r^2 ≤ 1
    · have hp : 0 ≤ 1/r^2-1 := by
        have hh := (le_div_iff₀ (show 0<r^2 by positivity)).2
          (show 1*r^2≤1 by linarith)
        linarith only [hh]
      rw [max_eq_right hp,max_eq_right (sub_nonneg.mpr h1),he]
    · have hn : 1 ≤ r^2 := le_of_not_ge h1
      have hp : 1/r^2-1 ≤ 0 := by
        have hh := (div_le_iff₀ (show 0<r^2 by positivity)).2
          (show 1≤1*r^2 by linarith)
        linarith only [hh]
      rw [max_eq_left hp,max_eq_left (sub_nonpos.mpr hn),zero_mul]
  apply le_of_mul_le_mul_right _ (show 0<r^2 by positivity)
  have he : (1-(3/2)*max 0 (1/r^2-1)-(8/5)*b^2)*r^2 =
      r^2-(3/2)*max 0 (1-r^2)-(8/5)*(b^2*r^2) := by
    rw [sub_mul,sub_mul,one_mul,mul_assoc,hm]
    ring
  rw [he]
  convert h using 1 <;> ring

/-- Rescale the reference variance by any positive c. The exact
half-line transform proves this identity directly, so there is
no signed change-of-variable integrability obligation. -/
theorem rescaled_integral_plane (a b c : ℝ) (hc : 0 < c)
    (ha : (16/25)*c ≤ a) :
    Real.sqrt (Real.pi/2)/(c*Real.sqrt c)*
      (1-(3/2)*max 0 (a/c-1)-(8/5)*(b^2/c)) ≤
      ∫ s : ℝ in Ioi 0, gc (a/2) b 2 s := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  let R := 1/Real.sqrt a
  let r := R*Real.sqrt c
  let B := b/Real.sqrt c
  have hR : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hR2 : R^2=1/a := by
    dsimp [R]; rw [div_pow,Real.sq_sqrt ha0.le,one_pow]
  have hr2 : r^2=c/a := by
    dsimp [r]; rw [mul_pow,hR2,Real.sq_sqrt hc.le]; ring
  have hr2b : r^2 ≤ 25/16 := by
    rw [hr2]
    apply (div_le_iff₀ ha0).2
    linarith only [ha]
  have hrb : r ≤ 5/4 := by
    by_contra! h
    have hn := mul_pos (sub_pos.mpr h) (show 0 < r+5/4 by linarith)
    nlinarith only [hr2b,hn]
  have hb2 : B^2=b^2/c := by
    dsimp [B]; rw [div_pow,Real.sq_sqrt hc.le]
  have hx : B^2*r^2=b^2*R^2 := by
    rw [hb2,hr2,hR2]
    field_simp [hc.ne',ha0.ne']
  have hA : 1/r^2-1=a/c-1 := by rw [hr2]; field_simp [hc.ne',ha0.ne']
  have hr3 : r^3=R^3*(c*Real.sqrt c) := by
    dsimp [r]
    have hs := Real.sq_sqrt hc.le
    calc
      _ = R^3*((Real.sqrt c)^2*Real.sqrt c) := by ring
      _ = _ := by rw [hs]
  have h := clipped_plane_r r B hr hrb
  rw [hA,hx,hb2,hr3] at h
  have hscale : 0 < c*Real.sqrt c := by positivity
  have hh := mul_le_mul_of_nonneg_left h
    (show 0 ≤ Real.sqrt (Real.pi/2)/(c*Real.sqrt c) by positivity)
  have he : a=1/R^2 := by rw [hR2]; simp
  rw [he]
  change _ ≤ ∫ s : ℝ in Ioi 0,
      s^2*Real.exp (-(1/R^2/2)*s^2)*Real.cos (b*s)
  rw [half_curvature_r R b hR]
  rw [←he]
  calc
    _ ≤ (Real.sqrt (Real.pi/2)/(c*Real.sqrt c))*
      (R^3*(c*Real.sqrt c)*(1-b^2*R^2)*Real.exp (-(b^2*R^2)/2)) := hh
    _ = _ := by field_simp [hscale.ne']; ring

end
end Swarm.BBFM7.ActualRescaledGaussian

#print axioms Swarm.BBFM7.ActualRescaledGaussian.clipped_polynomial_plane
#print axioms Swarm.BBFM7.ActualRescaledGaussian.rescaled_integral_plane
