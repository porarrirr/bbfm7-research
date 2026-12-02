import Swarm.Contributions.BBFM7JointGaussianRecoveredDamping
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! Exact shifted Gaussian curvature without differentiating a parameter
inside an integral. Two integrations by parts, using integrability of
the derivative and primitive, suffice. -/

open MeasureTheory Set Finset
open scoped BigOperators

namespace Swarm.BBFM7.ExactShiftedGaussian
open JointGaussianRecoveredDamping
noncomputable section

def gc (d b : ℝ) (r : ℕ) (s : ℝ) : ℝ :=
  s^r * Real.exp (-d*s^2) * Real.cos (b*s)

def gs (d b : ℝ) (r : ℕ) (s : ℝ) : ℝ :=
  s^r * Real.exp (-d*s^2) * Real.sin (b*s)

lemma gc_integrable {d : ℝ} (hd : 0 < d) (b : ℝ) (r : ℕ) :
    Integrable (gc d b r) := by
  have h : Integrable (fun x : ℝ => x^r * Real.exp (-d*x^2)) := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq hd (s := (r:ℝ))
        (by linarith only [Nat.cast_nonneg (α := ℝ) r])
  apply h.mono
  · unfold gc
    fun_prop
  · apply ae_of_all
    intro x
    simp only [gc, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (Real.abs_cos_le_one _)

lemma gs_integrable {d : ℝ} (hd : 0 < d) (b : ℝ) (r : ℕ) :
    Integrable (gs d b r) := by
  have h : Integrable (fun x : ℝ => x^r * Real.exp (-d*x^2)) := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq hd (s := (r:ℝ))
        (by linarith only [Nat.cast_nonneg (α := ℝ) r])
  apply h.mono
  · unfold gs
    fun_prop
  · apply ae_of_all
    intro x
    simp only [gs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (Real.abs_sin_le_one _)

/-- The real part of the pinned Mathlib full-line complex Gaussian
transform. No differentiating a parameter under the integral. -/
theorem full_zero {d : ℝ} (hd : 0 < d) (b : ℝ) :
    (∫ s : ℝ, gc d b 0 s) =
      Real.sqrt (Real.pi/d) * Real.exp (-b^2/(4*d)) := by
  let f : ℝ → ℂ := fun x =>
    Complex.exp (Complex.I*(b:ℂ)*(x:ℂ)) * Complex.exp (-(d:ℂ)*(x:ℂ)^2)
  have hdC : 0 < (d:ℂ).re := by simpa using hd
  have hf : Integrable f := by
    have h := integrable_cexp_quadratic hdC (Complex.I*(b:ℂ)) 0
    convert h using 1
    funext x
    dsimp [f]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hF := fourierIntegral_gaussian hdC (b:ℂ)
  change (∫ x, f x) = _ at hF
  have hreal (x : ℝ) : (f x).re = gc d b 0 x := by
    dsimp [f, gc]
    have h1 : Complex.I*(b:ℂ)*(x:ℂ) =
        ((b*x:ℝ):ℂ)*Complex.I := by push_cast; ring
    have h2 : -(d:ℂ)*(x:ℂ)^2 = ((-d*x^2:ℝ):ℂ) := by push_cast; ring
    rw [h1,h2,← Complex.ofReal_exp,Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hR : (Real.pi/(d:ℂ))^(1/2:ℂ) *
        Complex.exp (-(b:ℂ)^2/(4*(d:ℂ))) =
      ((Real.sqrt (Real.pi/d)*Real.exp (-b^2/(4*d)):ℝ):ℂ) := by
    rw [Complex.ofReal_mul, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hd.le),
      Complex.ofReal_exp]
    push_cast
    norm_num
  rw [hR] at hF
  have h := congrArg Complex.re hF
  have hre : (∫ x, (f x).re) = (∫ x, f x).re :=
    Complex.reCLM.integral_comp_comm hf
  rw [← hre, Complex.ofReal_re] at h
  simpa only [hreal] using h

lemma deriv_sin_zero (d b s : ℝ) :
    HasDerivAt (gs d b 0) (b*gc d b 0 s-2*d*gs d b 1 s) s := by
  have h0 := (hasDerivAt_id s).pow 2
  have h1 := (h0.const_mul (-d)).exp
  have h2 := ((hasDerivAt_id s).const_mul b).sin
  have h := h1.mul h2
  have heq : gs d b 0 = (fun x => Real.exp (-d * (id ^ 2) x)) * fun x => Real.sin (b * id x) := by
    funext x; simp [gs]
  rw [heq]
  refine h.congr_deriv ?_
  simp [gc, gs]
  ring

lemma deriv_cos_one (d b s : ℝ) :
    HasDerivAt (gc d b 1)
      (gc d b 0 s-b*gs d b 1 s-2*d*gc d b 2 s) s := by
  have h0 := (hasDerivAt_id s).pow 2
  have h1 := (h0.const_mul (-d)).exp
  have h2 := ((hasDerivAt_id s).const_mul b).cos
  have h := ((hasDerivAt_id s).mul h1).mul h2
  have heq : gc d b 1 = (id * fun x => Real.exp (-d * (id ^ 2) x)) * fun x => Real.cos (b * id x) := by
    funext x; simp [gc]
  rw [heq]
  refine h.congr_deriv ?_
  simp [gc, gs]
  ring

/-- Integration by parts gives the first signed moment, with no
assumption on boundary values: the Mathlib FTC proves their limits
from the integrability of the primitive and its derivative. -/
lemma full_sin_one {d : ℝ} (hd : 0 < d) (b : ℝ) :
    2*d*(∫ s : ℝ, gs d b 1 s) = b*(∫ s : ℝ, gc d b 0 s) := by
  have h1 := (gc_integrable hd b 0).const_mul b
  have h2 := (gs_integrable hd b 1).const_mul (2*d)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => deriv_sin_zero d b x) (h1.sub h2) (gs_integrable hd b 0)
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul] at h
  linarith only [h]

lemma full_cos_two {d : ℝ} (hd : 0 < d) (b : ℝ) :
    2*d*(∫ s : ℝ, gc d b 2 s) =
      (∫ s : ℝ, gc d b 0 s)-b*(∫ s : ℝ, gs d b 1 s) := by
  have h1 := gc_integrable hd b 0
  have h2 := (gs_integrable hd b 1).const_mul b
  have h3 := (gc_integrable hd b 2).const_mul (2*d)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => deriv_cos_one d b x) ((h1.sub h2).sub h3)
    (gc_integrable hd b 1)
  have h12 : Integrable (fun x => gc d b 0 x - b * gs d b 1 x) := h1.sub h2
  have hsub1 := integral_sub h12 h3
  have hsub2 := integral_sub h1 h2
  rw [h] at hsub1
  rw [integral_const_mul] at hsub1
  rw [integral_const_mul] at hsub2
  linarith only [hsub1, hsub2]

/-- Exact, signed, half-line Gaussian curvature, in the same
normalization as #344. Valid even when the right hand side is negative. -/
theorem half_curvature {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ s : ℝ in Ioi 0, s^2 * Real.exp (-(a/2)*s^2) * Real.cos (b*s)) =
      Real.sqrt (Real.pi/(a/2))/(2*a) *
        (1-b^2/a)*Real.exp (-b^2/(2*a)) := by
  let d := a/2
  have hd : 0 < d := by dsimp [d]; positivity
  have h1 := full_sin_one hd b
  have h2 := full_cos_two hd b
  have h0 := full_zero hd b
  have heven : (∫ s : ℝ, gc d b 2 s) =
      2*(∫ s : ℝ in Ioi 0, gc d b 2 s) := by
    have he : (∫ s : ℝ in Iic 0, gc d b 2 s) =
        ∫ s : ℝ in Ioi 0, gc d b 2 s := by
      calc
        _ = ∫ s : ℝ in Ioi 0, gc d b 2 (-s) := by
          simp [integral_comp_neg_Ioi]
        _ = _ := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
          simp [gc, mul_neg, Real.cos_neg]
    rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi
      (gc_integrable hd b 2),compl_Ioi,he]
    ring
  rw [heven,h0] at h2
  rw [h0] at h1
  change (∫ s : ℝ in Ioi 0, gc d b 2 s) = _
  dsimp [d] at h1 h2 ⊢
  have hA : a ≠ 0 := ha.ne'
  have hs : (∫ s : ℝ, gs (a/2) b 1 s) =
      b*(Real.sqrt (Real.pi/(a/2))*Real.exp (-b^2/(4*(a/2))))/a := by
    apply (eq_div_iff hA).2
    linarith only [h1]
  rw [hs] at h2
  have hex : -b^2/(4*(a/2)) = -b^2/(2*a) := by ring
  rw [hex] at h2
  have h2' : 2 * a * (∫ s : ℝ in Ioi 0, gc (a/2) b 2 s) =
      Real.sqrt (Real.pi / (a / 2)) * (1 - b ^ 2 / a) * Real.exp (-b ^ 2 / (2 * a)) := by
    have hrhs : Real.sqrt (Real.pi / (a / 2)) * (1 - b ^ 2 / a) * Real.exp (-b ^ 2 / (2 * a)) =
        Real.sqrt (Real.pi / (a / 2)) * Real.exp (-b ^ 2 / (2 * a)) -
        b * (b * (Real.sqrt (Real.pi / (a / 2)) * Real.exp (-b ^ 2 / (2 * a))) / a) := by
      field_simp [hA]
    linarith only [h2, hrhs]
  have h2a : (2 * a : ℝ) ≠ 0 := by positivity
  calc
    ∫ s : ℝ in Ioi 0, gc (a / 2) b 2 s
        = (2 * a * ∫ s : ℝ in Ioi 0, gc (a / 2) b 2 s) / (2 * a) := by field_simp [h2a]
    _ = (Real.sqrt (Real.pi / (a / 2)) * (1 - b ^ 2 / a) * Real.exp (-b ^ 2 / (2 * a))) / (2 * a) := by
        rw [h2']
    _ = Real.sqrt (Real.pi / (a / 2)) / (2 * a) * (1 - b ^ 2 / a) * Real.exp (-b ^ 2 / (2 * a)) := by
        ring

/-- Rewrite the exact half-line identity in the elementary r-form
that avoids real powers in the scalar Bernstein argument. -/
theorem half_curvature_r (r b : ℝ) (hr : 0 < r) :
    (∫ s : ℝ in Ioi 0,
      s^2 * Real.exp (-(1/r^2/2)*s^2) * Real.cos (b*s)) =
      Real.sqrt (Real.pi/2)*r^3*(1-b^2*r^2)*
        Real.exp (-(b^2*r^2)/2) := by
  have h := half_curvature (a := 1/r^2) (by positivity) b
  have hs : Real.sqrt (Real.pi/(1/r^2/2)) = 2*r*Real.sqrt (Real.pi/2) := by
    have hsq : Real.pi/(1/r^2/2) = (2*r)^2*(Real.pi/2) := by
      field_simp [hr.ne']
    rw [hsq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  rw [hs] at h
  rw [h]
  have he : -b^2/(2*(1/r^2)) = -(b^2*r^2)/2 := by
    field_simp [hr.ne']
  rw [he]
  field_simp [hr.ne']

/-- The scalar #344 supporting plane now applies to the ACTUAL
Gaussian integral, without any premise about a Fourier identity. -/
theorem integral_supporting_plane (a b : ℝ) (ha : 16/25 ≤ a) :
    Real.sqrt (Real.pi/2)*(1-(3/2)*(a-1)-(13/5)*b^2) ≤
      ∫ s : ℝ in Ioi 0, s^2*Real.exp (-(a/2)*s^2)*Real.cos (b*s) := by
  have ha0 : 0 < a := by linarith
  let r := 1/Real.sqrt a
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : r^2 = 1/a := by
    dsimp [r]
    rw [div_pow,Real.sq_sqrt ha0.le,one_pow]
  have hrbound : r ≤ 5/4 := by
    have hs : (4/5:ℝ) ≤ Real.sqrt a := by
      have hsq := Real.sq_sqrt ha0.le
      have h0 := Real.sqrt_nonneg a
      nlinarith only [ha,hsq,h0]
    dsimp [r]
    exact (div_le_iff₀ (Real.sqrt_pos.2 ha0)).2 (by linarith only [hs])
  have h := joint_gaussian_polynomial_lower r (b^2*r^2) hr.le hrbound
    (by positivity)
  have hmul := (mul_le_mul_of_nonneg_right h
    (show 0 ≤ 1/r^2 by positivity))
  have haeq : a = 1/r^2 := by rw [hr2]; simp
  have hl : ((5/2)*r^2-3/2-(13/5)*(b^2*r^2))*(1/r^2) =
      1-(3/2)*(a-1)-(13/5)*b^2 := by
    rw [haeq]
    field_simp [hr.ne']
    ring
  have hh : r^5*(1-b^2*r^2)*Real.exp (-(b^2*r^2)/2)*(1/r^2) =
      r^3*(1-b^2*r^2)*Real.exp (-(b^2*r^2)/2) := by
    field_simp [hr.ne']
  rw [hl,hh] at hmul
  have hfinal := mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg (Real.pi/2))
  rw [haeq,half_curvature_r r b hr]
  rw [← haeq]
  linarith only [hfinal]

end
end Swarm.BBFM7.ExactShiftedGaussian
