import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
Joint variance/displacement lower bound for the normalized signed Gaussian
curvature, and a convex-secant bound recovering the damping of original
groups. These are scalar inequalities; literal source/path substitution
and exact Gaussian Fourier integration are separate obligations.
-/
namespace Swarm.BBFM7.JointGaussianRecoveredDamping

noncomputable section

private def C (r : ℝ) : ℝ := r^5 - (5/2)*r^2 + 3/2
private def K (r : ℝ) : ℝ := (3/2)*r^5 - 13/5

private theorem C_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ C r := by
  have he : C r = (r-1)^2 * (2*r^3+4*r^2+6*r+3)/2 := by
    unfold C
    ring
  rw [he]
  positivity

-- Homogeneous Bernstein expansion on [11/10,5/4]. Its coefficients
-- are exact integers; the interval proof uses only ring and positivity.
private def bernstein (u v : ℝ) : ℝ :=
  393489453125*u^10 +
  45519367187500*u^9*v +
  337730414062500*u^8*v^2 +
  1128868125000000*u^7*v^3 +
  2183339122500000*u^6*v^4 +
  2670784612560000*u^5*v^5 +
  2125872358800000*u^4*v^6 +
  1088537946240000*u^3*v^7 +
  338908137120000*u^2*v^8 +
  55830571904000*u*v^9 +
  3297100936192*v^10

private theorem bernstein_nonneg (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ bernstein u v := by
  unfold bernstein
  positivity

private theorem discriminant_nonneg (r : ℝ) (hl : 11/10 ≤ r)
    (hu : r ≤ 5/4) :
    0 ≤ 2*r^5*C r - (K r)^2 := by
  have hb := bernstein_nonneg (r-11/10) (5/4-r)
    (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have he : (2*r^5*C r - (K r)^2) * (3/20)^10 * 40960000000000 =
      3 * bernstein (r-11/10) (5/4-r) := by
    unfold C K bernstein
    ring
  have hn : 0 ≤ (2*r^5*C r - (K r)^2) * (3/20)^10 * 40960000000000 := by
    rw [he]
    positivity
  linarith only [hn]

private theorem quadratic_nonneg (r x : ℝ) (hr : 0 ≤ r)
    (hu : r ≤ 5/4) (hx : 0 ≤ x) :
    0 ≤ C r - K r*x + r^5*x^2/2 := by
  by_cases hl : r ≤ 11/10
  · have hp : r^5 ≤ (11/10 : ℝ)^5 := by gcongr
    have hk : K r ≤ 0 := by
      unfold K
      norm_num at hp
      linarith only [hp]
    have hc := C_nonneg r hr
    have hm := mul_nonneg (neg_nonneg.mpr hk) hx
    have hq : 0 ≤ r^5*x^2/2 := by positivity
    linarith only [hc, hm, hq]
  · have hd := discriminant_nonneg r (le_of_not_ge hl) hu
    have hs := sq_nonneg (r^5*x-K r)
    have he : 2*r^5*(C r - K r*x + r^5*x^2/2) =
        (r^5*x-K r)^2 + (2*r^5*C r-(K r)^2) := by ring
    have hp : 0 < 2*r^5 := by
      have : 0 < r := by linarith only [not_le.mp hl]
      positivity
    by_contra! h
    have hn := mul_neg_of_pos_of_neg hp h
    rw [he] at hn
    linarith only [hd, hs, hn]

/-- Put r=1/sqrt(a) and x=b^2/a. The bound improves the separate
minimum-variance phase charge and remains valid even when x > 1. -/
theorem joint_gaussian_polynomial_lower (r x : ℝ)
    (hr : 0 ≤ r) (hu : r ≤ 5/4) (hx : 0 ≤ x) :
    (5/2)*r^2 - 3/2 - (13/5)*x ≤
      r^5 * (1-x) * Real.exp (-x/2) := by
  by_cases hsmall : x ≤ 1
  · have hq := quadratic_nonneg r x hr hu hx
    have hpoly : (5/2)*r^2-3/2-(13/5)*x ≤
        r^5*(1-x)*(1-x/2) := by
      unfold C K at hq
      linarith only [hq]
    have he : 1-x/2 ≤ Real.exp (-x/2) := by
      linarith only [Real.add_one_le_exp (-x/2)]
    have hn : 0 ≤ r^5*(1-x) := by
      exact mul_nonneg (pow_nonneg hr _) (sub_nonneg.mpr hsmall)
    exact hpoly.trans (mul_le_mul_of_nonneg_left he hn)
  · have hx1 : 1 ≤ x := le_of_not_ge hsmall
    have hexp : (3/2 : ℝ) ≤ Real.exp (x/2) := by
      linarith only [Real.add_one_le_exp (x/2), hx1]
    have hmul : Real.exp (-x/2) * Real.exp (x/2) = 1 := by
      rw [← Real.exp_add, show -x/2+x/2 = 0 by ring, Real.exp_zero]
    have he := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-x/2)).le
    have he' : Real.exp (-x/2) ≤ 2/3 := by
      linarith only [he, hmul]
    have hpow : r^5 ≤ (5/4 : ℝ)^5 := by gcongr
    have hsq : r^2 ≤ (5/4 : ℝ)^2 := by gcongr
    have hk : (2/3)*r^5 ≤ 13/5 := by
      norm_num at hpow
      linarith only [hpow]
    have hbase : (5/2)*r^2 - 3/2 - 13/5 ≤ 0 := by
      norm_num at hsq
      linarith only [hsq]
    have hm := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hx1)
    have hpoly : (5/2)*r^2-3/2-(13/5)*x ≤ r^5*(1-x)*(2/3) := by
      linarith only [hm, hbase]
    have hn : r^5*(1-x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr _) (sub_nonpos.mpr hx1)
    exact hpoly.trans (mul_le_mul_of_nonpos_left he' hn)

theorem exp_secant (x y t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp ((1-t)*x+t*y) ≤ (1-t)*Real.exp x+t*Real.exp y := by
  simpa only [smul_eq_mul] using
    (convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y)
      (sub_nonneg.mpr ht1) ht0 (by ring : 1-t+t=1))

/-- If t is the fraction of merged groups, recovering a nonnegative
original-group reserve d gives this pointwise upper bound on damping.
Taking the finite normalized actual-path expectation then uses only E t,
not independence of t from any other path variable. -/
theorem recovered_damping_secant (d t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-d*(1-t)) ≤ Real.exp (-d)+(1-Real.exp (-d))*t := by
  have h := exp_secant (-d) 0 t ht0 ht1
  rw [Real.exp_zero] at h
  convert h using 1 <;> ring

end
end Swarm.BBFM7.JointGaussianRecoveredDamping
