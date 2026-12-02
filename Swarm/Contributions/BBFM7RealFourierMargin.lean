import BBFM.Binary.Results
import Mathlib.Tactic

namespace Swarm.BBFM7.RealFourierMargin

/-- Sharp enough geometric first-moment budget for the literal lag law. -/
theorem geometric_first (p r : ℝ) (_hp : 0 ≤ p) (hh : p ≤ 1/2)
    (hr : r = 1-2*p*(1-p)) : p*r ≤ (1-r)/2 := by
  subst r
  nlinarith only [mul_nonneg (sq_nonneg p) (show 0 ≤ 1-2*p by linarith)]

/-- Second-moment budget for the same geometric law. -/
theorem geometric_second (p r : ℝ) (hp : 0 ≤ p) (hh : p ≤ 1/2)
    (hr : r = 1-2*p*(1-p)) : p^2*r*(1+r) ≤ (1-r)^2 := by
  have hr0 : 0 ≤ r := by rw [hr]; nlinarith [sq_nonneg (p-1/2)]
  have hr1 : r ≤ 1-p := by
    rw [hr]
    nlinarith only [mul_nonneg hp (show 0 ≤ 1-2*p by linarith)]
  have h2 : r*(1+r) ≤ 2*(1-p) := by
    calc
      r*(1+r) ≤ (1-p)*2 :=
        mul_le_mul hr1 (by linarith) (by linarith) (by linarith)
      _ = _ := by ring
  have h3 : 2*(1-p) ≤ 4*(1-p)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-p by linarith)
      (show 0 ≤ 1-2*p by linarith)]
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (sq_nonneg p)
  rw [hr] at h4 ⊢
  nlinarith only [h4]

/-- The two even Fourier integrals suffice: a separate first-derivative
estimate is unnecessary for the direct Turan margin. -/
theorem integral_ratio (g b d : ℝ) (hg : 6/5 ≤ g)
    (hb : b ≤ g+1/10) (hd : g-9/20 ≤ d) :
    (4/7)*b ≤ d := by
  linarith

/-- Convert an explicit centered second-difference bound into a relative
Turan bound. Here t is the inverse reference variance. -/
theorem centered_gap (a b c t : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (h : (4/7*t)*b ≤ 2*b-a-c) :
    (t/2)*b^2 ≤ b^2-a*c := by
  have hcap : a+c ≤ (2-4/7*t)*b := by linarith only [h]
  have hsum : 0 ≤ (2-4/7*t)*b + (a+c) := by
    linarith only [hcap, add_nonneg ha hc]
  have hsq := mul_nonneg (sub_nonneg.mpr hcap) hsum
  have hsc : (2-4/7*t)^2 ≤ 4-2*t := by
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht'), ht]
  have hm := mul_le_mul_of_nonneg_right hsc (sq_nonneg b)
  nlinarith only [hsq, hm, sq_nonneg (a-c)]

/-- The positive-core edge envelope has enough reserve for an explicit
relative margin, not merely a strict inequality. -/
theorem core_edge_scalar (u t : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (ht : 0 ≤ t) (h : 32*t ≤ u) :
    0 ≤ 1-5*t ∧ 1-u ≤ (1-u/2)*(1-5*t)^2 := by
  constructor
  · linarith
  · have h1 : 1-10*t ≤ (1-5*t)^2 := by
      nlinarith only [sq_nonneg t]
    have h2 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ 1-u/2 by linarith)
    have h3 : 1-u ≤ (1-u/2)*(1-10*t) := by
      nlinarith only [h, hu, mul_nonneg hu ht]
    exact h3.trans h2

end Swarm.BBFM7.RealFourierMargin

#print axioms Swarm.BBFM7.RealFourierMargin.geometric_first
#print axioms Swarm.BBFM7.RealFourierMargin.geometric_second
#print axioms Swarm.BBFM7.RealFourierMargin.integral_ratio
#print axioms Swarm.BBFM7.RealFourierMargin.centered_gap
#print axioms Swarm.BBFM7.RealFourierMargin.core_edge_scalar
