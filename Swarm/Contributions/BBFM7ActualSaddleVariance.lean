import BBFM.Binary.Results
import Mathlib.Tactic

namespace Swarm.BBFM7.ActualSaddleVariance

/-- A geometric tail-ratio estimate bounds the variance, not only the
second moment. The hypotheses are the first two tail-sum bounds. -/
theorem geometric_variance (r mu s : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hm : 0 ≤ mu) (hc : mu ≤ r / (1-r))
    (hs : s ≤ (1+2*(r/(1-r)))*mu) :
    s-mu^2 ≤ r/(1-r)^2 := by
  let A : ℝ := r/(1-r)
  have hA : 0 ≤ A := div_nonneg hr (by linarith)
  have hc' : mu ≤ A := hc
  have hs' : s ≤ (1+2*A)*mu := hs
  have hp := mul_nonneg (sub_nonneg.mpr hc')
    (show 0 ≤ 1+A-mu by linarith)
  have h : s-mu^2 ≤ A*(1+A) := by nlinarith only [hp,hs']
  have he : A*(1+A) = r/(1-r)^2 := by
    dsimp [A]
    field_simp [show (1-r:ℝ) ≠ 0 by linarith]
    <;> ring
  rw [he] at h
  exact h

/-- The conditional variance recursion retains a dimension-free bound
on the standard deviation of the normalized lag. -/
theorem std_step_budget (s v p a rho : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 5/4) (hv : v ≤ 1/2)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hr : 0 ≤ rho) (hr' : rho ≤ 1/2) :
    v+(rho*s+p/4+a/2)^2 ≤ (5/4)^2 := by
  have hprod : rho*s ≤ (1/2)*(5/4) :=
    mul_le_mul hr' hs' hs (by norm_num)
  have hn : 0 ≤ rho*s+p/4+a/2 := by positivity
  have hle : rho*s+p/4+a/2 ≤ 1 := by linarith
  have hsq := mul_nonneg (sub_nonneg.mpr hle)
    (show 0 ≤ 1+(rho*s+p/4+a/2) by linarith)
  nlinarith only [hsq,hv]

/-- Combine the uniform deviation bound with a deterministic row cap
before division by the effective size; no logarithmic stride cutoff. -/
theorem capped_square (X U C N : ℝ) (hN : 0 < N) (hX : 0 ≤ X)
    (hU : X ≤ U) (hC : X ≤ C*N) :
    X^2/N ≤ U*C := by
  have hU0 : 0 ≤ U := hX.trans hU
  have h := mul_le_mul hU hC hX hU0
  apply (div_le_iff₀ hN).2
  nlinarith only [h]

/-- Nonnegative conditional laws permit the conversion of a positive
centered second difference to a relative Turan margin. -/
theorem centered_turan (a b c t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 2)
    (h : t*b ≤ 2*b-a-c) :
    (t/2)*b^2 ≤ b^2-a*c := by
  have hcap : a+c ≤ (2-t)*b := by linarith
  have hsum : 0 ≤ (2-t)*b+(a+c) := by
    linarith only [hcap,add_nonneg ha hc]
  have hsq := mul_nonneg (sub_nonneg.mpr hcap) hsum
  have hfac : (2-t)^2 ≤ 4-2*t := by
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht')]
  have hm := mul_le_mul_of_nonneg_right hfac (sq_nonneg b)
  nlinarith only [hsq,hm,sq_nonneg (a-c)]

end Swarm.BBFM7.ActualSaddleVariance

#print axioms Swarm.BBFM7.ActualSaddleVariance.geometric_variance
#print axioms Swarm.BBFM7.ActualSaddleVariance.std_step_budget
#print axioms Swarm.BBFM7.ActualSaddleVariance.capped_square
#print axioms Swarm.BBFM7.ActualSaddleVariance.centered_turan
