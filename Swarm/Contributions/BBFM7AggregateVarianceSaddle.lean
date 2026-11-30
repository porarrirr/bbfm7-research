import BBFM.Binary.Results
import Mathlib.Tactic

namespace Swarm.BBFM7.AggregateVarianceSaddle

/-- The exact geometric excess second-moment constant improves from 1 to 3/4. -/
theorem geometric_second_sharp (p r : ℝ) (hp : 0 ≤ p) (hh : p ≤ 1/2)
    (hr : r = 1 - 2*p*(1-p)) :
    4*p^2*r*(1+r) ≤ 3*(1-r)^2 := by
  have h1 : 0 ≤ 1-2*p := by linarith
  have h2 : 0 ≤ 1+2*p-3*p^2+2*p^3 := by
    nlinarith only [mul_nonneg hp (show 0 ≤ 2-3*p by linarith),
      pow_nonneg hp 3]
  have h3 := mul_nonneg h1 h2
  have h4 : r*(1+r) ≤ 3*(1-p)^2 := by
    rw [hr]
    nlinarith only [h3]
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg p)
  rw [hr] at h5 ⊢
  nlinarith only [h5]

/-- The dyadic probability ratio decays with the preceding stride's tilt. -/
theorem dyadic_ratio_budget (x : ℝ) (hx : 0 ≤ x) :
    4*x*(1+x) ≤ 5*x*(1+x^2) := by
  have h : 4*(1+x) ≤ 5*(1+x^2) := by
    nlinarith only [sq_nonneg (2*x-1), sq_nonneg x]
  have he := mul_le_mul_of_nonneg_left h hx
  nlinarith only [he]

/-- Uniform variance reserve even after both unit deletions and two further
omitted factors in the real-part product telescope. -/
theorem reserve_fraction (N L V V0 loss deletion omitted : ℝ)
    (hN : 65536 ≤ N) (hL : 1 ≤ L)
    (hV : N*L^2/2 ≤ V) (hV0 : (49/50)*V ≤ V0)
    (hloss : loss ≤ V/8) (hdel : deletion ≤ 1/2)
    (homit : omitted ≤ 32*L^2) :
    (5/6)*V ≤ V0-loss-deletion-omitted := by
  have hNL := mul_le_mul_of_nonneg_right hN (sq_nonneg L)
  have hlarge : 32768*L^2 ≤ V := by linarith
  have hL2 : 1 ≤ L^2 := by
    nlinarith only [sq_nonneg (L-1), hL]
  have hsmall : deletion+omitted ≤ V/100 := by
    linarith only [hlarge, hL2, hdel, homit]
  have hv0 : 0 ≤ V := by
    linarith only [hlarge, sq_nonneg L]
  linarith

/-- Scalar payoff from the two real Fourier integrals at the lower cutoff. -/
theorem integral_ratio_small_cutoff (g b d : ℝ) (hg : 6/5 < g)
    (hb : b ≤ g+1/4) (hb' : g-1/4 ≤ b)
    (hd : g-21/20 ≤ d) (hd' : d ≤ g+21/20) :
    0 < b ∧ b/10 ≤ d ∧ d ≤ 3*b := by
  constructor
  · linarith
  constructor <;> linarith

end Swarm.BBFM7.AggregateVarianceSaddle

#print axioms Swarm.BBFM7.AggregateVarianceSaddle.geometric_second_sharp
#print axioms Swarm.BBFM7.AggregateVarianceSaddle.dyadic_ratio_budget
#print axioms Swarm.BBFM7.AggregateVarianceSaddle.reserve_fraction
#print axioms Swarm.BBFM7.AggregateVarianceSaddle.integral_ratio_small_cutoff
