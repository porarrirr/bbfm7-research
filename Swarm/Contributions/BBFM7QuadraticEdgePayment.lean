import BBFM.Binary.Results
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.QuadraticEdgePayment

/-- Pay the adverse *second difference* of a shifted binomial triple
rather than both neighboring coefficients independently. This includes
the boundary case where the middle and right coefficients vanish. -/
theorem squared_adverse (a b c r t z : ℝ)
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c)
    (_hr : 0 ≤ r) (ht : 0 ≤ t) (_hz : 0 ≤ z)
    (h1 : t*b = r*a) (h2 : (t+1)*c ≤ r*b) :
    t^2*(a+z^2*c-2*z*b) ≤ a*(t-z*r)^2 := by
  have htc : t*c ≤ r*b := by linarith only [h2, hc]
  have htc' := mul_le_mul_of_nonneg_left htc ht
  have hrh := congrArg (fun x : ℝ => r*x) h1
  have hh : t^2*c ≤ r^2*a := by nlinarith only [htc', hrh]
  have hpay := mul_le_mul_of_nonneg_left hh (sq_nonneg z)
  have he : t^2*b = t*r*a := by
    calc
      t^2*b = t*(t*b) := by ring
      _ = t*(r*a) := by rw [h1]
      _ = t*r*a := by ring
  have hzhe := congrArg (fun x : ℝ => 2*z*x) he
  nlinarith only [hpay, hzhe]

/-- Literal binomial coefficient version, with truncated natural subtraction.
It is valid for every row and includes all support endpoints. -/
theorem choose_adverse (n k : ℕ) (hk : 1 ≤ k) (z : ℝ) (hz : 0 ≤ z) :
    (k : ℝ)^2 *
      ((n.choose (k-1) : ℝ) + z^2*(n.choose (k+1) : ℝ) -
        2*z*(n.choose k : ℝ)) ≤
    (n.choose (k-1) : ℝ)*((k : ℝ)-z*((n-(k-1) : ℕ) : ℝ))^2 := by
  have h1n := Nat.choose_succ_right_eq n (k-1)
  rw [show k-1+1 = k by omega] at h1n
  have h1 : (k : ℝ)*(n.choose k : ℝ) =
      ((n-(k-1) : ℕ) : ℝ)*(n.choose (k-1) : ℝ) := by
    exact_mod_cast (show k*n.choose k = (n-(k-1))*n.choose (k-1) by
      calc
        _ = n.choose k*k := Nat.mul_comm _ _
        _ = n.choose (k-1)*(n-(k-1)) := h1n
        _ = _ := Nat.mul_comm _ _)
  have h2n := Nat.choose_succ_right_eq n k
  have h2 : ((k : ℝ)+1)*(n.choose (k+1) : ℝ) =
      ((n-k : ℕ) : ℝ)*(n.choose k : ℝ) := by
    exact_mod_cast (show (k+1)*n.choose (k+1) = (n-k)*n.choose k by
      calc
        _ = n.choose (k+1)*(k+1) := Nat.mul_comm _ _
        _ = n.choose k*(n-k) := h2n
        _ = _ := Nat.mul_comm _ _)
  have hr : ((n-k : ℕ) : ℝ) ≤ ((n-(k-1) : ℕ) : ℝ) := by
    exact_mod_cast (show n-k ≤ n-(k-1) by omega)
  apply squared_adverse _ _ _ _ _ _ (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) hz h1
  rw [h2]
  exact mul_le_mul_of_nonneg_right hr (by positivity)

/-- The binomial second-difference estimate survives arbitrary nonnegative
weights. Crucially, no log-concavity of the weights is assumed here. -/
theorem weighted_choose_adverse {ι : Type*} (s : Finset ι)
    (n : ι → ℕ) (w : ι → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (z : ℝ) (hz : 0 ≤ z) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (k : ℝ)^2 * (∑ i ∈ s, w i *
      (((n i).choose (k-1) : ℝ) + z^2*((n i).choose (k+1) : ℝ) -
        2*z*((n i).choose k : ℝ))) ≤
    ∑ i ∈ s, w i*((n i).choose (k-1) : ℝ)*
      ((k : ℝ)-z*((n i-(k-1) : ℕ) : ℝ))^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    _ = w i*((k : ℝ)^2 *
        (((n i).choose (k-1) : ℝ) + z^2*((n i).choose (k+1) : ℝ) -
          2*z*((n i).choose k : ℝ))) := by ring
    _ ≤ w i*(((n i).choose (k-1) : ℝ)*
        ((k : ℝ)-z*((n i-(k-1) : ℕ) : ℝ))^2) :=
      mul_le_mul_of_nonneg_left (choose_adverse (n i) k hk z hz) (hw i hi)
    _ = _ := by ring

/-- Convert a direct tilted arithmetic curvature bound to a relative
Turan margin. Here t is the inverse edge index scale. -/
theorem quadratic_edge_margin (a b c t : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : (t/5)*b ≤ 2*b-a-c) :
    (t/6)*b^2 ≤ b^2-a*c := by
  have hcap : a+c ≤ (2-t/5)*b := by linarith only [h]
  have hsum : 0 ≤ (2-t/5)*b + (a+c) := by
    linarith only [hcap, add_nonneg ha hc]
  have hsq := mul_nonneg (sub_nonneg.mpr hcap) hsum
  have hsc : (2-t/5)^2 ≤ 4-4*t/6 := by
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht'), ht]
  have hm := mul_le_mul_of_nonneg_right hsc (sq_nonneg b)
  nlinarith only [hsq, hm, sq_nonneg (a-c)]

/-- If conditional tails contract geometrically, the second factorial
moment is controlled by the first; this is the ensuing sharp variance
bound. The proof deliberately avoids replacing variance by raw L2 mass. -/
theorem geometric_variance_cap (mu second a : ℝ)
    (_hm : 0 ≤ mu) (hma : mu ≤ a) (h2 : second ≤ (1+2*a)*mu) :
    second-mu^2 ≤ a*(a+1) := by
  have h := mul_nonneg (sub_nonneg.mpr hma)
    (show 0 ≤ a-mu+1 by linarith)
  nlinarith only [h, h2]

/-- Uniform invariant for the actual centered lag variance recursion. -/
theorem centered_lag_uniform (rho p s : ℝ)
    (hr : 0 ≤ rho) (hr' : rho ≤ 1/2)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (hs : 0 ≤ s) (hs' : s ≤ 5/4) :
    1/2+(rho*s+p/4+1/4)^2 ≤ (5/4)^2 := by
  have hprod := mul_le_mul hr' hs' hs (by norm_num : (0:ℝ) ≤ 1/2)
  have hlow : 0 ≤ rho*s+p/4+1/4 := by positivity
  have hhigh : rho*s+p/4+1/4 ≤ 1 := by linarith
  have hsq := mul_nonneg (sub_nonneg.mpr hhigh)
    (show 0 ≤ 1+(rho*s+p/4+1/4) by linarith)
  nlinarith only [hsq]

end Swarm.BBFM7.QuadraticEdgePayment

#print axioms Swarm.BBFM7.QuadraticEdgePayment.choose_adverse
#print axioms Swarm.BBFM7.QuadraticEdgePayment.weighted_choose_adverse
#print axioms Swarm.BBFM7.QuadraticEdgePayment.quadratic_edge_margin
#print axioms Swarm.BBFM7.QuadraticEdgePayment.geometric_variance_cap
#print axioms Swarm.BBFM7.QuadraticEdgePayment.centered_lag_uniform
