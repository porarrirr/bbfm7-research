import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Exact geometric expansion of the free carry-prefix law. The recurrence
is linear in the number of distinct bases when equal leading bases are
combined. The directed external evaluator also carries the first two
Taylor coefficients of these rational expressions. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.FreeCarryMoments
noncomputable section

def series : List (ℝ × ℝ) → ℕ → ℝ
  | [], _ => 0
  | (c,b)::ts, j => c*b^j+series ts j

def extend (r : ℝ) (eps : ℕ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | (c,b)::ts =>
      (c/(1-b),r)::(-c*b^(eps+1)/(1-b),r*b^2)::extend r eps ts

lemma geom_mul (b : ℝ) (n : ℕ) :
    (1-b)*(∑ j ∈ range n, b^j) = 1-b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,pow_succ]
    ring

lemma geom_eq (b : ℝ) (n : ℕ) (hb : b ≠ 1) :
    (∑ j ∈ range n, b^j) = (1-b^n)/(1-b) := by
  have h := geom_mul b n
  have hn : 1-b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  apply (eq_div_iff hn).2
  simpa only [mul_comm] using h

/-- The exact carry constraint j <= 2*l+eps is retained, including both
parities. No continuous approximation of the carry is used. -/
theorem extend_series (r : ℝ) (eps : ℕ) (ts : List (ℝ × ℝ))
    (hb : ∀ a ∈ ts, a.2 ≠ 1) (l : ℕ) :
    series (extend r eps ts) l =
      r^l*(∑ j ∈ range (2*l+eps+1), series ts j) := by
  induction ts with
  | nil => simp [extend,series]
  | cons a ts ih =>
    rcases a with ⟨c,b⟩
    have hbn : b ≠ 1 := hb (c,b) (by simp)
    have ht : ∀ a ∈ ts, a.2 ≠ 1 := fun a ha => hb a (by simp [ha])
    simp only [extend,series,sum_add_distrib,← Finset.mul_sum,ih ht,geom_eq b _ hbn]
    rw [mul_pow,← pow_mul,show 2*l+eps+1=2*l+(eps+1) by omega,pow_add]
    ring

/-- The finite partition of a signed geometric expansion is exact.
The infinite partition follows by taking n to infinity for 0<b<1. -/
theorem total_series (ts : List (ℝ × ℝ)) (n : ℕ)
    (hb : ∀ a ∈ ts, a.2 ≠ 1) :
    (∑ j ∈ range n, series ts j) =
      (ts.map (fun a => a.1*(1-a.2^n)/(1-a.2))).sum := by
  induction ts with
  | nil => simp [series]
  | cons a ts ih =>
    rcases a with ⟨c,b⟩
    have hbn : b ≠ 1 := hb (c,b) (by simp)
    have ht : ∀ a ∈ ts, a.2 ≠ 1 := fun a ha => hb a (by simp [ha])
    simp only [series,sum_add_distrib,← Finset.mul_sum,geom_eq b _ hbn,
      ih ht,List.map_cons,List.sum_cons ]
    ring

/-- The endpoint a=16/25 of the clipped Gaussian score, for every
nonnegative x=b^2/a. The proof is polynomial and uses no numerical
optimization. -/
theorem clipped_endpoint (x : ℝ) (hx : 0 ≤ x) :
    1-(128/125:ℝ)*x ≤ (125/64:ℝ)*(1-x)*Real.exp (-x/2) := by
  by_cases h : x ≤ 1
  · have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x/2))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 125/64) (sub_nonneg.mpr h))
    have hq : 0 ≤ (125/128:ℝ)*x^2-(30491/16000:ℝ)*x+61/64 := by
      nlinarith only [sq_nonneg (x-(30491/31250:ℝ))]
    nlinarith only [hh,hq]
  · have hx1 : 1 ≤ x := le_of_lt (lt_of_not_ge h)
    let P := 1+x/2+x^2/8+x^3/48
    have he : P ≤ Real.exp (x/2) := by
      have hh := Real.sum_le_exp_of_nonneg (x:=x/2) (div_nonneg hx (by norm_num)) 4
      norm_num [Finset.sum_range_succ,Nat.factorial] at hh
      dsimp [P]
      nlinarith only [hh]
    have hP : P*Real.exp (-x/2) ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos (-x/2)).le
      rw [← Real.exp_add,show x/2+ -x/2=0 by ring,Real.exp_zero] at hh
      exact hh
    have hcoef : 0 ≤ (128/125:ℝ)*x-1 := by linarith
    have hy : 0 ≤ x-1 := sub_nonneg.mpr hx1
    have hpoly : (125/64:ℝ)*(x-1) ≤ ((128/125:ℝ)*x-1)*P := by
      dsimp [P]
      nlinarith only [sq_nonneg (x-1-(5959/40152:ℝ)),
        pow_nonneg hy 3,pow_nonneg hy 4]
    have h1 := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-x/2)).le
    have h2 := mul_le_mul_of_nonneg_left hP hcoef
    nlinarith only [h1,h2]

#print axioms extend_series
#print axioms total_series
#print axioms clipped_endpoint

end
end Swarm.BBFM7.FreeCarryMoments
