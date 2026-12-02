import BBFM.Binary.Results
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# BBFM7: exact uniform masks and local curvature payment

Algebraic candidates for the accompanying exact-uniform-mask-shoulder note.
The source identification, tail estimates, and finite interval certificate
are not yet formalized in this file.
-/

open Polynomial
open scoped BigOperators

namespace Swarm.BBFM7.ExactUniformMask

noncomputable def uniformMask (L : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range L, X ^ i

theorem uniformMask_succ (L : ℕ) :
    uniformMask (L + 1) = uniformMask L + X ^ L := by
  simp [uniformMask, Finset.sum_range_succ]

theorem one_sub_mul_uniformMask (L : ℕ) :
    (1 - X) * uniformMask L = 1 - X ^ L := by
  induction L with
  | zero => simp [uniformMask]
  | succ L ih =>
    rw [uniformMask_succ, mul_add, ih, pow_succ]
    ring

theorem uniformMask_difference (L r t : ℕ) :
    (1 - X)^r * (uniformMask L)^(r + t) =
      (1 - X^L)^r * (uniformMask L)^t := by
  rw [pow_add, ← mul_assoc, ← mul_pow, one_sub_mul_uniformMask]

theorem normalized_turan_identity (d e h : ℝ) :
    1 - (1-d*h+e*h^2/2)*(1+d*h+e*h^2/2) =
      h^2*(d^2-e-e^2*h^2/4) := by ring

theorem normalized_slope_identity (d e h : ℝ) :
    (1-(1-d*h+e*h^2/2))*((1+d*h+e*h^2/2)-1) =
      h^2*(d^2-e^2*h^2/4) := by ring

theorem strict_curve_from_cone (a d e h : ℝ)
    (hc : e - 2*a*d + a^2 + 1/4 < 0)
    (hg : e^2*h^2/4 ≤ 1/100) :
    6/25 < d^2-e-e^2*h^2/4 := by
  nlinarith [sq_nonneg (d-a)]

theorem pc_of_jet_budget (a d e h p : ℝ)
    (hh : 0 < h)
    (hc : e - 2*a*d + a^2 + 1/4 < 0)
    (hg : e^2*h^2/4 ≤ 1/100)
    (hs : d^2 ≤ 350^2)
    (hp : 524287 ≤ p) :
    (1-(1-d*h+e*h^2/2))*((1+d*h+e*h^2/2)-1) <
      p*(1-(1-d*h+e*h^2/2)*(1+d*h+e*h^2/2)) := by
  have hcurve := strict_curve_from_cone a d e h hc hg
  have hp0 : 0 < p := by linarith
  have hmul := mul_lt_mul_of_pos_left hcurve hp0
  have hnum : (350:ℝ)^2 < p*(6/25) := by nlinarith
  have hnonneg : 0 ≤ e^2*h^2/4 :=
    div_nonneg (mul_nonneg (sq_nonneg e) (sq_nonneg h)) (by norm_num)
  have hm : d^2-e^2*h^2/4 < p*(d^2-e-e^2*h^2/4) := by
    linarith
  rw [normalized_slope_identity, normalized_turan_identity]
  calc
    _ < h^2 * (p*(d^2-e-e^2*h^2/4)) :=
      mul_lt_mul_of_pos_left hm (sq_pos_of_pos hh)
    _ = _ := by ring

theorem tail_payment (good tail bad : ℝ)
    (hg : good ≥ 1-1/1500000-1/1000000)
    (ht : tail ≤ 1/1500000)
    (hb : bad ≤ 9/1000000) :
    -(63/10000)*good + 4000*tail + bad + 2/100000 < 0 := by
  linarith

end Swarm.BBFM7.ExactUniformMask
