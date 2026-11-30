import BBFM.Binary.Results
import Mathlib.Tactic

/-!
# Exact coefficient transport across the three-uniform mask

Completes the residue-selection step of the polynomial identity in PR #162.
The private geometric-sum and polynomial identities below reproduce that
argument so that this file does not depend on an unmerged PR. The new content
is the coefficient equality, including the exact shift and zero extension.
-/

open Polynomial Finset
open scoped BigOperators

namespace Swarm.BBFM7.ExactUniformCoefficient

noncomputable def uniform (W : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range W, X ^ j

private theorem geometric (W : ℕ) :
    (1 - X) * uniform W = 1 - X ^ W := by
  induction W with
  | zero => simp [uniform]
  | succ W ih =>
      have hs : uniform (W + 1) = uniform W + X ^ W := by
        simp [uniform, Finset.sum_range_succ]
      rw [hs, mul_add, ih, pow_succ]
      ring

/-- Exactly one residue contributes, even when the quotient is outside
the support of P. There is no approximation or boundary assumption. -/
theorem coeff_dilated_uniform (P : ℤ[X]) (W n : ℕ) (hW : 0 < W) :
    (P.comp (X^W) * uniform W).coeff n = P.coeff (n/W) := by
  have hdecomp : n % W + W * (n / W) = n := Nat.mod_add_div n W
  have hsub : n - n % W = W * (n / W) := by omega
  rw [uniform, Finset.mul_sum, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single (n % W)]
  · rw [Polynomial.coeff_mul_X_pow', ite_eq_left (Nat.mod_le n W), hsub]
    exact Polynomial.coeff_expand_mul' hW P (n/W)
  · intro j hj hne
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hjn : j ≤ n
    · rw [ite_eq_left hjn]
      have hc : (P.comp (X^W)).coeff (n-j) =
          if W ∣ n-j then P.coeff ((n-j)/W) else 0 :=
        Polynomial.coeff_expand hW P (n-j)
      rw [hc, ite_eq_right]
      intro hdiv
      obtain ⟨t, ht⟩ := hdiv
      have hn : n = W*t+j := by omega
      have hjW : j < W := Finset.mem_range.mp hj
      apply hne
      rw [hn, Nat.add_mod]
      simp [Nat.mod_eq_of_lt hjW]
    · rw [ite_eq_right hjn]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.mod_lt n hW))).elim

private theorem three_uniform_polynomial (P : ℤ[X]) (W : ℕ) :
    (1-X)^2 * (P.comp (X^W) * uniform W^3) =
      (((1-X)^2 * P).comp (X^W)) * uniform W := by
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.one_comp, Polynomial.X_comp]
  calc
    _ = ((1-X) * uniform W)^2 * (P.comp (X^W) * uniform W) := by ring
    _ = _ := by rw [geometric]; ring

/-- The backward second difference after smoothing is the coarse backward
second difference at the exact Euclidean quotient. -/
theorem three_uniform_coeff (P : ℤ[X]) (W n : ℕ) (hW : 0 < W) :
    ((1-X)^2 * (P.comp (X^W) * uniform W^3)).coeff n =
      ((1-X)^2 * P).coeff (n/W) := by
  rw [three_uniform_polynomial, coeff_dilated_uniform _ W n hW]

/-- Arbitrary residual displacement, with exact zero extension below it.
For a centered difference at k, put n = k+1. Its coarse center is then
floor((k+1-r)/W)-1, with the negative coarse coefficients zero. -/
theorem three_uniform_shift_coeff (P : ℤ[X]) (W r n : ℕ) (hW : 0 < W) :
    (((1-X)^2 * (P.comp (X^W) * uniform W^3)) * X^r).coeff n =
      if r ≤ n then ((1-X)^2 * P).coeff ((n-r)/W) else 0 := by
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs
  · exact three_uniform_coeff P W (n-r) hW
  · rfl

#print axioms coeff_dilated_uniform
#print axioms three_uniform_coeff
#print axioms three_uniform_shift_coeff

end Swarm.BBFM7.ExactUniformCoefficient
