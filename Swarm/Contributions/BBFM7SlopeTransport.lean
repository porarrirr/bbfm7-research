import Swarm.Contributions.BBFM7SlopePC
import BBFM.Binary.LCLocalization

open Polynomial BinaryShape BinaryResearch

namespace Swarm.BBFM7.SlopeTransport

/-- The polynomial whose coefficients are the first differences of `P`. -/
noncomputable def slopePolynomial (P : ℤ[X]) : ℤ[X] := (1 - X) * P

lemma slopePolynomial_coeff (P : ℤ[X]) (z : ℤ) :
    intCoeff (slopePolynomial P) z = firstDifference P z := by
  rw [slopePolynomial, firstDifference, intCoeff_one_sub_X_mul]

lemma intCoeff_add_local (P Q : ℤ[X]) (z : ℤ) :
    intCoeff (P + Q) z = intCoeff P z + intCoeff Q z := by
  unfold intCoeff
  split_ifs <;> simp [coeff_add]

/-- Binomial refinement of coefficients is the corresponding minimal refinement
of first differences, with one fewer binomial factor.  This identity is the
exact heat/transport step for the first-difference invariant. -/
theorem slopePolynomial_binomial_refinement (P : ℤ[X]) (r : ℕ) (hr : 1 ≤ r) :
    slopePolynomial (((1 + X) ^ r) * P.comp (X ^ 2)) =
      (1 + X) ^ (r - 1) * (slopePolynomial P).comp (X ^ 2) := by
  unfold slopePolynomial
  simp only [sub_mul, one_mul, mul_comp, sub_comp, X_comp]
  have hp : (1 + X : ℤ[X]) ^ r = (1 + X) ^ (r - 1) * (1 + X) := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  rw [hp]
  ring

/-- The geometric summand acts on first differences by the same geometric
factor. -/
theorem slopePolynomial_geometric (J P : ℤ[X]) :
    slopePolynomial (J * P) = J * slopePolynomial P := by
  rw [slopePolynomial, slopePolynomial]
  ring

/-- Exact first-difference form of the even numerator recurrence.  Unlike the
coefficient recurrence, both summands are positive convolution operators applied
to earlier first-difference polynomials: a dyadic geometric convolution and a
binomial heat refinement. -/
theorem slopePolynomial_numB_even (m : ℕ) (hm : 1 ≤ m) :
    slopePolynomial (numB (2 * m)) =
      jump (m - 1) * slopePolynomial (numB (2 * (m - 1))) +
        (1 + X) ^ (2 * m - 1) * (slopePolynomial (numB m)).comp (X ^ 2) := by
  have hrec := numB_even_recurrence (m - 1)
  have hm1 : 2 * (m - 1) + 2 = 2 * m := by omega
  have hm2 : m - 1 + 1 = m := by omega
  rw [hm1, hm2] at hrec
  rw [hrec]
  have hg := slopePolynomial_geometric (jump (m - 1)) (numB (2 * (m - 1)))
  have hb := slopePolynomial_binomial_refinement (numB m) (2 * m) (by omega)
  rw [slopePolynomial, mul_add]
  rw [show (1 - X) * (jump (m - 1) * numB (2 * (m - 1))) =
      slopePolynomial (jump (m - 1) * numB (2 * (m - 1))) by rfl, hg]
  rw [show (1 - X) * ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)) =
      slopePolynomial ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)) by rfl, hb]

/-- Coefficientwise form of the exact transport recurrence. -/
theorem firstDifference_numB_even (m : ℕ) (hm : 1 ≤ m) (z : ℤ) :
    firstDifference (numB (2 * m)) z =
      intCoeff (jump (m - 1) * slopePolynomial (numB (2 * (m - 1)))) z +
        intCoeff ((1 + X) ^ (2 * m - 1) *
          (slopePolynomial (numB m)).comp (X ^ 2)) z := by
  have h := slopePolynomial_numB_even m hm
  rw [← slopePolynomial_coeff (numB (2 * m)) z, h]
  rw [intCoeff_add_local]

#print axioms slopePolynomial_binomial_refinement
#print axioms slopePolynomial_numB_even
#print axioms firstDifference_numB_even

end Swarm.BBFM7.SlopeTransport
