import Swarm.Contributions.BBFM7SlopeTransport

open Polynomial BinaryShape BinaryResearch

namespace Swarm.BBFM7.CurvatureTransport

/-- The polynomial second-difference operator.  Its coefficient at `z` is
the forward second difference `P z - 2 P (z-1) + P (z-2)`. -/
noncomputable def secondDifferencePolynomial (P : ℤ[X]) : ℤ[X] := (1 - X) ^ 2 * P

lemma secondDifferencePolynomial_coeff (P : ℤ[X]) (z : ℤ) :
    intCoeff (secondDifferencePolynomial P) z =
      intCoeff P z - 2 * intCoeff P (z - 1) + intCoeff P (z - 2) := by
  rw [secondDifferencePolynomial, pow_two, mul_assoc, intCoeff_one_sub_X_mul,
    intCoeff_one_sub_X_mul, intCoeff_one_sub_X_mul]
  ring

lemma secondDifferencePolynomial_coeff_eq_neg_curvature (P : ℤ[X]) (z : ℤ) :
    intCoeff (secondDifferencePolynomial P) (z + 2) = -curvature P (z + 1) := by
  rw [secondDifferencePolynomial_coeff]
  simp only [curvature]
  ring_nf

lemma secondDifferencePolynomial_binomial_refinement (P : ℤ[X]) (r : ℕ) (hr : 2 ≤ r) :
    secondDifferencePolynomial (((1 + X) ^ r) * P.comp (X ^ 2)) =
      (1 + X) ^ (r - 2) * (secondDifferencePolynomial P).comp (X ^ 2) := by
  unfold secondDifferencePolynomial
  have hcomp : ((1 - X) ^ 2 * P).comp (X ^ 2) =
      (1 - X ^ 2) ^ 2 * P.comp (X ^ 2) := by
    simp [mul_comp, pow_comp, sub_comp, one_comp, X_comp]
  have hp : (1 + X : ℤ[X]) ^ r = (1 + X) ^ (r - 2) * (1 + X) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  rw [hp, hcomp]
  ring

theorem secondDifferencePolynomial_geometric (J P : ℤ[X]) :
    secondDifferencePolynomial (J * P) = J * secondDifferencePolynomial P := by
  rw [secondDifferencePolynomial, secondDifferencePolynomial]
  ring

theorem secondDifferencePolynomial_numB_even (m : ℕ) (hm : 1 ≤ m) :
    secondDifferencePolynomial (numB (2 * m)) =
      jump (m - 1) * secondDifferencePolynomial (numB (2 * (m - 1))) +
        (1 + X) ^ (2 * m - 2) * (secondDifferencePolynomial (numB m)).comp (X ^ 2) := by
  have hrec := numB_even_recurrence (m - 1)
  have hm1 : 2 * (m - 1) + 2 = 2 * m := by omega
  have hm2 : m - 1 + 1 = m := by omega
  rw [hm1, hm2] at hrec
  rw [hrec]
  have hg := secondDifferencePolynomial_geometric (jump (m - 1)) (numB (2 * (m - 1)))
  have hb := secondDifferencePolynomial_binomial_refinement (numB m) (2 * m) (by omega)
  rw [secondDifferencePolynomial, mul_add]
  rw [show (1 - X) ^ 2 * (jump (m - 1) * numB (2 * (m - 1))) =
      secondDifferencePolynomial (jump (m - 1) * numB (2 * (m - 1))) by rfl, hg]
  rw [show (1 - X) ^ 2 * ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)) =
      secondDifferencePolynomial ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)) by rfl, hb]

theorem secondDifference_numB_even (m : ℕ) (hm : 1 ≤ m) (z : ℤ) :
    intCoeff (secondDifferencePolynomial (numB (2 * m))) z =
      intCoeff (jump (m - 1) * secondDifferencePolynomial (numB (2 * (m - 1)))) z +
        intCoeff ((1 + X) ^ (2 * m - 2) *
          (secondDifferencePolynomial (numB m)).comp (X ^ 2)) z := by
  have h := secondDifferencePolynomial_numB_even m hm
  rw [h]
  exact Swarm.BBFM7.SlopeTransport.intCoeff_add_local _ _ z

end Swarm.BBFM7.CurvatureTransport
