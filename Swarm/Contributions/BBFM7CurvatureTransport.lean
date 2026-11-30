import Swarm.Contributions.BBFM7SlopeTransport

open Polynomial BinaryShape BinaryResearch

namespace Swarm.BBFM7.CurvatureTransport

/-- The polynomial second-difference operator.  Its coefficient at `z` is
the forward second difference `P z - 2 P (z-1) + P (z-2)`. -/
noncomputable def secondDifferencePolynomial (P : ℤ[X]) : ℤ[X] := (1 - X) ^ 2 * P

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

end Swarm.BBFM7.CurvatureTransport
