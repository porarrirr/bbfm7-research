import BBFM.Binary.Results
import BBFM.Binary.AllUnimodal
import BBFM.Binary.GeometricLC
import BBFM.Binary.SourceEdge
import Swarm.Contributions.BBFM7Reduction

namespace Swarm.BBFM7

/-- Symmetry reduces every possible counterexample to the lower half of an even parameter.
The hypothesis is therefore the exact remaining finite-dimensional family of inequalities. -/
theorem evenLowerHalfSuffices
    (h : ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 1 ≤ k →
      k ≤ BinaryResearch.center (2 * m) →
      (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
        ((numB (2 * m)).coeff k) ^ 2) : BBFM.RevisedConjecture7 := by
  apply evenParametersSuffice
  intro m hm k hk
  have hshape := BinaryResearch.numB_shape (2 * m) (by omega)
  exact BinaryResearch.logconcave_of_symmetric_lower (numB (2 * m))
    (BinaryResearch.center (2 * m)) hshape.support hshape.symm
    (fun j hj0 hjhi => h m hm j hj0 hjhi) k hk


/-- Since the first edge is proved, the unresolved lower-half search starts at k = 2. -/
theorem evenInteriorLowerHalfSuffices
    (h : ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 2 ≤ k →
      k ≤ BinaryResearch.center (2 * m) →
      (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
        ((numB (2 * m)).coeff k) ^ 2) : BBFM.RevisedConjecture7 := by
  apply evenLowerHalfSuffices
  intro m hm k hk0 hkhi
  by_cases hk1 : k = 1
  · subst k
    simpa using BinaryResearch.numB_first_edge (2 * m)
  · exact h m hm k (by omega) hkhi

/-- Exact normal form for a refutation: it is enough (and necessary) to certify
one even parameter and one interior lower-half coefficient position. -/
theorem refutation_iff_compressed_counterexample :
    ¬ BBFM.RevisedConjecture7 ↔
      ∃ m k : ℕ, 3 ≤ m ∧ 2 ≤ k ∧ k ≤ BinaryResearch.center (2 * m) ∧
        ¬ (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
          ((numB (2 * m)).coeff k) ^ 2 := by
  constructor
  · intro hnot
    classical
    by_contra hnone
    apply hnot
    apply evenInteriorLowerHalfSuffices
    intro m hm k hk2 hkhi
    by_contra hbad
    exact hnone ⟨m, k, hm, hk2, hkhi, hbad⟩
  · rintro ⟨m, k, hm, hk2, hkhi, hbad⟩
    intro htarget
    exact hbad (htarget (2 * m) (by omega) k (by omega))

/-- The first coefficient position is already settled unconditionally, so a
counterexample in the lower half cannot occur at k = 1. -/
theorem firstEdge (n : ℕ) :
    (numB n).coeff 0 * (numB n).coeff 2 ≤ ((numB n).coeff 1) ^ 2 :=
  BinaryResearch.numB_first_edge n

end Swarm.BBFM7
