import BBFM.Results
import BBFM.Binary.GeometricLC
import Swarm.Contributions.BBFM7Reduction

namespace Swarm.BBFM7.InteriorReduction

open BinaryResearch

/-- The center inequality follows from the already established symmetric
unimodality, including the nonnegativity of both adjacent coefficients. -/
theorem centerLC (n : ℕ) (hn : 6 ≤ n) :
    (numB n).coeff (center n - 1) * (numB n).coeff (center n + 1) ≤
      (numB n).coeff (center n) ^ 2 := by
  have h := numB_shape n (by omega)
  have hr := even_shape_upper_mono _ _ h (center n) le_rfl
  have hl : (numB n).coeff (center n - 1) ≤ (numB n).coeff (center n) := by
    by_cases hc : center n = 0
    · simp [hc]
    · have hm := h.mono (center n - 1) (by omega)
      simpa only [show center n - 1 + 1 = center n by omega] using hm
  calc
    _ ≤ (numB n).coeff (center n) * (numB n).coeff (center n + 1) :=
      mul_le_mul_of_nonneg_right hl (h.nonneg _)
    _ ≤ (numB n).coeff (center n) * (numB n).coeff (center n) :=
      mul_le_mul_of_nonneg_left hr (h.nonneg _)
    _ = _ := by ring

/-- Only strict lower-interior indices 2 ≤ k < center - 1 at even parameters
remain: the edge, central neighbors, center, reflection and zero tail are discharged. -/
theorem interiorSuffices
    (h : ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 2 ≤ k →
      k + 1 < center (2 * m) →
      (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
        (numB (2 * m)).coeff k ^ 2) : BBFM.RevisedConjecture7 := by
  apply Swarm.BBFM7.evenParametersSuffice
  intro m hm
  have hs := numB_shape (2 * m) (by omega)
  apply logconcave_of_symmetric_lower _ (center (2 * m)) hs.support hs.symm
  intro k hk hkc
  by_cases he : k = 1
  · subst k
    simpa using numB_first_edge (2 * m)
  · by_cases hc : k = center (2 * m)
    · subst k
      exact centerLC _ (by omega)
    · by_cases ha : k + 1 = center (2 * m)
      · have hh := (BBFM.binaryLogConcavityBesideCenter (2 * m) (by omega)).1
        rw [show center (2 * m) - 2 = k - 1 by omega,
          show center (2 * m) - 1 = k by omega,
          show center (2 * m) = k + 1 by omega] at hh
        exact hh
      · exact h m hm k (by omega) (by omega)

/-- Exact equivalence, rather than merely a sufficient condition. -/
theorem interiorIff : BBFM.RevisedConjecture7 ↔
    ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 2 ≤ k →
      k + 1 < center (2 * m) →
      (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
        (numB (2 * m)).coeff k ^ 2 := by
  constructor
  · intro h m hm k hk _
    exact h (2 * m) (by omega) k (by omega)
  · exact interiorSuffices

end Swarm.BBFM7.InteriorReduction
