import Swarm.Contributions.BBFM7Reduction
import BBFM.Binary.SourceEdge

open Polynomial BinaryResearch
namespace Swarm.BBFM7.EdgeWindow

/-- It is enough to prove the strictly interior lower-half window, after
removing the first edge and the already certified central positions. -/
theorem interiorWindowSuffices
    (h : ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 2 ≤ k →
      k + 1 < center (2 * m) →
      (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
        ((numB (2 * m)).coeff k) ^ 2) :
    BBFM.RevisedConjecture7 := by
  apply Swarm.BBFM7.evenParametersSuffice
  intro m hm k hk
  let n := 2 * m
  change (numB n).coeff (k - 1) * (numB n).coeff (k + 1) ≤
    ((numB n).coeff k) ^ 2
  have hn : 6 ≤ n := by dsimp [n]; omega
  let c := center n
  have hs := numB_shape n (by omega)
  have low (j : ℕ) (hj : 1 ≤ j) (hjc : j ≤ c) :
      (numB n).coeff (j - 1) * (numB n).coeff (j + 1) ≤
        ((numB n).coeff j) ^ 2 := by
    by_cases he : j = 1
    · subst j
      simpa using numB_first_edge n
    by_cases hc : j = c
    · have ha := hs.mono (j - 1) (by change 2 * (j - 1) < 2 * c; omega)
      rw [show j - 1 + 1 = j by omega] at ha
      have hb := even_shape_upper_mono (numB n) c hs j (by omega)
      calc
        _ ≤ (numB n).coeff j * (numB n).coeff (j + 1) :=
          mul_le_mul_of_nonneg_right ha (numB_nonneg n _)
        _ ≤ (numB n).coeff j * (numB n).coeff j :=
          mul_le_mul_of_nonneg_left hb (numB_nonneg n _)
        _ = _ := (pow_two _).symm
    by_cases ha : j + 1 = c
    · have hh := (BBFM.binaryLogConcavityBesideCenter n hn).1
      change (numB n).coeff (c - 2) * (numB n).coeff c ≤
        ((numB n).coeff (c - 1)) ^ 2 at hh
      rw [show c - 2 = j - 1 by omega, show c - 1 = j by omega,
        ← ha] at hh
      exact hh
    · exact h m hm j (by omega) (by change j + 1 < c; omega)
  by_cases ht : 2 * c ≤ k
  · rw [numB_support n (k + 1) (by change 2 * c < k + 1; omega), mul_zero]
    positivity
  by_cases hl : k ≤ c
  · exact low k hk hl
  · let j := 2 * c - k
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hjc : j ≤ c := by dsimp [j]; omega
    have e₁ := numB_symmetry n (k - 1) (by change k - 1 ≤ 2 * c; omega)
    have e₂ := numB_symmetry n k (by change k ≤ 2 * c; omega)
    have e₃ := numB_symmetry n (k + 1) (by change k + 1 ≤ 2 * c; omega)
    change (numB n).coeff (k - 1) = (numB n).coeff (2 * c - (k - 1)) at e₁
    change (numB n).coeff k = (numB n).coeff j at e₂
    change (numB n).coeff (k + 1) = (numB n).coeff (2 * c - (k + 1)) at e₃
    rw [show 2 * c - (k - 1) = j + 1 by dsimp [j]; omega] at e₁
    rw [show 2 * c - (k + 1) = j - 1 by dsimp [j]; omega] at e₃
    rw [e₁, e₂, e₃, mul_comm]
    exact low j hj hjc

#print axioms interiorWindowSuffices
end Swarm.BBFM7.EdgeWindow
