import BBFM.Binary.Results

namespace Swarm.BBFM7

/-- The odd parameters introduce no additional cases. -/
theorem evenParametersSuffice
    (h : ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 1 ≤ k →
      (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
        ((numB (2 * m)).coeff k) ^ 2) : BBFM.RevisedConjecture7 := by
  intro n hn k hk
  rw [BinaryResearch.numB_even_part n]
  exact h (n / 2) (by omega) k hk

end Swarm.BBFM7
