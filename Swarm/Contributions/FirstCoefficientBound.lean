import BBFM.Results

namespace Swarm.FirstCoefficientBound

/-- Algebraic final step of the first-coefficient argument.
The partition-dependent moment estimates are separate obligations. -/
theorem strict_of_moment_bounds (m A B C : ℤ)
    (hm : 3 ≤ m) (hA : 0 < A)
    (hmean : (2 * m + 1) * A ≤ 2 * B)
    (hsecond : 2 * C ≤ (2 * m - 1) * B + 2 * m * A) :
    A * C < B ^ 2 := by
  have hBA : 0 ≤ 2 * B - (2 * m + 1) * A := sub_nonneg.mpr hmean
  have hmA : 0 ≤ m * A := mul_nonneg (by omega) hA.le
  have hB : 0 ≤ B := by nlinarith
  have h1 := mul_nonneg hBA hB
  have h2 := mul_nonneg hBA hA.le
  have h3 := mul_nonneg (sub_nonneg.mpr hsecond) hA.le
  have h4 : 0 < A * A := mul_pos hA hA
  nlinarith only [h1, h2, h3, h4]

end Swarm.FirstCoefficientBound
