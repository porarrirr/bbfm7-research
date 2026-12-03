import Swarm.Contributions.BBFM7ActualCellMargin
import Swarm.Contributions.BBFM7GlobalQuarticCurvature
import Swarm.Contributions.BBFM7StructuralReduction

/-! Shift-four count partition with the original source coefficient statement.
The checked analytic branches at 20000 and 100000 are kept separate. -/

open Polynomial BinaryResearch

namespace Swarm.BBFM7.ActualCellRateSeam

open ReferenceVariance SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits ActualSignedArc128

theorem actual_shift4_small_tilt_lc (m k : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1/8)
    (hn : 128 ≤ (m : ℝ)*lam) (hk1 : 1 ≤ k)
    (hk : (k : ℝ) = refMean (Nat.log 2 m+1) m (Real.exp (-lam))-4/lam) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) ≤
      (numB (2*m)).coeff k^2 := by
  by_cases hlarge : 100000 ≤ (m : ℝ)*lam
  · exact OuterUnconditionalCurvature.unconditional_outer_lc_shift4
      m k lam hl hl8 hlarge hk1 hk
  by_cases hmid : 20000 ≤ (m : ℝ)*lam
  · exact GlobalQuarticDamping.unconditional_outer_lc_20k
      m k lam 4 hl hl8 hmid (by norm_num) (by norm_num) hk1 hk
  · exact ActualCellMargin.actual_small_tilt_log_concavity m k lam hl hl8 hn hk1 hk

/-- The small-interior input of the final coverage assembly, in its original
argument order. This endpoint can be imported independently of the other regions. -/
theorem smallInteriorLC (m k : ℕ) (lam : ℝ) (_hm : 2048 ≤ m) (hk : 100 ≤ k)
    (_hi : k + 1 < BinaryResearch.center (2 * m))
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8)
    (hn : 128 ≤ (m : ℝ) * lam) (_hu : (m : ℝ) * lam < 20000)
    (hs : (k : ℝ) = refMean (Nat.log 2 m + 1) m (Real.exp (-lam)) - 4 / lam) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2 * m)) k :=
  ActualCellMargin.actual_small_tilt_log_concavity m k lam hl hl8 hn (by omega) hs

#print axioms smallInteriorLC
#print axioms actual_shift4_small_tilt_lc

end Swarm.BBFM7.ActualCellRateSeam
