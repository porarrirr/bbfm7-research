import Swarm.Contributions.BBFM7ActualCellMargin

/-! Exact count boundary for the shift-four small-tilt endpoint.
Use the checked outer theorem from N = 100000 onward and the
cell-margin endpoint only below that threshold. -/

open Polynomial BinaryResearch

namespace Swarm.BBFM7.SmallTiltCountSeam

open ReferenceVariance SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits ActualSignedArc128

/-- Seam for the global coverage theorem. The only hypotheses are the
small-tilt domain and the literal integer saddle. -/
theorem actual_shift4_small_tilt_lc (m k : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1/8)
    (hn : 128 ≤ (m : ℝ)*lam) (hk1 : 1 ≤ k)
    (hk : (k : ℝ) = refMean (Nat.log 2 m+1) m (Real.exp (-lam))-4/lam) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) ≤
      (numB (2*m)).coeff k^2 := by
  by_cases hlarge : 100000 ≤ (m : ℝ)*lam
  · exact OuterUnconditionalCurvature.unconditional_outer_lc_shift4
      m k lam hl hl8 hlarge hk1 hk
  · exact ActualCellMargin.actual_small_tilt_log_concavity m k lam hl hl8 hn hk1 hk

#print axioms actual_shift4_small_tilt_lc

end Swarm.BBFM7.SmallTiltCountSeam
