import Swarm.Contributions.BBFM7SparseCarrySource
import Swarm.Contributions.BBFM7SparseCarryProbe

open Polynomial BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss

namespace Swarm.BBFM7.SparseCarry

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- All 33 literal prefixes of the final row-256 witness, at every signed
index. If this module passes Research, no acceptance premise remains for
this actual witness; the other 6468 witnesses remain separate. -/
theorem row256_last_henv (i : ℕ) (hi : i<33) (j : ℤ) :
    let modes : List ℕ :=
      [361,361,362,363,364,364,365,366,367,367,368,369,370,370,371,372,
       373,373,374,375,376,376,377,378,379,379,380,381,382,382,383,383,385]
    let A := tiltedPoly (prefixNumerator 256 (256-i)) (ratTilt 2445 4096)
    polyMass A*((39659290845:ℝ)/2^60)*
        ((543:ℝ)-((j:ℝ)-(modes.getD (32-i) 0:ℕ))^2) ≤ second (coeffZ A) j := by
  exact actual_prefix_henv_of_sparse 256 2445 543 39659290845 _
    (by decide) (by decide) (by decide +kernel) row256_last_sparse i hi j

#print axioms row256_last_henv

end Swarm.BBFM7.SparseCarry
