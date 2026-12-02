import Swarm.Contributions.BBFM7CentralSharedGeometry256
import Swarm.Contributions.BBFM7CentralSharedGeometry320
import Swarm.Contributions.BBFM7CentralSharedGeometry384
import Swarm.Contributions.BBFM7CentralSharedGeometry448

namespace Swarm.BBFM7.CentralSharedReplay

open Polynomial BinaryResearch CentralWitnessData CentralPathLaw

set_option maxRecDepth 1000000

private theorem geometryAll : geometryBlock 256 256 = true :=
  geometryBlock_append (start := 256) (left := 128) (right := 128)
    (geometryBlock_append (start := 256) (left := 64) (right := 64)
      geometry256_block geometry320_block)
    (geometryBlock_append (start := 384) (left := 64) (right := 64)
      geometry384_block geometry448_block)

/-- Every coarse row has a nonempty chain with all scalar, overlap and
endpoint conditions of the original geometry checker. -/
theorem sharedRowCheck (M : ℕ) (hlo : 256 ≤ M) (hhi : M ≤ 511) :
    rowCheck M (witnessRow sharedColumns M) = true :=
  rowCheck_of_geometryBlock 256 256 M geometryAll hlo (by omega) hlo hhi

/-- Original coefficient inequality from the closed geometry and the
exact shared-tilt column decisions. -/
theorem actual_numB_central_lc_of_sharedColumns
    (hc : ∀ ws ∈ sharedColumns, ColumnAccepted ws)
    (m d k : ℕ) (hm : 512 ≤ m) (hd : m < 2 ^ d) (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m d (Real.exp (-(128 : ℝ) / (m : ℝ))) -
      5 * (m : ℝ) / 128 ≤ (k : ℝ))
    (hkhi : (k : ℝ) ≤ (BinaryResearch.center (2 * m) : ℝ)) :
    (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) <
      (numB (2 * m)).coeff k ^ 2 := by
  have h := actual_band_of_columns sharedColumns sharedRowCheck hc m 0 d k hm (by decide) hd
    hk hklo (by simpa using hkhi)
  simpa only [sourceFamily_zero] using h.2.2

#print axioms sharedRowCheck
#print axioms actual_numB_central_lc_of_sharedColumns

end Swarm.BBFM7.CentralSharedReplay
