import Swarm.Contributions.BBFM7CentralSharedWitnesses3
import Swarm.Contributions.BBFM7CentralSharedReplayBounded

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem replay224 : checkTiltRange 608 2694 329 224 251 witnesses2694 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay252 : checkTiltRange 608 2694 329 252 264 witnesses2694 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay265 : checkTiltRange 608 2694 329 265 277 witnesses2694 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay278 : checkTiltRange 608 2694 329 278 290 witnesses2694 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay291 : checkTiltRange 608 2694 329 291 303 witnesses2694 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay304 : checkTiltRange 608 2694 329 304 329 witnesses2694 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

theorem tilt2694_ok : checkTiltRange 608 2694 329 224 329 witnesses2694 = true := by
  apply checkTiltRange_of_ranges 608 2694 329 224 329 witnesses2694
    (by decide) (by decide) (by decide) (by decide)
  intro a hlo hhi
  by_cases h251 : a ≤ 251
  · exact ⟨224, 251, by omega, h251, replay224⟩
  by_cases h264 : a ≤ 264
  · exact ⟨252, 264, by omega, h264, replay252⟩
  by_cases h277 : a ≤ 277
  · exact ⟨265, 277, by omega, h277, replay265⟩
  by_cases h290 : a ≤ 290
  · exact ⟨278, 290, by omega, h290, replay278⟩
  by_cases h303 : a ≤ 303
  · exact ⟨291, 303, by omega, h303, replay291⟩
  exact ⟨304, 329, by omega, hhi, replay304⟩

#print axioms tilt2694_ok

end Swarm.BBFM7.CentralSharedReplay
