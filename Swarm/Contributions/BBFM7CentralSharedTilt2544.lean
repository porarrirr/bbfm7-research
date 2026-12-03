import Swarm.Contributions.BBFM7CentralSharedWitnesses3
import Swarm.Contributions.BBFM7CentralSharedReplayBounded

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem replay224 : checkTiltRange 528 2544 287 224 238 witnesses2544 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay239 : checkTiltRange 528 2544 287 239 244 witnesses2544 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay245 : checkTiltRange 528 2544 287 245 249 witnesses2544 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay250 : checkTiltRange 528 2544 287 250 253 witnesses2544 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay254 : checkTiltRange 528 2544 287 254 256 witnesses2544 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay257 : checkTiltRange 528 2544 287 257 260 witnesses2544 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay261 : checkTiltRange 528 2544 287 261 264 witnesses2544 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay265 : checkTiltRange 528 2544 287 265 270 witnesses2544 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay271 : checkTiltRange 528 2544 287 271 279 witnesses2544 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay280 : checkTiltRange 528 2544 287 280 287 witnesses2544 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

theorem tilt2544_ok : checkTiltRange 528 2544 287 224 287 witnesses2544 = true := by
  apply checkTiltRange_of_ranges 528 2544 287 224 287 witnesses2544
    (by decide) (by decide) (by decide) (by decide)
  intro a hlo hhi
  by_cases h238 : a ≤ 238
  · exact ⟨224, 238, by omega, h238, replay224⟩
  by_cases h244 : a ≤ 244
  · exact ⟨239, 244, by omega, h244, replay239⟩
  by_cases h249 : a ≤ 249
  · exact ⟨245, 249, by omega, h249, replay245⟩
  by_cases h253 : a ≤ 253
  · exact ⟨250, 253, by omega, h253, replay250⟩
  by_cases h256 : a ≤ 256
  · exact ⟨254, 256, by omega, h256, replay254⟩
  by_cases h260 : a ≤ 260
  · exact ⟨257, 260, by omega, h260, replay257⟩
  by_cases h264 : a ≤ 264
  · exact ⟨261, 264, by omega, h264, replay261⟩
  by_cases h270 : a ≤ 270
  · exact ⟨265, 270, by omega, h270, replay265⟩
  by_cases h279 : a ≤ 279
  · exact ⟨271, 279, by omega, h279, replay271⟩
  exact ⟨280, 287, by omega, hhi, replay280⟩

#print axioms tilt2544_ok

end Swarm.BBFM7.CentralSharedReplay
