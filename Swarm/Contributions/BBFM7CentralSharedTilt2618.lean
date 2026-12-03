import Swarm.Contributions.BBFM7CentralSharedWitnesses3
import Swarm.Contributions.BBFM7CentralSharedReplayBounded

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem replay224 : checkTiltRange 576 2618 307 224 252 witnesses2618 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay253 : checkTiltRange 576 2618 307 253 265 witnesses2618 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay266 : checkTiltRange 576 2618 307 266 279 witnesses2618 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay280 : checkTiltRange 576 2618 307 280 307 witnesses2618 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

theorem tilt2618_ok : checkTiltRange 576 2618 307 224 307 witnesses2618 = true := by
  apply checkTiltRange_of_ranges 576 2618 307 224 307 witnesses2618
    (by decide) (by decide) (by decide) (by decide)
  intro a hlo hhi
  by_cases h252 : a ≤ 252
  · exact ⟨224, 252, by omega, h252, replay224⟩
  by_cases h265 : a ≤ 265
  · exact ⟨253, 265, by omega, h265, replay253⟩
  by_cases h279 : a ≤ 279
  · exact ⟨266, 279, by omega, h279, replay266⟩
  exact ⟨280, 307, by omega, hhi, replay280⟩

#print axioms tilt2618_ok

end Swarm.BBFM7.CentralSharedReplay
