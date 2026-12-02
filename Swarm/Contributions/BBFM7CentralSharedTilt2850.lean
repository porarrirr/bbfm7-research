import Swarm.Contributions.BBFM7CentralSharedWitnesses3
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedReplayJoin

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem replay224 : checkTiltRange 720 2850 383 224 252 witnesses2850 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay253 : checkTiltRange 720 2850 383 253 266 witnesses2850 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay267 : checkTiltRange 720 2850 383 267 280 witnesses2850 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay281 : checkTiltRange 720 2850 383 281 294 witnesses2850 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay295 : checkTiltRange 720 2850 383 295 308 witnesses2850 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay309 : checkTiltRange 720 2850 383 309 322 witnesses2850 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay323 : checkTiltRange 720 2850 383 323 336 witnesses2850 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay337 : checkTiltRange 720 2850 383 337 350 witnesses2850 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay351 : checkTiltRange 720 2850 383 351 369 witnesses2850 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay370 : checkTiltRange 720 2850 383 370 383 witnesses2850 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

theorem tilt2850_ok : checkTiltRange 720 2850 383 224 383 witnesses2850 = true :=
  checkTiltRange_join
    (checkTiltRange_join
      (checkTiltRange_join
        (replay224)
        (replay253))
      (checkTiltRange_join
        (replay267)
        (checkTiltRange_join
          (replay281)
          (replay295))))
    (checkTiltRange_join
      (checkTiltRange_join
        (replay309)
        (replay323))
      (checkTiltRange_join
        (replay337)
        (checkTiltRange_join
          (replay351)
          (replay370))))

#print axioms tilt2850_ok

end Swarm.BBFM7.CentralSharedReplay
