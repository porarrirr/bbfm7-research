import Swarm.Contributions.BBFM7CentralSharedWitnesses2
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedReplayJoin

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem replay224 : checkTiltRange 784 2928 415 224 251 witnesses2928 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay252 : checkTiltRange 784 2928 415 252 264 witnesses2928 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay265 : checkTiltRange 784 2928 415 265 276 witnesses2928 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay277 : checkTiltRange 784 2928 415 277 288 witnesses2928 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay289 : checkTiltRange 784 2928 415 289 300 witnesses2928 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay301 : checkTiltRange 784 2928 415 301 312 witnesses2928 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay313 : checkTiltRange 784 2928 415 313 324 witnesses2928 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay325 : checkTiltRange 784 2928 415 325 336 witnesses2928 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay337 : checkTiltRange 784 2928 415 337 348 witnesses2928 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay349 : checkTiltRange 784 2928 415 349 360 witnesses2928 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay361 : checkTiltRange 784 2928 415 361 372 witnesses2928 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay373 : checkTiltRange 784 2928 415 373 384 witnesses2928 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay385 : checkTiltRange 784 2928 415 385 403 witnesses2928 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay404 : checkTiltRange 784 2928 415 404 415 witnesses2928 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

theorem tilt2928_ok : checkTiltRange 784 2928 415 224 415 witnesses2928 = true :=
  checkTiltRange_join
    (checkTiltRange_join
      (checkTiltRange_join
        (replay224)
        (checkTiltRange_join
          (replay252)
          (replay265)))
      (checkTiltRange_join
        (checkTiltRange_join
          (replay277)
          (replay289))
        (checkTiltRange_join
          (replay301)
          (replay313))))
    (checkTiltRange_join
      (checkTiltRange_join
        (replay325)
        (checkTiltRange_join
          (replay337)
          (replay349)))
      (checkTiltRange_join
        (checkTiltRange_join
          (replay361)
          (replay373))
        (checkTiltRange_join
          (replay385)
          (replay404))))

#print axioms tilt2928_ok

end Swarm.BBFM7.CentralSharedReplay
