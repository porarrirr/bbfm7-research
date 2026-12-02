import Swarm.Contributions.BBFM7CentralSharedWitnesses2
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedReplayJoin

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem replay224 : checkTiltRange 848 3005 450 224 250 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay251 : checkTiltRange 848 3005 450 251 262 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay263 : checkTiltRange 848 3005 450 263 273 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay274 : checkTiltRange 848 3005 450 274 284 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay285 : checkTiltRange 848 3005 450 285 295 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay296 : checkTiltRange 848 3005 450 296 306 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay307 : checkTiltRange 848 3005 450 307 317 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay318 : checkTiltRange 848 3005 450 318 328 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay329 : checkTiltRange 848 3005 450 329 339 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay340 : checkTiltRange 848 3005 450 340 350 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay351 : checkTiltRange 848 3005 450 351 361 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay362 : checkTiltRange 848 3005 450 362 372 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay373 : checkTiltRange 848 3005 450 373 383 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay384 : checkTiltRange 848 3005 450 384 394 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay395 : checkTiltRange 848 3005 450 395 405 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay406 : checkTiltRange 848 3005 450 406 416 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay417 : checkTiltRange 848 3005 450 417 430 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay431 : checkTiltRange 848 3005 450 431 450 witnesses3005 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

theorem tilt3005_ok : checkTiltRange 848 3005 450 224 450 witnesses3005 = true :=
  checkTiltRange_join
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (replay224)
          (replay251))
        (checkTiltRange_join
          (replay263)
          (replay274)))
      (checkTiltRange_join
        (checkTiltRange_join
          (replay285)
          (replay296))
        (checkTiltRange_join
          (replay307)
          (checkTiltRange_join
            (replay318)
            (replay329)))))
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (replay340)
          (replay351))
        (checkTiltRange_join
          (replay362)
          (replay373)))
      (checkTiltRange_join
        (checkTiltRange_join
          (replay384)
          (replay395))
        (checkTiltRange_join
          (replay406)
          (checkTiltRange_join
            (replay417)
            (replay431)))))

#print axioms tilt3005_ok

end Swarm.BBFM7.CentralSharedReplay
