import Swarm.Contributions.BBFM7CentralSharedWitnesses2
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedReplayJoin

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem replay224 : checkTiltRange 928 3080 491 224 249 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay250 : checkTiltRange 928 3080 491 250 260 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay261 : checkTiltRange 928 3080 491 261 270 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay271 : checkTiltRange 928 3080 491 271 280 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay281 : checkTiltRange 928 3080 491 281 290 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay291 : checkTiltRange 928 3080 491 291 300 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay301 : checkTiltRange 928 3080 491 301 310 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay311 : checkTiltRange 928 3080 491 311 320 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay321 : checkTiltRange 928 3080 491 321 330 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay331 : checkTiltRange 928 3080 491 331 340 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay341 : checkTiltRange 928 3080 491 341 350 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay351 : checkTiltRange 928 3080 491 351 360 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay361 : checkTiltRange 928 3080 491 361 370 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay371 : checkTiltRange 928 3080 491 371 380 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay381 : checkTiltRange 928 3080 491 381 390 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay391 : checkTiltRange 928 3080 491 391 400 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay401 : checkTiltRange 928 3080 491 401 410 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay411 : checkTiltRange 928 3080 491 411 420 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay421 : checkTiltRange 928 3080 491 421 430 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay431 : checkTiltRange 928 3080 491 431 440 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay441 : checkTiltRange 928 3080 491 441 450 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay451 : checkTiltRange 928 3080 491 451 460 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay461 : checkTiltRange 928 3080 491 461 474 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay475 : checkTiltRange 928 3080 491 475 491 witnesses3080 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

theorem tilt3080_ok : checkTiltRange 928 3080 491 224 491 witnesses3080 = true :=
  checkTiltRange_join
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (replay224)
          (checkTiltRange_join
            (replay250)
            (replay261)))
        (checkTiltRange_join
          (replay271)
          (checkTiltRange_join
            (replay281)
            (replay291))))
      (checkTiltRange_join
        (checkTiltRange_join
          (replay301)
          (checkTiltRange_join
            (replay311)
            (replay321)))
        (checkTiltRange_join
          (replay331)
          (checkTiltRange_join
            (replay341)
            (replay351)))))
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (replay361)
          (checkTiltRange_join
            (replay371)
            (replay381)))
        (checkTiltRange_join
          (replay391)
          (checkTiltRange_join
            (replay401)
            (replay411))))
      (checkTiltRange_join
        (checkTiltRange_join
          (replay421)
          (checkTiltRange_join
            (replay431)
            (replay441)))
        (checkTiltRange_join
          (replay451)
          (checkTiltRange_join
            (replay461)
            (replay475)))))

#print axioms tilt3080_ok

end Swarm.BBFM7.CentralSharedReplay
