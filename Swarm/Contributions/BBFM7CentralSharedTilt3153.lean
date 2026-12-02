import Swarm.Contributions.BBFM7CentralSharedWitnesses2
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedReplayJoin

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem witnessSize : witnesses3153.size = 511 - 255 := by
  decide +kernel

private theorem replay224 : checkTiltRange 992 3153 511 224 247 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay248 : checkTiltRange 992 3153 511 248 257 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay258 : checkTiltRange 992 3153 511 258 266 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay267 : checkTiltRange 992 3153 511 267 275 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay276 : checkTiltRange 992 3153 511 276 284 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay285 : checkTiltRange 992 3153 511 285 293 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay294 : checkTiltRange 992 3153 511 294 302 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay303 : checkTiltRange 992 3153 511 303 311 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay312 : checkTiltRange 992 3153 511 312 320 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay321 : checkTiltRange 992 3153 511 321 329 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay330 : checkTiltRange 992 3153 511 330 338 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay339 : checkTiltRange 992 3153 511 339 347 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay348 : checkTiltRange 992 3153 511 348 356 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay357 : checkTiltRange 992 3153 511 357 365 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay366 : checkTiltRange 992 3153 511 366 374 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay375 : checkTiltRange 992 3153 511 375 383 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay384 : checkTiltRange 992 3153 511 384 392 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay393 : checkTiltRange 992 3153 511 393 401 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay402 : checkTiltRange 992 3153 511 402 410 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay411 : checkTiltRange 992 3153 511 411 419 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay420 : checkTiltRange 992 3153 511 420 428 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay429 : checkTiltRange 992 3153 511 429 437 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay438 : checkTiltRange 992 3153 511 438 446 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay447 : checkTiltRange 992 3153 511 447 451 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay452 : checkTiltRange 992 3153 511 452 456 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay457 : checkTiltRange 992 3153 511 457 461 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay462 : checkTiltRange 992 3153 511 462 466 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay467 : checkTiltRange 992 3153 511 467 471 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay472 : checkTiltRange 992 3153 511 472 476 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay477 : checkTiltRange 992 3153 511 477 481 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay482 : checkTiltRange 992 3153 511 482 487 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay488 : checkTiltRange 992 3153 511 488 496 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

private theorem replay497 : checkTiltRange 992 3153 511 497 511 witnesses3153 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3153 witnessAt3153
    witnessSize witnessAt3153_eq
  decide +kernel

theorem tilt3153_ok : checkTiltRange 992 3153 511 224 511 witnesses3153 = true :=
  checkTiltRange_join
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay224)
            (replay248))
          (checkTiltRange_join
            (replay258)
            (replay267)))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay276)
            (replay285))
          (checkTiltRange_join
            (replay294)
            (replay303))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay312)
            (replay321))
          (checkTiltRange_join
            (replay330)
            (replay339)))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay348)
            (replay357))
          (checkTiltRange_join
            (replay366)
            (replay375)))))
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay384)
            (replay393))
          (checkTiltRange_join
            (replay402)
            (replay411)))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay420)
            (replay429))
          (checkTiltRange_join
            (replay438)
            (replay447))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay452)
            (replay457))
          (checkTiltRange_join
            (replay462)
            (replay467)))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay472)
            (replay477))
          (checkTiltRange_join
            (replay482)
            (checkTiltRange_join
              (replay488)
              (replay497))))))

#print axioms tilt3153_ok

end Swarm.BBFM7.CentralSharedReplay
