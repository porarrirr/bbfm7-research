import Swarm.Contributions.BBFM7CentralSharedWitnesses2
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedReplayJoin

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem witnessSize : witnesses3300.size = 511 - 255 := by
  decide +kernel

private theorem replay224 : checkTiltRange 1088 3300 511 224 246 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay247 : checkTiltRange 1088 3300 511 247 255 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay256 : checkTiltRange 1088 3300 511 256 263 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay264 : checkTiltRange 1088 3300 511 264 271 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay272 : checkTiltRange 1088 3300 511 272 279 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay280 : checkTiltRange 1088 3300 511 280 287 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay288 : checkTiltRange 1088 3300 511 288 295 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay296 : checkTiltRange 1088 3300 511 296 303 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay304 : checkTiltRange 1088 3300 511 304 311 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay312 : checkTiltRange 1088 3300 511 312 319 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay320 : checkTiltRange 1088 3300 511 320 327 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay328 : checkTiltRange 1088 3300 511 328 335 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay336 : checkTiltRange 1088 3300 511 336 343 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay344 : checkTiltRange 1088 3300 511 344 351 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay352 : checkTiltRange 1088 3300 511 352 359 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay360 : checkTiltRange 1088 3300 511 360 367 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay368 : checkTiltRange 1088 3300 511 368 375 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay376 : checkTiltRange 1088 3300 511 376 383 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay384 : checkTiltRange 1088 3300 511 384 391 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay392 : checkTiltRange 1088 3300 511 392 399 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay400 : checkTiltRange 1088 3300 511 400 407 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay408 : checkTiltRange 1088 3300 511 408 415 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay416 : checkTiltRange 1088 3300 511 416 423 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay424 : checkTiltRange 1088 3300 511 424 431 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay432 : checkTiltRange 1088 3300 511 432 439 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay440 : checkTiltRange 1088 3300 511 440 447 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay448 : checkTiltRange 1088 3300 511 448 452 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay453 : checkTiltRange 1088 3300 511 453 457 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay458 : checkTiltRange 1088 3300 511 458 462 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay463 : checkTiltRange 1088 3300 511 463 467 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay468 : checkTiltRange 1088 3300 511 468 472 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay473 : checkTiltRange 1088 3300 511 473 477 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay478 : checkTiltRange 1088 3300 511 478 482 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay483 : checkTiltRange 1088 3300 511 483 488 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay489 : checkTiltRange 1088 3300 511 489 496 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

private theorem replay497 : checkTiltRange 1088 3300 511 497 511 witnesses3300 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3300 witnessAt3300
    witnessSize witnessAt3300_eq
  decide +kernel

theorem tilt3300_ok : checkTiltRange 1088 3300 511 224 511 witnesses3300 = true :=
  checkTiltRange_join
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay224)
            (replay247))
          (checkTiltRange_join
            (replay256)
            (replay264)))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay272)
            (replay280))
          (checkTiltRange_join
            (replay288)
            (checkTiltRange_join
              (replay296)
              (replay304)))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay312)
            (replay320))
          (checkTiltRange_join
            (replay328)
            (replay336)))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay344)
            (replay352))
          (checkTiltRange_join
            (replay360)
            (checkTiltRange_join
              (replay368)
              (replay376))))))
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay384)
            (replay392))
          (checkTiltRange_join
            (replay400)
            (replay408)))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay416)
            (replay424))
          (checkTiltRange_join
            (replay432)
            (checkTiltRange_join
              (replay440)
              (replay448)))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay453)
            (replay458))
          (checkTiltRange_join
            (replay463)
            (replay468)))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay473)
            (replay478))
          (checkTiltRange_join
            (replay483)
            (checkTiltRange_join
              (replay489)
              (replay497))))))

#print axioms tilt3300_ok

end Swarm.BBFM7.CentralSharedReplay
