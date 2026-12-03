import Swarm.Contributions.BBFM7CentralSharedWitnesses2
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedReplayJoin

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem witnessSize : witnesses3374.size = 511 - 255 := by
  decide +kernel

private theorem replay224 : checkTiltRange 1152 3374 511 224 245 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay246 : checkTiltRange 1152 3374 511 246 254 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay255 : checkTiltRange 1152 3374 511 255 262 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay263 : checkTiltRange 1152 3374 511 263 270 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay271 : checkTiltRange 1152 3374 511 271 278 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay279 : checkTiltRange 1152 3374 511 279 286 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay287 : checkTiltRange 1152 3374 511 287 294 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay295 : checkTiltRange 1152 3374 511 295 302 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay303 : checkTiltRange 1152 3374 511 303 310 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay311 : checkTiltRange 1152 3374 511 311 318 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay319 : checkTiltRange 1152 3374 511 319 326 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay327 : checkTiltRange 1152 3374 511 327 334 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay335 : checkTiltRange 1152 3374 511 335 342 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay343 : checkTiltRange 1152 3374 511 343 350 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay351 : checkTiltRange 1152 3374 511 351 358 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay359 : checkTiltRange 1152 3374 511 359 366 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay367 : checkTiltRange 1152 3374 511 367 374 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay375 : checkTiltRange 1152 3374 511 375 382 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay383 : checkTiltRange 1152 3374 511 383 390 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay391 : checkTiltRange 1152 3374 511 391 398 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay399 : checkTiltRange 1152 3374 511 399 406 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay407 : checkTiltRange 1152 3374 511 407 414 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay415 : checkTiltRange 1152 3374 511 415 422 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay423 : checkTiltRange 1152 3374 511 423 430 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay431 : checkTiltRange 1152 3374 511 431 438 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay439 : checkTiltRange 1152 3374 511 439 446 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay447 : checkTiltRange 1152 3374 511 447 450 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay451 : checkTiltRange 1152 3374 511 451 454 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay455 : checkTiltRange 1152 3374 511 455 458 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay459 : checkTiltRange 1152 3374 511 459 462 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay463 : checkTiltRange 1152 3374 511 463 466 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay467 : checkTiltRange 1152 3374 511 467 470 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay471 : checkTiltRange 1152 3374 511 471 474 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay475 : checkTiltRange 1152 3374 511 475 478 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay479 : checkTiltRange 1152 3374 511 479 483 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay484 : checkTiltRange 1152 3374 511 484 489 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay490 : checkTiltRange 1152 3374 511 490 497 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

private theorem replay498 : checkTiltRange 1152 3374 511 498 511 witnesses3374 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3374 witnessAt3374
    witnessSize witnessAt3374_eq
  decide +kernel

theorem tilt3374_ok : checkTiltRange 1152 3374 511 224 511 witnesses3374 = true :=
  checkTiltRange_join
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay224)
            (replay246))
          (checkTiltRange_join
            (replay255)
            (replay263)))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay271)
            (replay279))
          (checkTiltRange_join
            (replay287)
            (checkTiltRange_join
              (replay295)
              (replay303)))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay311)
            (replay319))
          (checkTiltRange_join
            (replay327)
            (checkTiltRange_join
              (replay335)
              (replay343))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay351)
            (replay359))
          (checkTiltRange_join
            (replay367)
            (checkTiltRange_join
              (replay375)
              (replay383))))))
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay391)
            (replay399))
          (checkTiltRange_join
            (replay407)
            (replay415)))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay423)
            (replay431))
          (checkTiltRange_join
            (replay439)
            (checkTiltRange_join
              (replay447)
              (replay451)))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay455)
            (replay459))
          (checkTiltRange_join
            (replay463)
            (checkTiltRange_join
              (replay467)
              (replay471))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay475)
            (replay479))
          (checkTiltRange_join
            (replay484)
            (checkTiltRange_join
              (replay490)
              (replay498))))))

#print axioms tilt3374_ok

end Swarm.BBFM7.CentralSharedReplay
