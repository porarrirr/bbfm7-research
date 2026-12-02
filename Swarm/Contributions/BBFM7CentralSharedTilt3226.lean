import Swarm.Contributions.BBFM7CentralSharedWitnesses2
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedReplayJoin

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem witnessSize : witnesses3226.size = 511 - 255 := by
  decide +kernel

private theorem replay224 : checkTiltRange 1040 3226 511 224 246 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay247 : checkTiltRange 1040 3226 511 247 256 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay257 : checkTiltRange 1040 3226 511 257 264 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay265 : checkTiltRange 1040 3226 511 265 272 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay273 : checkTiltRange 1040 3226 511 273 280 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay281 : checkTiltRange 1040 3226 511 281 288 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay289 : checkTiltRange 1040 3226 511 289 296 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay297 : checkTiltRange 1040 3226 511 297 304 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay305 : checkTiltRange 1040 3226 511 305 312 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay313 : checkTiltRange 1040 3226 511 313 320 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay321 : checkTiltRange 1040 3226 511 321 328 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay329 : checkTiltRange 1040 3226 511 329 336 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay337 : checkTiltRange 1040 3226 511 337 344 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay345 : checkTiltRange 1040 3226 511 345 352 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay353 : checkTiltRange 1040 3226 511 353 360 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay361 : checkTiltRange 1040 3226 511 361 368 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay369 : checkTiltRange 1040 3226 511 369 376 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay377 : checkTiltRange 1040 3226 511 377 384 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay385 : checkTiltRange 1040 3226 511 385 392 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay393 : checkTiltRange 1040 3226 511 393 400 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay401 : checkTiltRange 1040 3226 511 401 408 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay409 : checkTiltRange 1040 3226 511 409 416 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay417 : checkTiltRange 1040 3226 511 417 424 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay425 : checkTiltRange 1040 3226 511 425 432 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay433 : checkTiltRange 1040 3226 511 433 440 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay441 : checkTiltRange 1040 3226 511 441 448 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay449 : checkTiltRange 1040 3226 511 449 453 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay454 : checkTiltRange 1040 3226 511 454 458 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay459 : checkTiltRange 1040 3226 511 459 463 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay464 : checkTiltRange 1040 3226 511 464 468 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay469 : checkTiltRange 1040 3226 511 469 473 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay474 : checkTiltRange 1040 3226 511 474 478 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay479 : checkTiltRange 1040 3226 511 479 483 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay484 : checkTiltRange 1040 3226 511 484 490 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay491 : checkTiltRange 1040 3226 511 491 501 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

private theorem replay502 : checkTiltRange 1040 3226 511 502 511 witnesses3226 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3226 witnessAt3226
    witnessSize witnessAt3226_eq
  decide +kernel

theorem tilt3226_ok : checkTiltRange 1040 3226 511 224 511 witnesses3226 = true :=
  checkTiltRange_join
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay224)
            (replay247))
          (checkTiltRange_join
            (replay257)
            (replay265)))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay273)
            (replay281))
          (checkTiltRange_join
            (replay289)
            (checkTiltRange_join
              (replay297)
              (replay305)))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay313)
            (replay321))
          (checkTiltRange_join
            (replay329)
            (replay337)))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay345)
            (replay353))
          (checkTiltRange_join
            (replay361)
            (checkTiltRange_join
              (replay369)
              (replay377))))))
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay385)
            (replay393))
          (checkTiltRange_join
            (replay401)
            (replay409)))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay417)
            (replay425))
          (checkTiltRange_join
            (replay433)
            (checkTiltRange_join
              (replay441)
              (replay449)))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay454)
            (replay459))
          (checkTiltRange_join
            (replay464)
            (replay469)))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay474)
            (replay479))
          (checkTiltRange_join
            (replay484)
            (checkTiltRange_join
              (replay491)
              (replay502))))))

#print axioms tilt3226_ok

end Swarm.BBFM7.CentralSharedReplay
