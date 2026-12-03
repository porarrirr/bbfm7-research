import Swarm.Contributions.BBFM7CentralSharedWitnesses1
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedReplayJoin

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem witnessSize : witnesses3448.size = 511 - 255 := by
  decide +kernel

private theorem replay224 : checkTiltRange 1216 3448 511 224 244 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay245 : checkTiltRange 1216 3448 511 245 253 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay254 : checkTiltRange 1216 3448 511 254 260 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay261 : checkTiltRange 1216 3448 511 261 267 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay268 : checkTiltRange 1216 3448 511 268 274 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay275 : checkTiltRange 1216 3448 511 275 281 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay282 : checkTiltRange 1216 3448 511 282 288 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay289 : checkTiltRange 1216 3448 511 289 295 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay296 : checkTiltRange 1216 3448 511 296 302 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay303 : checkTiltRange 1216 3448 511 303 309 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay310 : checkTiltRange 1216 3448 511 310 316 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay317 : checkTiltRange 1216 3448 511 317 323 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay324 : checkTiltRange 1216 3448 511 324 330 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay331 : checkTiltRange 1216 3448 511 331 337 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay338 : checkTiltRange 1216 3448 511 338 344 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay345 : checkTiltRange 1216 3448 511 345 351 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay352 : checkTiltRange 1216 3448 511 352 358 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay359 : checkTiltRange 1216 3448 511 359 365 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay366 : checkTiltRange 1216 3448 511 366 372 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay373 : checkTiltRange 1216 3448 511 373 379 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay380 : checkTiltRange 1216 3448 511 380 386 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay387 : checkTiltRange 1216 3448 511 387 393 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay394 : checkTiltRange 1216 3448 511 394 400 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay401 : checkTiltRange 1216 3448 511 401 407 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay408 : checkTiltRange 1216 3448 511 408 414 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay415 : checkTiltRange 1216 3448 511 415 421 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay422 : checkTiltRange 1216 3448 511 422 428 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay429 : checkTiltRange 1216 3448 511 429 435 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay436 : checkTiltRange 1216 3448 511 436 442 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay443 : checkTiltRange 1216 3448 511 443 449 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay450 : checkTiltRange 1216 3448 511 450 453 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay454 : checkTiltRange 1216 3448 511 454 457 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay458 : checkTiltRange 1216 3448 511 458 461 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay462 : checkTiltRange 1216 3448 511 462 465 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay466 : checkTiltRange 1216 3448 511 466 469 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay470 : checkTiltRange 1216 3448 511 470 473 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay474 : checkTiltRange 1216 3448 511 474 477 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay478 : checkTiltRange 1216 3448 511 478 481 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay482 : checkTiltRange 1216 3448 511 482 486 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay487 : checkTiltRange 1216 3448 511 487 492 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay493 : checkTiltRange 1216 3448 511 493 502 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

private theorem replay503 : checkTiltRange 1216 3448 511 503 511 witnesses3448 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3448 witnessAt3448
    witnessSize witnessAt3448_eq
  decide +kernel

theorem tilt3448_ok : checkTiltRange 1216 3448 511 224 511 witnesses3448 = true :=
  checkTiltRange_join
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay224)
            (replay245))
          (checkTiltRange_join
            (replay254)
            (checkTiltRange_join
              (replay261)
              (replay268))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay275)
            (replay282))
          (checkTiltRange_join
            (replay289)
            (checkTiltRange_join
              (replay296)
              (replay303)))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay310)
            (replay317))
          (checkTiltRange_join
            (replay324)
            (checkTiltRange_join
              (replay331)
              (replay338))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay345)
            (checkTiltRange_join
              (replay352)
              (replay359)))
          (checkTiltRange_join
            (replay366)
            (checkTiltRange_join
              (replay373)
              (replay380))))))
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay387)
            (replay394))
          (checkTiltRange_join
            (replay401)
            (checkTiltRange_join
              (replay408)
              (replay415))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay422)
            (replay429))
          (checkTiltRange_join
            (replay436)
            (checkTiltRange_join
              (replay443)
              (replay450)))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay454)
            (replay458))
          (checkTiltRange_join
            (replay462)
            (checkTiltRange_join
              (replay466)
              (replay470))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay474)
            (checkTiltRange_join
              (replay478)
              (replay482)))
          (checkTiltRange_join
            (replay487)
            (checkTiltRange_join
              (replay493)
              (replay503))))))

#print axioms tilt3448_ok

end Swarm.BBFM7.CentralSharedReplay
