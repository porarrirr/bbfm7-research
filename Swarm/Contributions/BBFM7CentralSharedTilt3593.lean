import Swarm.Contributions.BBFM7CentralSharedWitnesses1
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedReplayJoin

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem witnessSize : witnesses3593.size = 511 - 255 := by
  decide +kernel

private theorem replay224 : checkTiltRange 1392 3593 511 224 243 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay244 : checkTiltRange 1392 3593 511 244 251 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay252 : checkTiltRange 1392 3593 511 252 257 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay258 : checkTiltRange 1392 3593 511 258 263 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay264 : checkTiltRange 1392 3593 511 264 269 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay270 : checkTiltRange 1392 3593 511 270 275 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay276 : checkTiltRange 1392 3593 511 276 281 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay282 : checkTiltRange 1392 3593 511 282 287 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay288 : checkTiltRange 1392 3593 511 288 293 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay294 : checkTiltRange 1392 3593 511 294 299 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay300 : checkTiltRange 1392 3593 511 300 305 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay306 : checkTiltRange 1392 3593 511 306 311 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay312 : checkTiltRange 1392 3593 511 312 317 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay318 : checkTiltRange 1392 3593 511 318 323 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay324 : checkTiltRange 1392 3593 511 324 329 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay330 : checkTiltRange 1392 3593 511 330 335 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay336 : checkTiltRange 1392 3593 511 336 341 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay342 : checkTiltRange 1392 3593 511 342 347 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay348 : checkTiltRange 1392 3593 511 348 353 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay354 : checkTiltRange 1392 3593 511 354 359 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay360 : checkTiltRange 1392 3593 511 360 365 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay366 : checkTiltRange 1392 3593 511 366 371 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay372 : checkTiltRange 1392 3593 511 372 377 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay378 : checkTiltRange 1392 3593 511 378 383 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay384 : checkTiltRange 1392 3593 511 384 389 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay390 : checkTiltRange 1392 3593 511 390 395 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay396 : checkTiltRange 1392 3593 511 396 401 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay402 : checkTiltRange 1392 3593 511 402 407 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay408 : checkTiltRange 1392 3593 511 408 413 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay414 : checkTiltRange 1392 3593 511 414 419 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay420 : checkTiltRange 1392 3593 511 420 425 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay426 : checkTiltRange 1392 3593 511 426 431 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay432 : checkTiltRange 1392 3593 511 432 437 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay438 : checkTiltRange 1392 3593 511 438 443 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay444 : checkTiltRange 1392 3593 511 444 449 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay450 : checkTiltRange 1392 3593 511 450 453 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay454 : checkTiltRange 1392 3593 511 454 457 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay458 : checkTiltRange 1392 3593 511 458 461 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay462 : checkTiltRange 1392 3593 511 462 465 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay466 : checkTiltRange 1392 3593 511 466 469 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay470 : checkTiltRange 1392 3593 511 470 473 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay474 : checkTiltRange 1392 3593 511 474 477 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay478 : checkTiltRange 1392 3593 511 478 481 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay482 : checkTiltRange 1392 3593 511 482 485 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay486 : checkTiltRange 1392 3593 511 486 490 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay491 : checkTiltRange 1392 3593 511 491 497 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

private theorem replay498 : checkTiltRange 1392 3593 511 498 511 witnesses3593 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3593 witnessAt3593
    witnessSize witnessAt3593_eq
  decide +kernel

theorem tilt3593_ok : checkTiltRange 1392 3593 511 224 511 witnesses3593 = true :=
  checkTiltRange_join
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay224)
            (replay244))
          (checkTiltRange_join
            (replay252)
            (checkTiltRange_join
              (replay258)
              (replay264))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay270)
            (checkTiltRange_join
              (replay276)
              (replay282)))
          (checkTiltRange_join
            (replay288)
            (checkTiltRange_join
              (replay294)
              (replay300)))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay306)
            (checkTiltRange_join
              (replay312)
              (replay318)))
          (checkTiltRange_join
            (replay324)
            (checkTiltRange_join
              (replay330)
              (replay336))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay342)
            (checkTiltRange_join
              (replay348)
              (replay354)))
          (checkTiltRange_join
            (replay360)
            (checkTiltRange_join
              (replay366)
              (replay372))))))
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay378)
            (checkTiltRange_join
              (replay384)
              (replay390)))
          (checkTiltRange_join
            (replay396)
            (checkTiltRange_join
              (replay402)
              (replay408))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay414)
            (checkTiltRange_join
              (replay420)
              (replay426)))
          (checkTiltRange_join
            (replay432)
            (checkTiltRange_join
              (replay438)
              (replay444)))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay450)
            (checkTiltRange_join
              (replay454)
              (replay458)))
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
            (replay486)
            (checkTiltRange_join
              (replay491)
              (replay498))))))

#print axioms tilt3593_ok

end Swarm.BBFM7.CentralSharedReplay
