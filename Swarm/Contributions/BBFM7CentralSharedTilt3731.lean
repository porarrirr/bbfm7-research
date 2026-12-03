import Swarm.Contributions.BBFM7CentralSharedWitnesses1
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedReplayJoin

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem witnessSize : witnesses3731.size = 511 - 255 := by
  decide +kernel

private theorem replay224 : checkTiltRange 1648 3731 511 224 241 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay242 : checkTiltRange 1648 3731 511 242 249 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay250 : checkTiltRange 1648 3731 511 250 255 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay256 : checkTiltRange 1648 3731 511 256 260 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay261 : checkTiltRange 1648 3731 511 261 265 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay266 : checkTiltRange 1648 3731 511 266 270 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay271 : checkTiltRange 1648 3731 511 271 275 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay276 : checkTiltRange 1648 3731 511 276 280 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay281 : checkTiltRange 1648 3731 511 281 285 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay286 : checkTiltRange 1648 3731 511 286 290 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay291 : checkTiltRange 1648 3731 511 291 295 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay296 : checkTiltRange 1648 3731 511 296 300 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay301 : checkTiltRange 1648 3731 511 301 305 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay306 : checkTiltRange 1648 3731 511 306 310 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay311 : checkTiltRange 1648 3731 511 311 315 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay316 : checkTiltRange 1648 3731 511 316 320 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay321 : checkTiltRange 1648 3731 511 321 325 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay326 : checkTiltRange 1648 3731 511 326 330 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay331 : checkTiltRange 1648 3731 511 331 335 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay336 : checkTiltRange 1648 3731 511 336 340 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay341 : checkTiltRange 1648 3731 511 341 345 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay346 : checkTiltRange 1648 3731 511 346 350 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay351 : checkTiltRange 1648 3731 511 351 355 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay356 : checkTiltRange 1648 3731 511 356 360 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay361 : checkTiltRange 1648 3731 511 361 365 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay366 : checkTiltRange 1648 3731 511 366 370 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay371 : checkTiltRange 1648 3731 511 371 375 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay376 : checkTiltRange 1648 3731 511 376 380 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay381 : checkTiltRange 1648 3731 511 381 385 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay386 : checkTiltRange 1648 3731 511 386 390 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay391 : checkTiltRange 1648 3731 511 391 395 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay396 : checkTiltRange 1648 3731 511 396 400 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay401 : checkTiltRange 1648 3731 511 401 405 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay406 : checkTiltRange 1648 3731 511 406 410 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay411 : checkTiltRange 1648 3731 511 411 415 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay416 : checkTiltRange 1648 3731 511 416 420 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay421 : checkTiltRange 1648 3731 511 421 425 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay426 : checkTiltRange 1648 3731 511 426 430 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay431 : checkTiltRange 1648 3731 511 431 435 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay436 : checkTiltRange 1648 3731 511 436 440 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay441 : checkTiltRange 1648 3731 511 441 445 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay446 : checkTiltRange 1648 3731 511 446 449 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay450 : checkTiltRange 1648 3731 511 450 452 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay453 : checkTiltRange 1648 3731 511 453 455 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay456 : checkTiltRange 1648 3731 511 456 458 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay459 : checkTiltRange 1648 3731 511 459 461 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay462 : checkTiltRange 1648 3731 511 462 464 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay465 : checkTiltRange 1648 3731 511 465 467 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay468 : checkTiltRange 1648 3731 511 468 470 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay471 : checkTiltRange 1648 3731 511 471 473 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay474 : checkTiltRange 1648 3731 511 474 476 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay477 : checkTiltRange 1648 3731 511 477 479 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay480 : checkTiltRange 1648 3731 511 480 482 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay483 : checkTiltRange 1648 3731 511 483 486 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay487 : checkTiltRange 1648 3731 511 487 490 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay491 : checkTiltRange 1648 3731 511 491 496 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay497 : checkTiltRange 1648 3731 511 497 507 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

private theorem replay508 : checkTiltRange 1648 3731 511 508 511 witnesses3731 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3731 witnessAt3731
    witnessSize witnessAt3731_eq
  decide +kernel

theorem tilt3731_ok : checkTiltRange 1648 3731 511 224 511 witnesses3731 = true :=
  checkTiltRange_join
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay224)
            (checkTiltRange_join
              (replay242)
              (replay250)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay256)
              (replay261))
            (checkTiltRange_join
              (replay266)
              (replay271))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay276)
            (checkTiltRange_join
              (replay281)
              (replay286)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay291)
              (replay296))
            (checkTiltRange_join
              (replay301)
              (replay306)))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay311)
            (checkTiltRange_join
              (replay316)
              (replay321)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay326)
              (replay331))
            (checkTiltRange_join
              (replay336)
              (replay341))))
        (checkTiltRange_join
          (checkTiltRange_join
            (checkTiltRange_join
              (replay346)
              (replay351))
            (checkTiltRange_join
              (replay356)
              (replay361)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay366)
              (replay371))
            (checkTiltRange_join
              (replay376)
              (replay381))))))
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay386)
            (checkTiltRange_join
              (replay391)
              (replay396)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay401)
              (replay406))
            (checkTiltRange_join
              (replay411)
              (replay416))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay421)
            (checkTiltRange_join
              (replay426)
              (replay431)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay436)
              (replay441))
            (checkTiltRange_join
              (replay446)
              (replay450)))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay453)
            (checkTiltRange_join
              (replay456)
              (replay459)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay462)
              (replay465))
            (checkTiltRange_join
              (replay468)
              (replay471))))
        (checkTiltRange_join
          (checkTiltRange_join
            (checkTiltRange_join
              (replay474)
              (replay477))
            (checkTiltRange_join
              (replay480)
              (replay483)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay487)
              (replay491))
            (checkTiltRange_join
              (replay497)
              (replay508))))))

#print axioms tilt3731_ok

end Swarm.BBFM7.CentralSharedReplay
