import Swarm.Contributions.BBFM7CentralSharedWitnesses1
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedReplayJoin

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem witnessSize : witnesses3663.size = 511 - 255 := by
  decide +kernel

private theorem replay224 : checkTiltRange 1520 3663 511 224 242 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay243 : checkTiltRange 1520 3663 511 243 250 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay251 : checkTiltRange 1520 3663 511 251 256 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay257 : checkTiltRange 1520 3663 511 257 262 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay263 : checkTiltRange 1520 3663 511 263 268 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay269 : checkTiltRange 1520 3663 511 269 274 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay275 : checkTiltRange 1520 3663 511 275 280 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay281 : checkTiltRange 1520 3663 511 281 286 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay287 : checkTiltRange 1520 3663 511 287 292 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay293 : checkTiltRange 1520 3663 511 293 298 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay299 : checkTiltRange 1520 3663 511 299 304 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay305 : checkTiltRange 1520 3663 511 305 310 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay311 : checkTiltRange 1520 3663 511 311 316 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay317 : checkTiltRange 1520 3663 511 317 322 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay323 : checkTiltRange 1520 3663 511 323 328 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay329 : checkTiltRange 1520 3663 511 329 334 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay335 : checkTiltRange 1520 3663 511 335 340 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay341 : checkTiltRange 1520 3663 511 341 346 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay347 : checkTiltRange 1520 3663 511 347 352 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay353 : checkTiltRange 1520 3663 511 353 358 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay359 : checkTiltRange 1520 3663 511 359 364 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay365 : checkTiltRange 1520 3663 511 365 370 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay371 : checkTiltRange 1520 3663 511 371 376 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay377 : checkTiltRange 1520 3663 511 377 382 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay383 : checkTiltRange 1520 3663 511 383 388 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay389 : checkTiltRange 1520 3663 511 389 394 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay395 : checkTiltRange 1520 3663 511 395 400 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay401 : checkTiltRange 1520 3663 511 401 406 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay407 : checkTiltRange 1520 3663 511 407 412 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay413 : checkTiltRange 1520 3663 511 413 418 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay419 : checkTiltRange 1520 3663 511 419 424 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay425 : checkTiltRange 1520 3663 511 425 430 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay431 : checkTiltRange 1520 3663 511 431 436 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay437 : checkTiltRange 1520 3663 511 437 442 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay443 : checkTiltRange 1520 3663 511 443 448 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay449 : checkTiltRange 1520 3663 511 449 451 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay452 : checkTiltRange 1520 3663 511 452 454 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay455 : checkTiltRange 1520 3663 511 455 457 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay458 : checkTiltRange 1520 3663 511 458 460 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay461 : checkTiltRange 1520 3663 511 461 463 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay464 : checkTiltRange 1520 3663 511 464 466 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay467 : checkTiltRange 1520 3663 511 467 469 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay470 : checkTiltRange 1520 3663 511 470 472 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay473 : checkTiltRange 1520 3663 511 473 475 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay476 : checkTiltRange 1520 3663 511 476 478 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay479 : checkTiltRange 1520 3663 511 479 481 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay482 : checkTiltRange 1520 3663 511 482 485 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay486 : checkTiltRange 1520 3663 511 486 490 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay491 : checkTiltRange 1520 3663 511 491 496 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

private theorem replay497 : checkTiltRange 1520 3663 511 497 511 witnesses3663 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3663 witnessAt3663
    witnessSize witnessAt3663_eq
  decide +kernel

theorem tilt3663_ok : checkTiltRange 1520 3663 511 224 511 witnesses3663 = true :=
  checkTiltRange_join
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay224)
            (checkTiltRange_join
              (replay243)
              (replay251)))
          (checkTiltRange_join
            (replay257)
            (checkTiltRange_join
              (replay263)
              (replay269))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay275)
            (checkTiltRange_join
              (replay281)
              (replay287)))
          (checkTiltRange_join
            (replay293)
            (checkTiltRange_join
              (replay299)
              (replay305)))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay311)
            (checkTiltRange_join
              (replay317)
              (replay323)))
          (checkTiltRange_join
            (replay329)
            (checkTiltRange_join
              (replay335)
              (replay341))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay347)
            (checkTiltRange_join
              (replay353)
              (replay359)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay365)
              (replay371))
            (checkTiltRange_join
              (replay377)
              (replay383))))))
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay389)
            (checkTiltRange_join
              (replay395)
              (replay401)))
          (checkTiltRange_join
            (replay407)
            (checkTiltRange_join
              (replay413)
              (replay419))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay425)
            (checkTiltRange_join
              (replay431)
              (replay437)))
          (checkTiltRange_join
            (replay443)
            (checkTiltRange_join
              (replay449)
              (replay452)))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay455)
            (checkTiltRange_join
              (replay458)
              (replay461)))
          (checkTiltRange_join
            (replay464)
            (checkTiltRange_join
              (replay467)
              (replay470))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay473)
            (checkTiltRange_join
              (replay476)
              (replay479)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay482)
              (replay486))
            (checkTiltRange_join
              (replay491)
              (replay497))))))

#print axioms tilt3663_ok

end Swarm.BBFM7.CentralSharedReplay
