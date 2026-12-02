import Swarm.Contributions.BBFM7CentralSharedWitnesses1
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedReplayJoin

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem witnessSize : witnesses3796.size = 511 - 255 := by
  decide +kernel

private theorem replay224 : checkTiltRange 1824 3796 511 224 240 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay241 : checkTiltRange 1824 3796 511 241 247 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay248 : checkTiltRange 1824 3796 511 248 253 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay254 : checkTiltRange 1824 3796 511 254 258 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay259 : checkTiltRange 1824 3796 511 259 263 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay264 : checkTiltRange 1824 3796 511 264 268 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay269 : checkTiltRange 1824 3796 511 269 273 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay274 : checkTiltRange 1824 3796 511 274 278 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay279 : checkTiltRange 1824 3796 511 279 283 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay284 : checkTiltRange 1824 3796 511 284 288 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay289 : checkTiltRange 1824 3796 511 289 293 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay294 : checkTiltRange 1824 3796 511 294 298 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay299 : checkTiltRange 1824 3796 511 299 303 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay304 : checkTiltRange 1824 3796 511 304 308 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay309 : checkTiltRange 1824 3796 511 309 313 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay314 : checkTiltRange 1824 3796 511 314 318 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay319 : checkTiltRange 1824 3796 511 319 323 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay324 : checkTiltRange 1824 3796 511 324 328 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay329 : checkTiltRange 1824 3796 511 329 333 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay334 : checkTiltRange 1824 3796 511 334 338 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay339 : checkTiltRange 1824 3796 511 339 343 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay344 : checkTiltRange 1824 3796 511 344 348 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay349 : checkTiltRange 1824 3796 511 349 353 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay354 : checkTiltRange 1824 3796 511 354 358 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay359 : checkTiltRange 1824 3796 511 359 363 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay364 : checkTiltRange 1824 3796 511 364 368 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay369 : checkTiltRange 1824 3796 511 369 373 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay374 : checkTiltRange 1824 3796 511 374 378 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay379 : checkTiltRange 1824 3796 511 379 383 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay384 : checkTiltRange 1824 3796 511 384 388 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay389 : checkTiltRange 1824 3796 511 389 393 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay394 : checkTiltRange 1824 3796 511 394 398 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay399 : checkTiltRange 1824 3796 511 399 403 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay404 : checkTiltRange 1824 3796 511 404 408 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay409 : checkTiltRange 1824 3796 511 409 413 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay414 : checkTiltRange 1824 3796 511 414 418 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay419 : checkTiltRange 1824 3796 511 419 423 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay424 : checkTiltRange 1824 3796 511 424 428 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay429 : checkTiltRange 1824 3796 511 429 433 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay434 : checkTiltRange 1824 3796 511 434 438 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay439 : checkTiltRange 1824 3796 511 439 443 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay444 : checkTiltRange 1824 3796 511 444 448 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay449 : checkTiltRange 1824 3796 511 449 451 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay452 : checkTiltRange 1824 3796 511 452 454 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay455 : checkTiltRange 1824 3796 511 455 457 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay458 : checkTiltRange 1824 3796 511 458 460 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay461 : checkTiltRange 1824 3796 511 461 463 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay464 : checkTiltRange 1824 3796 511 464 466 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay467 : checkTiltRange 1824 3796 511 467 469 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay470 : checkTiltRange 1824 3796 511 470 472 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay473 : checkTiltRange 1824 3796 511 473 475 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay476 : checkTiltRange 1824 3796 511 476 478 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay479 : checkTiltRange 1824 3796 511 479 481 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay482 : checkTiltRange 1824 3796 511 482 484 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay485 : checkTiltRange 1824 3796 511 485 487 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay488 : checkTiltRange 1824 3796 511 488 491 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay492 : checkTiltRange 1824 3796 511 492 496 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay497 : checkTiltRange 1824 3796 511 497 505 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

private theorem replay506 : checkTiltRange 1824 3796 511 506 511 witnesses3796 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3796 witnessAt3796
    witnessSize witnessAt3796_eq
  decide +kernel

theorem tilt3796_ok : checkTiltRange 1824 3796 511 224 511 witnesses3796 = true :=
  checkTiltRange_join
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay224)
            (checkTiltRange_join
              (replay241)
              (replay248)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay254)
              (replay259))
            (checkTiltRange_join
              (replay264)
              (replay269))))
        (checkTiltRange_join
          (checkTiltRange_join
            (replay274)
            (checkTiltRange_join
              (replay279)
              (replay284)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay289)
              (replay294))
            (checkTiltRange_join
              (replay299)
              (replay304)))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay309)
            (checkTiltRange_join
              (replay314)
              (replay319)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay324)
              (replay329))
            (checkTiltRange_join
              (replay334)
              (replay339))))
        (checkTiltRange_join
          (checkTiltRange_join
            (checkTiltRange_join
              (replay344)
              (replay349))
            (checkTiltRange_join
              (replay354)
              (replay359)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay364)
              (replay369))
            (checkTiltRange_join
              (replay374)
              (replay379))))))
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (replay384)
            (checkTiltRange_join
              (replay389)
              (replay394)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay399)
              (replay404))
            (checkTiltRange_join
              (replay409)
              (replay414))))
        (checkTiltRange_join
          (checkTiltRange_join
            (checkTiltRange_join
              (replay419)
              (replay424))
            (checkTiltRange_join
              (replay429)
              (replay434)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay439)
              (replay444))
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
            (checkTiltRange_join
              (replay464)
              (replay467))
            (checkTiltRange_join
              (replay470)
              (replay473))))
        (checkTiltRange_join
          (checkTiltRange_join
            (checkTiltRange_join
              (replay476)
              (replay479))
            (checkTiltRange_join
              (replay482)
              (replay485)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay488)
              (replay492))
            (checkTiltRange_join
              (replay497)
              (replay506))))))

#print axioms tilt3796_ok

end Swarm.BBFM7.CentralSharedReplay
