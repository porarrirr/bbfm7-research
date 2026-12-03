import Swarm.Contributions.BBFM7CentralSharedWitnesses1
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedReplayJoin

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem witnessSize : witnesses3857.size = 511 - 255 := by
  decide +kernel

private theorem replay224 : checkTiltRange 2048 3857 511 224 239 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay240 : checkTiltRange 2048 3857 511 240 246 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay247 : checkTiltRange 2048 3857 511 247 251 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay252 : checkTiltRange 2048 3857 511 252 255 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay256 : checkTiltRange 2048 3857 511 256 259 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay260 : checkTiltRange 2048 3857 511 260 263 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay264 : checkTiltRange 2048 3857 511 264 267 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay268 : checkTiltRange 2048 3857 511 268 271 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay272 : checkTiltRange 2048 3857 511 272 275 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay276 : checkTiltRange 2048 3857 511 276 279 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay280 : checkTiltRange 2048 3857 511 280 283 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay284 : checkTiltRange 2048 3857 511 284 287 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay288 : checkTiltRange 2048 3857 511 288 291 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay292 : checkTiltRange 2048 3857 511 292 295 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay296 : checkTiltRange 2048 3857 511 296 299 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay300 : checkTiltRange 2048 3857 511 300 303 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay304 : checkTiltRange 2048 3857 511 304 307 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay308 : checkTiltRange 2048 3857 511 308 311 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay312 : checkTiltRange 2048 3857 511 312 315 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay316 : checkTiltRange 2048 3857 511 316 319 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay320 : checkTiltRange 2048 3857 511 320 323 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay324 : checkTiltRange 2048 3857 511 324 327 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay328 : checkTiltRange 2048 3857 511 328 331 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay332 : checkTiltRange 2048 3857 511 332 335 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay336 : checkTiltRange 2048 3857 511 336 339 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay340 : checkTiltRange 2048 3857 511 340 343 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay344 : checkTiltRange 2048 3857 511 344 347 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay348 : checkTiltRange 2048 3857 511 348 351 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay352 : checkTiltRange 2048 3857 511 352 355 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay356 : checkTiltRange 2048 3857 511 356 359 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay360 : checkTiltRange 2048 3857 511 360 363 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay364 : checkTiltRange 2048 3857 511 364 367 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay368 : checkTiltRange 2048 3857 511 368 371 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay372 : checkTiltRange 2048 3857 511 372 375 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay376 : checkTiltRange 2048 3857 511 376 379 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay380 : checkTiltRange 2048 3857 511 380 383 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay384 : checkTiltRange 2048 3857 511 384 387 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay388 : checkTiltRange 2048 3857 511 388 391 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay392 : checkTiltRange 2048 3857 511 392 395 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay396 : checkTiltRange 2048 3857 511 396 399 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay400 : checkTiltRange 2048 3857 511 400 403 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay404 : checkTiltRange 2048 3857 511 404 407 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay408 : checkTiltRange 2048 3857 511 408 411 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay412 : checkTiltRange 2048 3857 511 412 415 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay416 : checkTiltRange 2048 3857 511 416 419 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay420 : checkTiltRange 2048 3857 511 420 423 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay424 : checkTiltRange 2048 3857 511 424 427 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay428 : checkTiltRange 2048 3857 511 428 431 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay432 : checkTiltRange 2048 3857 511 432 435 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay436 : checkTiltRange 2048 3857 511 436 439 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay440 : checkTiltRange 2048 3857 511 440 443 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay444 : checkTiltRange 2048 3857 511 444 447 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay448 : checkTiltRange 2048 3857 511 448 449 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay450 : checkTiltRange 2048 3857 511 450 451 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay452 : checkTiltRange 2048 3857 511 452 453 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay454 : checkTiltRange 2048 3857 511 454 455 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay456 : checkTiltRange 2048 3857 511 456 457 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay458 : checkTiltRange 2048 3857 511 458 459 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay460 : checkTiltRange 2048 3857 511 460 461 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay462 : checkTiltRange 2048 3857 511 462 463 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay464 : checkTiltRange 2048 3857 511 464 465 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay466 : checkTiltRange 2048 3857 511 466 467 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay468 : checkTiltRange 2048 3857 511 468 469 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay470 : checkTiltRange 2048 3857 511 470 471 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay472 : checkTiltRange 2048 3857 511 472 473 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay474 : checkTiltRange 2048 3857 511 474 475 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay476 : checkTiltRange 2048 3857 511 476 477 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay478 : checkTiltRange 2048 3857 511 478 479 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay480 : checkTiltRange 2048 3857 511 480 481 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay482 : checkTiltRange 2048 3857 511 482 484 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay485 : checkTiltRange 2048 3857 511 485 487 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay488 : checkTiltRange 2048 3857 511 488 491 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay492 : checkTiltRange 2048 3857 511 492 496 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay497 : checkTiltRange 2048 3857 511 497 503 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

private theorem replay504 : checkTiltRange 2048 3857 511 504 511 witnesses3857 = true := by
  apply checkTiltRange_of_boundedRangeUsing _ _ _ _ _ witnesses3857 witnessAt3857
    witnessSize witnessAt3857_eq
  decide +kernel

theorem tilt3857_ok : checkTiltRange 2048 3857 511 224 511 witnesses3857 = true :=
  checkTiltRange_join
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (checkTiltRange_join
              (replay224)
              (replay240))
            (checkTiltRange_join
              (replay247)
              (replay252)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay256)
              (replay260))
            (checkTiltRange_join
              (replay264)
              (checkTiltRange_join
                (replay268)
                (replay272)))))
        (checkTiltRange_join
          (checkTiltRange_join
            (checkTiltRange_join
              (replay276)
              (replay280))
            (checkTiltRange_join
              (replay284)
              (replay288)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay292)
              (replay296))
            (checkTiltRange_join
              (replay300)
              (checkTiltRange_join
                (replay304)
                (replay308))))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (checkTiltRange_join
              (replay312)
              (replay316))
            (checkTiltRange_join
              (replay320)
              (replay324)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay328)
              (replay332))
            (checkTiltRange_join
              (replay336)
              (checkTiltRange_join
                (replay340)
                (replay344)))))
        (checkTiltRange_join
          (checkTiltRange_join
            (checkTiltRange_join
              (replay348)
              (replay352))
            (checkTiltRange_join
              (replay356)
              (checkTiltRange_join
                (replay360)
                (replay364))))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay368)
              (replay372))
            (checkTiltRange_join
              (replay376)
              (checkTiltRange_join
                (replay380)
                (replay384)))))))
    (checkTiltRange_join
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (checkTiltRange_join
              (replay388)
              (replay392))
            (checkTiltRange_join
              (replay396)
              (replay400)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay404)
              (replay408))
            (checkTiltRange_join
              (replay412)
              (checkTiltRange_join
                (replay416)
                (replay420)))))
        (checkTiltRange_join
          (checkTiltRange_join
            (checkTiltRange_join
              (replay424)
              (replay428))
            (checkTiltRange_join
              (replay432)
              (checkTiltRange_join
                (replay436)
                (replay440))))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay444)
              (replay448))
            (checkTiltRange_join
              (replay450)
              (checkTiltRange_join
                (replay452)
                (replay454))))))
      (checkTiltRange_join
        (checkTiltRange_join
          (checkTiltRange_join
            (checkTiltRange_join
              (replay456)
              (replay458))
            (checkTiltRange_join
              (replay460)
              (replay462)))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay464)
              (replay466))
            (checkTiltRange_join
              (replay468)
              (checkTiltRange_join
                (replay470)
                (replay472)))))
        (checkTiltRange_join
          (checkTiltRange_join
            (checkTiltRange_join
              (replay474)
              (replay476))
            (checkTiltRange_join
              (replay478)
              (checkTiltRange_join
                (replay480)
                (replay482))))
          (checkTiltRange_join
            (checkTiltRange_join
              (replay485)
              (replay488))
            (checkTiltRange_join
              (replay492)
              (checkTiltRange_join
                (replay497)
                (replay504)))))))

#print axioms tilt3857_ok

end Swarm.BBFM7.CentralSharedReplay
