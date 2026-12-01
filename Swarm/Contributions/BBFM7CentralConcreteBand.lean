import Swarm.Contributions.BBFM7CentralConcreteAssembly
import Swarm.Contributions.BBFM7CentralWitness256
import Swarm.Contributions.BBFM7CentralWitness272
import Swarm.Contributions.BBFM7CentralWitness288
import Swarm.Contributions.BBFM7CentralWitness304
import Swarm.Contributions.BBFM7CentralWitness320
import Swarm.Contributions.BBFM7CentralWitness336
import Swarm.Contributions.BBFM7CentralWitness352
import Swarm.Contributions.BBFM7CentralWitness368
import Swarm.Contributions.BBFM7CentralWitness384
import Swarm.Contributions.BBFM7CentralWitness400
import Swarm.Contributions.BBFM7CentralWitness416
import Swarm.Contributions.BBFM7CentralWitness432
import Swarm.Contributions.BBFM7CentralWitness448
import Swarm.Contributions.BBFM7CentralWitness464
import Swarm.Contributions.BBFM7CentralWitness480
import Swarm.Contributions.BBFM7CentralWitness496

/-!
The concrete 6469 accepted witnesses of #362 are the actual inputs to
#345. Every rational geometry test is independently replayed in the
kernel-decision candidates below, rather than treating a CSV or C++ result
as a proof. The ONLY remaining certificate premise in the exported
source theorem is the executable fullReplay Boolean.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralWitnessData
open Swarm.BBFM7.CentralConcreteAssembly
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.SourcePathKernel
open scoped BigOperators

namespace Swarm.BBFM7.CentralConcreteBand

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def allRows : List (List Witness) := [
  row256, row257, row258, row259, row260, row261, row262, row263, row264, row265, row266, row267, row268, row269, row270, row271,
  row272, row273, row274, row275, row276, row277, row278, row279, row280, row281, row282, row283, row284, row285, row286, row287,
  row288, row289, row290, row291, row292, row293, row294, row295, row296, row297, row298, row299, row300, row301, row302, row303,
  row304, row305, row306, row307, row308, row309, row310, row311, row312, row313, row314, row315, row316, row317, row318, row319,
  row320, row321, row322, row323, row324, row325, row326, row327, row328, row329, row330, row331, row332, row333, row334, row335,
  row336, row337, row338, row339, row340, row341, row342, row343, row344, row345, row346, row347, row348, row349, row350, row351,
  row352, row353, row354, row355, row356, row357, row358, row359, row360, row361, row362, row363, row364, row365, row366, row367,
  row368, row369, row370, row371, row372, row373, row374, row375, row376, row377, row378, row379, row380, row381, row382, row383,
  row384, row385, row386, row387, row388, row389, row390, row391, row392, row393, row394, row395, row396, row397, row398, row399,
  row400, row401, row402, row403, row404, row405, row406, row407, row408, row409, row410, row411, row412, row413, row414, row415,
  row416, row417, row418, row419, row420, row421, row422, row423, row424, row425, row426, row427, row428, row429, row430, row431,
  row432, row433, row434, row435, row436, row437, row438, row439, row440, row441, row442, row443, row444, row445, row446, row447,
  row448, row449, row450, row451, row452, row453, row454, row455, row456, row457, row458, row459, row460, row461, row462, row463,
  row464, row465, row466, row467, row468, row469, row470, row471, row472, row473, row474, row475, row476, row477, row478, row479,
  row480, row481, row482, row483, row484, row485, row486, row487, row488, row489, row490, row491, row492, row493, row494, row495,
  row496, row497, row498, row499, row500, row501, row502, row503, row504, row505, row506, row507, row508, row509, row510, row511
]

def concreteRow (M : ℕ) : List Witness := allRows.getD (M-256) []

theorem geometry256 : RowGeometry 256 row256 := by
  decide +kernel

theorem geometry257 : RowGeometry 257 row257 := by
  decide +kernel

theorem geometry258 : RowGeometry 258 row258 := by
  decide +kernel

theorem geometry259 : RowGeometry 259 row259 := by
  decide +kernel

theorem geometry260 : RowGeometry 260 row260 := by
  decide +kernel

theorem geometry261 : RowGeometry 261 row261 := by
  decide +kernel

theorem geometry262 : RowGeometry 262 row262 := by
  decide +kernel

theorem geometry263 : RowGeometry 263 row263 := by
  decide +kernel

theorem geometry264 : RowGeometry 264 row264 := by
  decide +kernel

theorem geometry265 : RowGeometry 265 row265 := by
  decide +kernel

theorem geometry266 : RowGeometry 266 row266 := by
  decide +kernel

theorem geometry267 : RowGeometry 267 row267 := by
  decide +kernel

theorem geometry268 : RowGeometry 268 row268 := by
  decide +kernel

theorem geometry269 : RowGeometry 269 row269 := by
  decide +kernel

theorem geometry270 : RowGeometry 270 row270 := by
  decide +kernel

theorem geometry271 : RowGeometry 271 row271 := by
  decide +kernel

theorem geometry272 : RowGeometry 272 row272 := by
  decide +kernel

theorem geometry273 : RowGeometry 273 row273 := by
  decide +kernel

theorem geometry274 : RowGeometry 274 row274 := by
  decide +kernel

theorem geometry275 : RowGeometry 275 row275 := by
  decide +kernel

theorem geometry276 : RowGeometry 276 row276 := by
  decide +kernel

theorem geometry277 : RowGeometry 277 row277 := by
  decide +kernel

theorem geometry278 : RowGeometry 278 row278 := by
  decide +kernel

theorem geometry279 : RowGeometry 279 row279 := by
  decide +kernel

theorem geometry280 : RowGeometry 280 row280 := by
  decide +kernel

theorem geometry281 : RowGeometry 281 row281 := by
  decide +kernel

theorem geometry282 : RowGeometry 282 row282 := by
  decide +kernel

theorem geometry283 : RowGeometry 283 row283 := by
  decide +kernel

theorem geometry284 : RowGeometry 284 row284 := by
  decide +kernel

theorem geometry285 : RowGeometry 285 row285 := by
  decide +kernel

theorem geometry286 : RowGeometry 286 row286 := by
  decide +kernel

theorem geometry287 : RowGeometry 287 row287 := by
  decide +kernel

theorem geometry288 : RowGeometry 288 row288 := by
  decide +kernel

theorem geometry289 : RowGeometry 289 row289 := by
  decide +kernel

theorem geometry290 : RowGeometry 290 row290 := by
  decide +kernel

theorem geometry291 : RowGeometry 291 row291 := by
  decide +kernel

theorem geometry292 : RowGeometry 292 row292 := by
  decide +kernel

theorem geometry293 : RowGeometry 293 row293 := by
  decide +kernel

theorem geometry294 : RowGeometry 294 row294 := by
  decide +kernel

theorem geometry295 : RowGeometry 295 row295 := by
  decide +kernel

theorem geometry296 : RowGeometry 296 row296 := by
  decide +kernel

theorem geometry297 : RowGeometry 297 row297 := by
  decide +kernel

theorem geometry298 : RowGeometry 298 row298 := by
  decide +kernel

theorem geometry299 : RowGeometry 299 row299 := by
  decide +kernel

theorem geometry300 : RowGeometry 300 row300 := by
  decide +kernel

theorem geometry301 : RowGeometry 301 row301 := by
  decide +kernel

theorem geometry302 : RowGeometry 302 row302 := by
  decide +kernel

theorem geometry303 : RowGeometry 303 row303 := by
  decide +kernel

theorem geometry304 : RowGeometry 304 row304 := by
  decide +kernel

theorem geometry305 : RowGeometry 305 row305 := by
  decide +kernel

theorem geometry306 : RowGeometry 306 row306 := by
  decide +kernel

theorem geometry307 : RowGeometry 307 row307 := by
  decide +kernel

theorem geometry308 : RowGeometry 308 row308 := by
  decide +kernel

theorem geometry309 : RowGeometry 309 row309 := by
  decide +kernel

theorem geometry310 : RowGeometry 310 row310 := by
  decide +kernel

theorem geometry311 : RowGeometry 311 row311 := by
  decide +kernel

theorem geometry312 : RowGeometry 312 row312 := by
  decide +kernel

theorem geometry313 : RowGeometry 313 row313 := by
  decide +kernel

theorem geometry314 : RowGeometry 314 row314 := by
  decide +kernel

theorem geometry315 : RowGeometry 315 row315 := by
  decide +kernel

theorem geometry316 : RowGeometry 316 row316 := by
  decide +kernel

theorem geometry317 : RowGeometry 317 row317 := by
  decide +kernel

theorem geometry318 : RowGeometry 318 row318 := by
  decide +kernel

theorem geometry319 : RowGeometry 319 row319 := by
  decide +kernel

theorem geometry320 : RowGeometry 320 row320 := by
  decide +kernel

theorem geometry321 : RowGeometry 321 row321 := by
  decide +kernel

theorem geometry322 : RowGeometry 322 row322 := by
  decide +kernel

theorem geometry323 : RowGeometry 323 row323 := by
  decide +kernel

theorem geometry324 : RowGeometry 324 row324 := by
  decide +kernel

theorem geometry325 : RowGeometry 325 row325 := by
  decide +kernel

theorem geometry326 : RowGeometry 326 row326 := by
  decide +kernel

theorem geometry327 : RowGeometry 327 row327 := by
  decide +kernel

theorem geometry328 : RowGeometry 328 row328 := by
  decide +kernel

theorem geometry329 : RowGeometry 329 row329 := by
  decide +kernel

theorem geometry330 : RowGeometry 330 row330 := by
  decide +kernel

theorem geometry331 : RowGeometry 331 row331 := by
  decide +kernel

theorem geometry332 : RowGeometry 332 row332 := by
  decide +kernel

theorem geometry333 : RowGeometry 333 row333 := by
  decide +kernel

theorem geometry334 : RowGeometry 334 row334 := by
  decide +kernel

theorem geometry335 : RowGeometry 335 row335 := by
  decide +kernel

theorem geometry336 : RowGeometry 336 row336 := by
  decide +kernel

theorem geometry337 : RowGeometry 337 row337 := by
  decide +kernel

theorem geometry338 : RowGeometry 338 row338 := by
  decide +kernel

theorem geometry339 : RowGeometry 339 row339 := by
  decide +kernel

theorem geometry340 : RowGeometry 340 row340 := by
  decide +kernel

theorem geometry341 : RowGeometry 341 row341 := by
  decide +kernel

theorem geometry342 : RowGeometry 342 row342 := by
  decide +kernel

theorem geometry343 : RowGeometry 343 row343 := by
  decide +kernel

theorem geometry344 : RowGeometry 344 row344 := by
  decide +kernel

theorem geometry345 : RowGeometry 345 row345 := by
  decide +kernel

theorem geometry346 : RowGeometry 346 row346 := by
  decide +kernel

theorem geometry347 : RowGeometry 347 row347 := by
  decide +kernel

theorem geometry348 : RowGeometry 348 row348 := by
  decide +kernel

theorem geometry349 : RowGeometry 349 row349 := by
  decide +kernel

theorem geometry350 : RowGeometry 350 row350 := by
  decide +kernel

theorem geometry351 : RowGeometry 351 row351 := by
  decide +kernel

theorem geometry352 : RowGeometry 352 row352 := by
  decide +kernel

theorem geometry353 : RowGeometry 353 row353 := by
  decide +kernel

theorem geometry354 : RowGeometry 354 row354 := by
  decide +kernel

theorem geometry355 : RowGeometry 355 row355 := by
  decide +kernel

theorem geometry356 : RowGeometry 356 row356 := by
  decide +kernel

theorem geometry357 : RowGeometry 357 row357 := by
  decide +kernel

theorem geometry358 : RowGeometry 358 row358 := by
  decide +kernel

theorem geometry359 : RowGeometry 359 row359 := by
  decide +kernel

theorem geometry360 : RowGeometry 360 row360 := by
  decide +kernel

theorem geometry361 : RowGeometry 361 row361 := by
  decide +kernel

theorem geometry362 : RowGeometry 362 row362 := by
  decide +kernel

theorem geometry363 : RowGeometry 363 row363 := by
  decide +kernel

theorem geometry364 : RowGeometry 364 row364 := by
  decide +kernel

theorem geometry365 : RowGeometry 365 row365 := by
  decide +kernel

theorem geometry366 : RowGeometry 366 row366 := by
  decide +kernel

theorem geometry367 : RowGeometry 367 row367 := by
  decide +kernel

theorem geometry368 : RowGeometry 368 row368 := by
  decide +kernel

theorem geometry369 : RowGeometry 369 row369 := by
  decide +kernel

theorem geometry370 : RowGeometry 370 row370 := by
  decide +kernel

theorem geometry371 : RowGeometry 371 row371 := by
  decide +kernel

theorem geometry372 : RowGeometry 372 row372 := by
  decide +kernel

theorem geometry373 : RowGeometry 373 row373 := by
  decide +kernel

theorem geometry374 : RowGeometry 374 row374 := by
  decide +kernel

theorem geometry375 : RowGeometry 375 row375 := by
  decide +kernel

theorem geometry376 : RowGeometry 376 row376 := by
  decide +kernel

theorem geometry377 : RowGeometry 377 row377 := by
  decide +kernel

theorem geometry378 : RowGeometry 378 row378 := by
  decide +kernel

theorem geometry379 : RowGeometry 379 row379 := by
  decide +kernel

theorem geometry380 : RowGeometry 380 row380 := by
  decide +kernel

theorem geometry381 : RowGeometry 381 row381 := by
  decide +kernel

theorem geometry382 : RowGeometry 382 row382 := by
  decide +kernel

theorem geometry383 : RowGeometry 383 row383 := by
  decide +kernel

theorem geometry384 : RowGeometry 384 row384 := by
  decide +kernel

theorem geometry385 : RowGeometry 385 row385 := by
  decide +kernel

theorem geometry386 : RowGeometry 386 row386 := by
  decide +kernel

theorem geometry387 : RowGeometry 387 row387 := by
  decide +kernel

theorem geometry388 : RowGeometry 388 row388 := by
  decide +kernel

theorem geometry389 : RowGeometry 389 row389 := by
  decide +kernel

theorem geometry390 : RowGeometry 390 row390 := by
  decide +kernel

theorem geometry391 : RowGeometry 391 row391 := by
  decide +kernel

theorem geometry392 : RowGeometry 392 row392 := by
  decide +kernel

theorem geometry393 : RowGeometry 393 row393 := by
  decide +kernel

theorem geometry394 : RowGeometry 394 row394 := by
  decide +kernel

theorem geometry395 : RowGeometry 395 row395 := by
  decide +kernel

theorem geometry396 : RowGeometry 396 row396 := by
  decide +kernel

theorem geometry397 : RowGeometry 397 row397 := by
  decide +kernel

theorem geometry398 : RowGeometry 398 row398 := by
  decide +kernel

theorem geometry399 : RowGeometry 399 row399 := by
  decide +kernel

theorem geometry400 : RowGeometry 400 row400 := by
  decide +kernel

theorem geometry401 : RowGeometry 401 row401 := by
  decide +kernel

theorem geometry402 : RowGeometry 402 row402 := by
  decide +kernel

theorem geometry403 : RowGeometry 403 row403 := by
  decide +kernel

theorem geometry404 : RowGeometry 404 row404 := by
  decide +kernel

theorem geometry405 : RowGeometry 405 row405 := by
  decide +kernel

theorem geometry406 : RowGeometry 406 row406 := by
  decide +kernel

theorem geometry407 : RowGeometry 407 row407 := by
  decide +kernel

theorem geometry408 : RowGeometry 408 row408 := by
  decide +kernel

theorem geometry409 : RowGeometry 409 row409 := by
  decide +kernel

theorem geometry410 : RowGeometry 410 row410 := by
  decide +kernel

theorem geometry411 : RowGeometry 411 row411 := by
  decide +kernel

theorem geometry412 : RowGeometry 412 row412 := by
  decide +kernel

theorem geometry413 : RowGeometry 413 row413 := by
  decide +kernel

theorem geometry414 : RowGeometry 414 row414 := by
  decide +kernel

theorem geometry415 : RowGeometry 415 row415 := by
  decide +kernel

theorem geometry416 : RowGeometry 416 row416 := by
  decide +kernel

theorem geometry417 : RowGeometry 417 row417 := by
  decide +kernel

theorem geometry418 : RowGeometry 418 row418 := by
  decide +kernel

theorem geometry419 : RowGeometry 419 row419 := by
  decide +kernel

theorem geometry420 : RowGeometry 420 row420 := by
  decide +kernel

theorem geometry421 : RowGeometry 421 row421 := by
  decide +kernel

theorem geometry422 : RowGeometry 422 row422 := by
  decide +kernel

theorem geometry423 : RowGeometry 423 row423 := by
  decide +kernel

theorem geometry424 : RowGeometry 424 row424 := by
  decide +kernel

theorem geometry425 : RowGeometry 425 row425 := by
  decide +kernel

theorem geometry426 : RowGeometry 426 row426 := by
  decide +kernel

theorem geometry427 : RowGeometry 427 row427 := by
  decide +kernel

theorem geometry428 : RowGeometry 428 row428 := by
  decide +kernel

theorem geometry429 : RowGeometry 429 row429 := by
  decide +kernel

theorem geometry430 : RowGeometry 430 row430 := by
  decide +kernel

theorem geometry431 : RowGeometry 431 row431 := by
  decide +kernel

theorem geometry432 : RowGeometry 432 row432 := by
  decide +kernel

theorem geometry433 : RowGeometry 433 row433 := by
  decide +kernel

theorem geometry434 : RowGeometry 434 row434 := by
  decide +kernel

theorem geometry435 : RowGeometry 435 row435 := by
  decide +kernel

theorem geometry436 : RowGeometry 436 row436 := by
  decide +kernel

theorem geometry437 : RowGeometry 437 row437 := by
  decide +kernel

theorem geometry438 : RowGeometry 438 row438 := by
  decide +kernel

theorem geometry439 : RowGeometry 439 row439 := by
  decide +kernel

theorem geometry440 : RowGeometry 440 row440 := by
  decide +kernel

theorem geometry441 : RowGeometry 441 row441 := by
  decide +kernel

theorem geometry442 : RowGeometry 442 row442 := by
  decide +kernel

theorem geometry443 : RowGeometry 443 row443 := by
  decide +kernel

theorem geometry444 : RowGeometry 444 row444 := by
  decide +kernel

theorem geometry445 : RowGeometry 445 row445 := by
  decide +kernel

theorem geometry446 : RowGeometry 446 row446 := by
  decide +kernel

theorem geometry447 : RowGeometry 447 row447 := by
  decide +kernel

theorem geometry448 : RowGeometry 448 row448 := by
  decide +kernel

theorem geometry449 : RowGeometry 449 row449 := by
  decide +kernel

theorem geometry450 : RowGeometry 450 row450 := by
  decide +kernel

theorem geometry451 : RowGeometry 451 row451 := by
  decide +kernel

theorem geometry452 : RowGeometry 452 row452 := by
  decide +kernel

theorem geometry453 : RowGeometry 453 row453 := by
  decide +kernel

theorem geometry454 : RowGeometry 454 row454 := by
  decide +kernel

theorem geometry455 : RowGeometry 455 row455 := by
  decide +kernel

theorem geometry456 : RowGeometry 456 row456 := by
  decide +kernel

theorem geometry457 : RowGeometry 457 row457 := by
  decide +kernel

theorem geometry458 : RowGeometry 458 row458 := by
  decide +kernel

theorem geometry459 : RowGeometry 459 row459 := by
  decide +kernel

theorem geometry460 : RowGeometry 460 row460 := by
  decide +kernel

theorem geometry461 : RowGeometry 461 row461 := by
  decide +kernel

theorem geometry462 : RowGeometry 462 row462 := by
  decide +kernel

theorem geometry463 : RowGeometry 463 row463 := by
  decide +kernel

theorem geometry464 : RowGeometry 464 row464 := by
  decide +kernel

theorem geometry465 : RowGeometry 465 row465 := by
  decide +kernel

theorem geometry466 : RowGeometry 466 row466 := by
  decide +kernel

theorem geometry467 : RowGeometry 467 row467 := by
  decide +kernel

theorem geometry468 : RowGeometry 468 row468 := by
  decide +kernel

theorem geometry469 : RowGeometry 469 row469 := by
  decide +kernel

theorem geometry470 : RowGeometry 470 row470 := by
  decide +kernel

theorem geometry471 : RowGeometry 471 row471 := by
  decide +kernel

theorem geometry472 : RowGeometry 472 row472 := by
  decide +kernel

theorem geometry473 : RowGeometry 473 row473 := by
  decide +kernel

theorem geometry474 : RowGeometry 474 row474 := by
  decide +kernel

theorem geometry475 : RowGeometry 475 row475 := by
  decide +kernel

theorem geometry476 : RowGeometry 476 row476 := by
  decide +kernel

theorem geometry477 : RowGeometry 477 row477 := by
  decide +kernel

theorem geometry478 : RowGeometry 478 row478 := by
  decide +kernel

theorem geometry479 : RowGeometry 479 row479 := by
  decide +kernel

theorem geometry480 : RowGeometry 480 row480 := by
  decide +kernel

theorem geometry481 : RowGeometry 481 row481 := by
  decide +kernel

theorem geometry482 : RowGeometry 482 row482 := by
  decide +kernel

theorem geometry483 : RowGeometry 483 row483 := by
  decide +kernel

theorem geometry484 : RowGeometry 484 row484 := by
  decide +kernel

theorem geometry485 : RowGeometry 485 row485 := by
  decide +kernel

theorem geometry486 : RowGeometry 486 row486 := by
  decide +kernel

theorem geometry487 : RowGeometry 487 row487 := by
  decide +kernel

theorem geometry488 : RowGeometry 488 row488 := by
  decide +kernel

theorem geometry489 : RowGeometry 489 row489 := by
  decide +kernel

theorem geometry490 : RowGeometry 490 row490 := by
  decide +kernel

theorem geometry491 : RowGeometry 491 row491 := by
  decide +kernel

theorem geometry492 : RowGeometry 492 row492 := by
  decide +kernel

theorem geometry493 : RowGeometry 493 row493 := by
  decide +kernel

theorem geometry494 : RowGeometry 494 row494 := by
  decide +kernel

theorem geometry495 : RowGeometry 495 row495 := by
  decide +kernel

theorem geometry496 : RowGeometry 496 row496 := by
  decide +kernel

theorem geometry497 : RowGeometry 497 row497 := by
  decide +kernel

theorem geometry498 : RowGeometry 498 row498 := by
  decide +kernel

theorem geometry499 : RowGeometry 499 row499 := by
  decide +kernel

theorem geometry500 : RowGeometry 500 row500 := by
  decide +kernel

theorem geometry501 : RowGeometry 501 row501 := by
  decide +kernel

theorem geometry502 : RowGeometry 502 row502 := by
  decide +kernel

theorem geometry503 : RowGeometry 503 row503 := by
  decide +kernel

theorem geometry504 : RowGeometry 504 row504 := by
  decide +kernel

theorem geometry505 : RowGeometry 505 row505 := by
  decide +kernel

theorem geometry506 : RowGeometry 506 row506 := by
  decide +kernel

theorem geometry507 : RowGeometry 507 row507 := by
  decide +kernel

theorem geometry508 : RowGeometry 508 row508 := by
  decide +kernel

theorem geometry509 : RowGeometry 509 row509 := by
  decide +kernel

theorem geometry510 : RowGeometry 510 row510 := by
  decide +kernel

theorem geometry511 : RowGeometry 511 row511 := by
  decide +kernel

private theorem geometryBlock256 (M : ℕ) (hlo : 256 ≤ M) (hhi : M ≤ 271) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry256
  | exact geometry257
  | exact geometry258
  | exact geometry259
  | exact geometry260
  | exact geometry261
  | exact geometry262
  | exact geometry263
  | exact geometry264
  | exact geometry265
  | exact geometry266
  | exact geometry267
  | exact geometry268
  | exact geometry269
  | exact geometry270
  | exact geometry271

private theorem geometryBlock272 (M : ℕ) (hlo : 272 ≤ M) (hhi : M ≤ 287) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry272
  | exact geometry273
  | exact geometry274
  | exact geometry275
  | exact geometry276
  | exact geometry277
  | exact geometry278
  | exact geometry279
  | exact geometry280
  | exact geometry281
  | exact geometry282
  | exact geometry283
  | exact geometry284
  | exact geometry285
  | exact geometry286
  | exact geometry287

private theorem geometryBlock288 (M : ℕ) (hlo : 288 ≤ M) (hhi : M ≤ 303) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry288
  | exact geometry289
  | exact geometry290
  | exact geometry291
  | exact geometry292
  | exact geometry293
  | exact geometry294
  | exact geometry295
  | exact geometry296
  | exact geometry297
  | exact geometry298
  | exact geometry299
  | exact geometry300
  | exact geometry301
  | exact geometry302
  | exact geometry303

private theorem geometryBlock304 (M : ℕ) (hlo : 304 ≤ M) (hhi : M ≤ 319) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry304
  | exact geometry305
  | exact geometry306
  | exact geometry307
  | exact geometry308
  | exact geometry309
  | exact geometry310
  | exact geometry311
  | exact geometry312
  | exact geometry313
  | exact geometry314
  | exact geometry315
  | exact geometry316
  | exact geometry317
  | exact geometry318
  | exact geometry319

private theorem geometryBlock320 (M : ℕ) (hlo : 320 ≤ M) (hhi : M ≤ 335) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry320
  | exact geometry321
  | exact geometry322
  | exact geometry323
  | exact geometry324
  | exact geometry325
  | exact geometry326
  | exact geometry327
  | exact geometry328
  | exact geometry329
  | exact geometry330
  | exact geometry331
  | exact geometry332
  | exact geometry333
  | exact geometry334
  | exact geometry335

private theorem geometryBlock336 (M : ℕ) (hlo : 336 ≤ M) (hhi : M ≤ 351) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry336
  | exact geometry337
  | exact geometry338
  | exact geometry339
  | exact geometry340
  | exact geometry341
  | exact geometry342
  | exact geometry343
  | exact geometry344
  | exact geometry345
  | exact geometry346
  | exact geometry347
  | exact geometry348
  | exact geometry349
  | exact geometry350
  | exact geometry351

private theorem geometryBlock352 (M : ℕ) (hlo : 352 ≤ M) (hhi : M ≤ 367) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry352
  | exact geometry353
  | exact geometry354
  | exact geometry355
  | exact geometry356
  | exact geometry357
  | exact geometry358
  | exact geometry359
  | exact geometry360
  | exact geometry361
  | exact geometry362
  | exact geometry363
  | exact geometry364
  | exact geometry365
  | exact geometry366
  | exact geometry367

private theorem geometryBlock368 (M : ℕ) (hlo : 368 ≤ M) (hhi : M ≤ 383) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry368
  | exact geometry369
  | exact geometry370
  | exact geometry371
  | exact geometry372
  | exact geometry373
  | exact geometry374
  | exact geometry375
  | exact geometry376
  | exact geometry377
  | exact geometry378
  | exact geometry379
  | exact geometry380
  | exact geometry381
  | exact geometry382
  | exact geometry383

private theorem geometryBlock384 (M : ℕ) (hlo : 384 ≤ M) (hhi : M ≤ 399) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry384
  | exact geometry385
  | exact geometry386
  | exact geometry387
  | exact geometry388
  | exact geometry389
  | exact geometry390
  | exact geometry391
  | exact geometry392
  | exact geometry393
  | exact geometry394
  | exact geometry395
  | exact geometry396
  | exact geometry397
  | exact geometry398
  | exact geometry399

private theorem geometryBlock400 (M : ℕ) (hlo : 400 ≤ M) (hhi : M ≤ 415) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry400
  | exact geometry401
  | exact geometry402
  | exact geometry403
  | exact geometry404
  | exact geometry405
  | exact geometry406
  | exact geometry407
  | exact geometry408
  | exact geometry409
  | exact geometry410
  | exact geometry411
  | exact geometry412
  | exact geometry413
  | exact geometry414
  | exact geometry415

private theorem geometryBlock416 (M : ℕ) (hlo : 416 ≤ M) (hhi : M ≤ 431) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry416
  | exact geometry417
  | exact geometry418
  | exact geometry419
  | exact geometry420
  | exact geometry421
  | exact geometry422
  | exact geometry423
  | exact geometry424
  | exact geometry425
  | exact geometry426
  | exact geometry427
  | exact geometry428
  | exact geometry429
  | exact geometry430
  | exact geometry431

private theorem geometryBlock432 (M : ℕ) (hlo : 432 ≤ M) (hhi : M ≤ 447) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry432
  | exact geometry433
  | exact geometry434
  | exact geometry435
  | exact geometry436
  | exact geometry437
  | exact geometry438
  | exact geometry439
  | exact geometry440
  | exact geometry441
  | exact geometry442
  | exact geometry443
  | exact geometry444
  | exact geometry445
  | exact geometry446
  | exact geometry447

private theorem geometryBlock448 (M : ℕ) (hlo : 448 ≤ M) (hhi : M ≤ 463) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry448
  | exact geometry449
  | exact geometry450
  | exact geometry451
  | exact geometry452
  | exact geometry453
  | exact geometry454
  | exact geometry455
  | exact geometry456
  | exact geometry457
  | exact geometry458
  | exact geometry459
  | exact geometry460
  | exact geometry461
  | exact geometry462
  | exact geometry463

private theorem geometryBlock464 (M : ℕ) (hlo : 464 ≤ M) (hhi : M ≤ 479) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry464
  | exact geometry465
  | exact geometry466
  | exact geometry467
  | exact geometry468
  | exact geometry469
  | exact geometry470
  | exact geometry471
  | exact geometry472
  | exact geometry473
  | exact geometry474
  | exact geometry475
  | exact geometry476
  | exact geometry477
  | exact geometry478
  | exact geometry479

private theorem geometryBlock480 (M : ℕ) (hlo : 480 ≤ M) (hhi : M ≤ 495) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry480
  | exact geometry481
  | exact geometry482
  | exact geometry483
  | exact geometry484
  | exact geometry485
  | exact geometry486
  | exact geometry487
  | exact geometry488
  | exact geometry489
  | exact geometry490
  | exact geometry491
  | exact geometry492
  | exact geometry493
  | exact geometry494
  | exact geometry495

private theorem geometryBlock496 (M : ℕ) (hlo : 496 ≤ M) (hhi : M ≤ 511) :
    RowGeometry M (concreteRow M) := by
  interval_cases M <;> first
  | exact geometry496
  | exact geometry497
  | exact geometry498
  | exact geometry499
  | exact geometry500
  | exact geometry501
  | exact geometry502
  | exact geometry503
  | exact geometry504
  | exact geometry505
  | exact geometry506
  | exact geometry507
  | exact geometry508
  | exact geometry509
  | exact geometry510
  | exact geometry511

theorem concrete_geometry (M : ℕ) (hlo : 256 ≤ M) (hhi : M ≤ 511) :
    RowGeometry M (concreteRow M) := by
  by_cases h256 : M ≤ 271
  · exact geometryBlock256 M (by omega) h256
  by_cases h272 : M ≤ 287
  · exact geometryBlock272 M (by omega) h272
  by_cases h288 : M ≤ 303
  · exact geometryBlock288 M (by omega) h288
  by_cases h304 : M ≤ 319
  · exact geometryBlock304 M (by omega) h304
  by_cases h320 : M ≤ 335
  · exact geometryBlock320 M (by omega) h320
  by_cases h336 : M ≤ 351
  · exact geometryBlock336 M (by omega) h336
  by_cases h352 : M ≤ 367
  · exact geometryBlock352 M (by omega) h352
  by_cases h368 : M ≤ 383
  · exact geometryBlock368 M (by omega) h368
  by_cases h384 : M ≤ 399
  · exact geometryBlock384 M (by omega) h384
  by_cases h400 : M ≤ 415
  · exact geometryBlock400 M (by omega) h400
  by_cases h416 : M ≤ 431
  · exact geometryBlock416 M (by omega) h416
  by_cases h432 : M ≤ 447
  · exact geometryBlock432 M (by omega) h432
  by_cases h448 : M ≤ 463
  · exact geometryBlock448 M (by omega) h448
  by_cases h464 : M ≤ 479
  · exact geometryBlock464 M (by omega) h464
  by_cases h480 : M ≤ 495
  · exact geometryBlock480 M (by omega) h480
  exact geometryBlock496 M (by omega) hhi

/-- Reference acceptance statement. No proof of the equality to true is
asserted. Optimized interval/packed checks must prove this contract (or
a more efficient equivalent contract) inside the kernel. -/
def fullReplay : Bool :=
  (List.range 256).all (fun i => replayCheck (256+i) (concreteRow (256+i)))

theorem replay_row (h : fullReplay = true) (M : ℕ)
    (hlo : 256 ≤ M) (hhi : M ≤ 511) :
    replayCheck M (concreteRow M) = true := by
  have hi : M-256 ∈ List.range 256 := List.mem_range.mpr (by omega)
  have h' : (List.range 256).all (fun i => replayCheck (256+i) (concreteRow (256+i))) = true := h
  have hh := List.all_eq_true.mp h' (M-256) hi
  simpa only [Nat.add_sub_of_le hlo] using hh

/-- The unique coarse mantissa range can be reached for every original
row m>=512. This is independent of the certificate computations. -/
theorem exists_cut (m : ℕ) (hm : 512 ≤ m) :
    ∃ s : ℕ, 1 ≤ s ∧ 256 ≤ levelRow s m ∧ levelRow s m ≤ 511 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hsmall : m/2 ≤ 511
    · refine ⟨1, by decide, ?_, ?_⟩
      · rw [levelRow_eq_div]
        norm_num
        omega
      · rw [levelRow_eq_div]
        simpa using hsmall
    · obtain ⟨s, hs, hl, hu⟩ := ih (m/2) (by omega) (by omega)
      have heq : levelRow (s+1) m = levelRow s (m/2) := by
        rw [levelRow_eq_div, levelRow_eq_div, Nat.div_div_eq_div_mul, pow_succ,
          Nat.mul_comm (2^s) 2]
      exact ⟨s+1, by omega, by simpa only [heq] using hl, by simpa only [heq] using hu⟩

lemma depth_bound (s m : ℕ) (hM : levelRow s m ≤ 511) :
    m < 2^(s+9) := by
  have hlt := CentralIntervalChain.row_lt m (2^s) (by positivity)
  rw [← levelRow_eq_div s m] at hlt
  calc
    m < (levelRow s m+1)*2^s := hlt
    _ ≤ 512*2^s := Nat.mul_le_mul_right _ (by omega)
    _ = 2^(s+9) := by rw [pow_add]; norm_num <;> ring

lemma mean_stable (m d t : ℕ) (z : ℝ) (hd : m < 2^d) :
    CentralIntervalChain.fineMean m (d+t) z =
      CentralIntervalChain.fineMean m d z := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ, CentralIntervalChain.fineMean_succ, ih]
    have hpow : (2:ℕ)^d ≤ 2^(d+t) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv : m / 2^(d+t) = 0 := Nat.div_eq_of_lt (hd.trans_le hpow)
    simp [CentralIntervalChain.fineTerm, hdiv]

lemma mean_eq_complete (m d e : ℕ) (z : ℝ) (hd : m < 2^d) (he : m < 2^e) :
    CentralIntervalChain.fineMean m d z = CentralIntervalChain.fineMean m e z := by
  by_cases h : d ≤ e
  · have h' := mean_stable m d (e-d) z hd
    rw [Nat.add_sub_of_le h] at h'
    exact h'.symm
  · have h' := mean_stable m e (d-e) z he
    rw [Nat.add_sub_of_le (show e ≤ d by omega)] at h'
    exact h'

/-- Concrete accepted chains applied to the actual source for every
original row m>=512 and every complete reference depth. All choices of
cut, roots, geometry, and endpoint are supplied by the construction.
The only unproved computational premise is fullReplay=true. -/
theorem actual_central_band_concrete (h : fullReplay = true)
    (m q d k : ℕ) (hm : 512 ≤ m) (hq : q ≤ 2) (hd : m < 2^d)
    (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m d (Real.exp (-(128:ℝ)/(m:ℝ))) -
      5*(m:ℝ)/128 ≤ (k:ℝ))
    (hkhi : (k:ℝ) ≤ (BinaryResearch.center (2*m):ℝ)-(q:ℝ)/2) :
    let F := sourceFamily m q
    0 < (F.coeff k : ℝ) ∧
    (F.coeff k : ℝ)^2 <
      (2:ℝ)^28*(m:ℝ)^2*((F.coeff k : ℝ)^2-
        (F.coeff (k-1):ℝ)*(F.coeff (k+1):ℝ)) ∧
    F.coeff (k-1)*F.coeff (k+1) < F.coeff k^2 := by
  obtain ⟨s, hs, hl, hu⟩ := exists_cut m hm
  have hbase : if q = 0 then True else 1 ≤ m := by
    split_ifs <;> first | trivial | omega
  have hdepth := depth_bound s m hu
  have he := mean_eq_complete m d (s+9) (Real.exp (-(128:ℝ)/(m:ℝ))) hd hdepth
  rw [he] at hklo
  exact actual_band_of_replay s m q (concreteRow (levelRow s m)) hs hl hu hq hbase
    (concrete_geometry _ hl hu) (replay_row h _ hl hu) k hk hklo hkhi

theorem actual_numB_central_lc_concrete (h : fullReplay = true)
    (m d k : ℕ) (hm : 512 ≤ m) (hd : m < 2^d)
    (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m d (Real.exp (-(128:ℝ)/(m:ℝ))) -
      5*(m:ℝ)/128 ≤ (k:ℝ))
    (hkhi : (k:ℝ) ≤ (BinaryResearch.center (2*m):ℝ)) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) <
      (numB (2*m)).coeff k^2 := by
  have hh := actual_central_band_concrete h m 0 d k hm (by decide) hd hk hklo
    (by simpa using hkhi)
  simpa only [sourceFamily_zero] using hh.2.2

#print axioms concrete_geometry
#print axioms actual_central_band_concrete
#print axioms actual_numB_central_lc_concrete

end Swarm.BBFM7.CentralConcreteBand
