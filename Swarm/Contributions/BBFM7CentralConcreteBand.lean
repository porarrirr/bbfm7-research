import Swarm.Contributions.BBFM7CentralConcreteAssembly
import Swarm.Contributions.BBFM7CentralConcreteRows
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
open Swarm.BBFM7.SourcePathKernel.JointMoments
open scoped BigOperators

namespace Swarm.BBFM7.CentralConcreteBand

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Reference acceptance statement. Geometry is not recomputed here:
it follows logically from the independently accepted rowCheck certificates.
No proof of the equality to true is asserted. Optimized interval/packed
checks must prove this contract (or a more efficient equivalent contract)
inside the kernel. -/
def fullReplay : Bool :=
  (List.range 256).all (fun i => replayCheck (256+i) (concreteRow (256+i)))

theorem replay_row (h : fullReplay = true) (M : ℕ)
    (hlo : 256 ≤ M) (hhi : M ≤ 511) :
    replayCheck M (concreteRow M) = true := by
  have hi : M-256 ∈ List.range 256 := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp h (M-256) hi
  simpa only [Nat.add_sub_of_le hlo] using hh

/-- The rational geometry is derived from the rowCheck certificates already
kernel-replayed in #362. This proof performs no additional witness arithmetic. -/
theorem concrete_geometry (_h : fullReplay = true) (M : ℕ)
    (hlo : 256 ≤ M) (hhi : M ≤ 511) :
    RowGeometry M (concreteRow M) := by
  interval_cases M
  · exact rowGeometry_of_rowCheck 256 row256 row256_ok
  · exact rowGeometry_of_rowCheck 257 row257 row257_ok
  · exact rowGeometry_of_rowCheck 258 row258 row258_ok
  · exact rowGeometry_of_rowCheck 259 row259 row259_ok
  · exact rowGeometry_of_rowCheck 260 row260 row260_ok
  · exact rowGeometry_of_rowCheck 261 row261 row261_ok
  · exact rowGeometry_of_rowCheck 262 row262 row262_ok
  · exact rowGeometry_of_rowCheck 263 row263 row263_ok
  · exact rowGeometry_of_rowCheck 264 row264 row264_ok
  · exact rowGeometry_of_rowCheck 265 row265 row265_ok
  · exact rowGeometry_of_rowCheck 266 row266 row266_ok
  · exact rowGeometry_of_rowCheck 267 row267 row267_ok
  · exact rowGeometry_of_rowCheck 268 row268 row268_ok
  · exact rowGeometry_of_rowCheck 269 row269 row269_ok
  · exact rowGeometry_of_rowCheck 270 row270 row270_ok
  · exact rowGeometry_of_rowCheck 271 row271 row271_ok
  · exact rowGeometry_of_rowCheck 272 row272 row272_ok
  · exact rowGeometry_of_rowCheck 273 row273 row273_ok
  · exact rowGeometry_of_rowCheck 274 row274 row274_ok
  · exact rowGeometry_of_rowCheck 275 row275 row275_ok
  · exact rowGeometry_of_rowCheck 276 row276 row276_ok
  · exact rowGeometry_of_rowCheck 277 row277 row277_ok
  · exact rowGeometry_of_rowCheck 278 row278 row278_ok
  · exact rowGeometry_of_rowCheck 279 row279 row279_ok
  · exact rowGeometry_of_rowCheck 280 row280 row280_ok
  · exact rowGeometry_of_rowCheck 281 row281 row281_ok
  · exact rowGeometry_of_rowCheck 282 row282 row282_ok
  · exact rowGeometry_of_rowCheck 283 row283 row283_ok
  · exact rowGeometry_of_rowCheck 284 row284 row284_ok
  · exact rowGeometry_of_rowCheck 285 row285 row285_ok
  · exact rowGeometry_of_rowCheck 286 row286 row286_ok
  · exact rowGeometry_of_rowCheck 287 row287 row287_ok
  · exact rowGeometry_of_rowCheck 288 row288 row288_ok
  · exact rowGeometry_of_rowCheck 289 row289 row289_ok
  · exact rowGeometry_of_rowCheck 290 row290 row290_ok
  · exact rowGeometry_of_rowCheck 291 row291 row291_ok
  · exact rowGeometry_of_rowCheck 292 row292 row292_ok
  · exact rowGeometry_of_rowCheck 293 row293 row293_ok
  · exact rowGeometry_of_rowCheck 294 row294 row294_ok
  · exact rowGeometry_of_rowCheck 295 row295 row295_ok
  · exact rowGeometry_of_rowCheck 296 row296 row296_ok
  · exact rowGeometry_of_rowCheck 297 row297 row297_ok
  · exact rowGeometry_of_rowCheck 298 row298 row298_ok
  · exact rowGeometry_of_rowCheck 299 row299 row299_ok
  · exact rowGeometry_of_rowCheck 300 row300 row300_ok
  · exact rowGeometry_of_rowCheck 301 row301 row301_ok
  · exact rowGeometry_of_rowCheck 302 row302 row302_ok
  · exact rowGeometry_of_rowCheck 303 row303 row303_ok
  · exact rowGeometry_of_rowCheck 304 row304 row304_ok
  · exact rowGeometry_of_rowCheck 305 row305 row305_ok
  · exact rowGeometry_of_rowCheck 306 row306 row306_ok
  · exact rowGeometry_of_rowCheck 307 row307 row307_ok
  · exact rowGeometry_of_rowCheck 308 row308 row308_ok
  · exact rowGeometry_of_rowCheck 309 row309 row309_ok
  · exact rowGeometry_of_rowCheck 310 row310 row310_ok
  · exact rowGeometry_of_rowCheck 311 row311 row311_ok
  · exact rowGeometry_of_rowCheck 312 row312 row312_ok
  · exact rowGeometry_of_rowCheck 313 row313 row313_ok
  · exact rowGeometry_of_rowCheck 314 row314 row314_ok
  · exact rowGeometry_of_rowCheck 315 row315 row315_ok
  · exact rowGeometry_of_rowCheck 316 row316 row316_ok
  · exact rowGeometry_of_rowCheck 317 row317 row317_ok
  · exact rowGeometry_of_rowCheck 318 row318 row318_ok
  · exact rowGeometry_of_rowCheck 319 row319 row319_ok
  · exact rowGeometry_of_rowCheck 320 row320 row320_ok
  · exact rowGeometry_of_rowCheck 321 row321 row321_ok
  · exact rowGeometry_of_rowCheck 322 row322 row322_ok
  · exact rowGeometry_of_rowCheck 323 row323 row323_ok
  · exact rowGeometry_of_rowCheck 324 row324 row324_ok
  · exact rowGeometry_of_rowCheck 325 row325 row325_ok
  · exact rowGeometry_of_rowCheck 326 row326 row326_ok
  · exact rowGeometry_of_rowCheck 327 row327 row327_ok
  · exact rowGeometry_of_rowCheck 328 row328 row328_ok
  · exact rowGeometry_of_rowCheck 329 row329 row329_ok
  · exact rowGeometry_of_rowCheck 330 row330 row330_ok
  · exact rowGeometry_of_rowCheck 331 row331 row331_ok
  · exact rowGeometry_of_rowCheck 332 row332 row332_ok
  · exact rowGeometry_of_rowCheck 333 row333 row333_ok
  · exact rowGeometry_of_rowCheck 334 row334 row334_ok
  · exact rowGeometry_of_rowCheck 335 row335 row335_ok
  · exact rowGeometry_of_rowCheck 336 row336 row336_ok
  · exact rowGeometry_of_rowCheck 337 row337 row337_ok
  · exact rowGeometry_of_rowCheck 338 row338 row338_ok
  · exact rowGeometry_of_rowCheck 339 row339 row339_ok
  · exact rowGeometry_of_rowCheck 340 row340 row340_ok
  · exact rowGeometry_of_rowCheck 341 row341 row341_ok
  · exact rowGeometry_of_rowCheck 342 row342 row342_ok
  · exact rowGeometry_of_rowCheck 343 row343 row343_ok
  · exact rowGeometry_of_rowCheck 344 row344 row344_ok
  · exact rowGeometry_of_rowCheck 345 row345 row345_ok
  · exact rowGeometry_of_rowCheck 346 row346 row346_ok
  · exact rowGeometry_of_rowCheck 347 row347 row347_ok
  · exact rowGeometry_of_rowCheck 348 row348 row348_ok
  · exact rowGeometry_of_rowCheck 349 row349 row349_ok
  · exact rowGeometry_of_rowCheck 350 row350 row350_ok
  · exact rowGeometry_of_rowCheck 351 row351 row351_ok
  · exact rowGeometry_of_rowCheck 352 row352 row352_ok
  · exact rowGeometry_of_rowCheck 353 row353 row353_ok
  · exact rowGeometry_of_rowCheck 354 row354 row354_ok
  · exact rowGeometry_of_rowCheck 355 row355 row355_ok
  · exact rowGeometry_of_rowCheck 356 row356 row356_ok
  · exact rowGeometry_of_rowCheck 357 row357 row357_ok
  · exact rowGeometry_of_rowCheck 358 row358 row358_ok
  · exact rowGeometry_of_rowCheck 359 row359 row359_ok
  · exact rowGeometry_of_rowCheck 360 row360 row360_ok
  · exact rowGeometry_of_rowCheck 361 row361 row361_ok
  · exact rowGeometry_of_rowCheck 362 row362 row362_ok
  · exact rowGeometry_of_rowCheck 363 row363 row363_ok
  · exact rowGeometry_of_rowCheck 364 row364 row364_ok
  · exact rowGeometry_of_rowCheck 365 row365 row365_ok
  · exact rowGeometry_of_rowCheck 366 row366 row366_ok
  · exact rowGeometry_of_rowCheck 367 row367 row367_ok
  · exact rowGeometry_of_rowCheck 368 row368 row368_ok
  · exact rowGeometry_of_rowCheck 369 row369 row369_ok
  · exact rowGeometry_of_rowCheck 370 row370 row370_ok
  · exact rowGeometry_of_rowCheck 371 row371 row371_ok
  · exact rowGeometry_of_rowCheck 372 row372 row372_ok
  · exact rowGeometry_of_rowCheck 373 row373 row373_ok
  · exact rowGeometry_of_rowCheck 374 row374 row374_ok
  · exact rowGeometry_of_rowCheck 375 row375 row375_ok
  · exact rowGeometry_of_rowCheck 376 row376 row376_ok
  · exact rowGeometry_of_rowCheck 377 row377 row377_ok
  · exact rowGeometry_of_rowCheck 378 row378 row378_ok
  · exact rowGeometry_of_rowCheck 379 row379 row379_ok
  · exact rowGeometry_of_rowCheck 380 row380 row380_ok
  · exact rowGeometry_of_rowCheck 381 row381 row381_ok
  · exact rowGeometry_of_rowCheck 382 row382 row382_ok
  · exact rowGeometry_of_rowCheck 383 row383 row383_ok
  · exact rowGeometry_of_rowCheck 384 row384 row384_ok
  · exact rowGeometry_of_rowCheck 385 row385 row385_ok
  · exact rowGeometry_of_rowCheck 386 row386 row386_ok
  · exact rowGeometry_of_rowCheck 387 row387 row387_ok
  · exact rowGeometry_of_rowCheck 388 row388 row388_ok
  · exact rowGeometry_of_rowCheck 389 row389 row389_ok
  · exact rowGeometry_of_rowCheck 390 row390 row390_ok
  · exact rowGeometry_of_rowCheck 391 row391 row391_ok
  · exact rowGeometry_of_rowCheck 392 row392 row392_ok
  · exact rowGeometry_of_rowCheck 393 row393 row393_ok
  · exact rowGeometry_of_rowCheck 394 row394 row394_ok
  · exact rowGeometry_of_rowCheck 395 row395 row395_ok
  · exact rowGeometry_of_rowCheck 396 row396 row396_ok
  · exact rowGeometry_of_rowCheck 397 row397 row397_ok
  · exact rowGeometry_of_rowCheck 398 row398 row398_ok
  · exact rowGeometry_of_rowCheck 399 row399 row399_ok
  · exact rowGeometry_of_rowCheck 400 row400 row400_ok
  · exact rowGeometry_of_rowCheck 401 row401 row401_ok
  · exact rowGeometry_of_rowCheck 402 row402 row402_ok
  · exact rowGeometry_of_rowCheck 403 row403 row403_ok
  · exact rowGeometry_of_rowCheck 404 row404 row404_ok
  · exact rowGeometry_of_rowCheck 405 row405 row405_ok
  · exact rowGeometry_of_rowCheck 406 row406 row406_ok
  · exact rowGeometry_of_rowCheck 407 row407 row407_ok
  · exact rowGeometry_of_rowCheck 408 row408 row408_ok
  · exact rowGeometry_of_rowCheck 409 row409 row409_ok
  · exact rowGeometry_of_rowCheck 410 row410 row410_ok
  · exact rowGeometry_of_rowCheck 411 row411 row411_ok
  · exact rowGeometry_of_rowCheck 412 row412 row412_ok
  · exact rowGeometry_of_rowCheck 413 row413 row413_ok
  · exact rowGeometry_of_rowCheck 414 row414 row414_ok
  · exact rowGeometry_of_rowCheck 415 row415 row415_ok
  · exact rowGeometry_of_rowCheck 416 row416 row416_ok
  · exact rowGeometry_of_rowCheck 417 row417 row417_ok
  · exact rowGeometry_of_rowCheck 418 row418 row418_ok
  · exact rowGeometry_of_rowCheck 419 row419 row419_ok
  · exact rowGeometry_of_rowCheck 420 row420 row420_ok
  · exact rowGeometry_of_rowCheck 421 row421 row421_ok
  · exact rowGeometry_of_rowCheck 422 row422 row422_ok
  · exact rowGeometry_of_rowCheck 423 row423 row423_ok
  · exact rowGeometry_of_rowCheck 424 row424 row424_ok
  · exact rowGeometry_of_rowCheck 425 row425 row425_ok
  · exact rowGeometry_of_rowCheck 426 row426 row426_ok
  · exact rowGeometry_of_rowCheck 427 row427 row427_ok
  · exact rowGeometry_of_rowCheck 428 row428 row428_ok
  · exact rowGeometry_of_rowCheck 429 row429 row429_ok
  · exact rowGeometry_of_rowCheck 430 row430 row430_ok
  · exact rowGeometry_of_rowCheck 431 row431 row431_ok
  · exact rowGeometry_of_rowCheck 432 row432 row432_ok
  · exact rowGeometry_of_rowCheck 433 row433 row433_ok
  · exact rowGeometry_of_rowCheck 434 row434 row434_ok
  · exact rowGeometry_of_rowCheck 435 row435 row435_ok
  · exact rowGeometry_of_rowCheck 436 row436 row436_ok
  · exact rowGeometry_of_rowCheck 437 row437 row437_ok
  · exact rowGeometry_of_rowCheck 438 row438 row438_ok
  · exact rowGeometry_of_rowCheck 439 row439 row439_ok
  · exact rowGeometry_of_rowCheck 440 row440 row440_ok
  · exact rowGeometry_of_rowCheck 441 row441 row441_ok
  · exact rowGeometry_of_rowCheck 442 row442 row442_ok
  · exact rowGeometry_of_rowCheck 443 row443 row443_ok
  · exact rowGeometry_of_rowCheck 444 row444 row444_ok
  · exact rowGeometry_of_rowCheck 445 row445 row445_ok
  · exact rowGeometry_of_rowCheck 446 row446 row446_ok
  · exact rowGeometry_of_rowCheck 447 row447 row447_ok
  · exact rowGeometry_of_rowCheck 448 row448 row448_ok
  · exact rowGeometry_of_rowCheck 449 row449 row449_ok
  · exact rowGeometry_of_rowCheck 450 row450 row450_ok
  · exact rowGeometry_of_rowCheck 451 row451 row451_ok
  · exact rowGeometry_of_rowCheck 452 row452 row452_ok
  · exact rowGeometry_of_rowCheck 453 row453 row453_ok
  · exact rowGeometry_of_rowCheck 454 row454 row454_ok
  · exact rowGeometry_of_rowCheck 455 row455 row455_ok
  · exact rowGeometry_of_rowCheck 456 row456 row456_ok
  · exact rowGeometry_of_rowCheck 457 row457 row457_ok
  · exact rowGeometry_of_rowCheck 458 row458 row458_ok
  · exact rowGeometry_of_rowCheck 459 row459 row459_ok
  · exact rowGeometry_of_rowCheck 460 row460 row460_ok
  · exact rowGeometry_of_rowCheck 461 row461 row461_ok
  · exact rowGeometry_of_rowCheck 462 row462 row462_ok
  · exact rowGeometry_of_rowCheck 463 row463 row463_ok
  · exact rowGeometry_of_rowCheck 464 row464 row464_ok
  · exact rowGeometry_of_rowCheck 465 row465 row465_ok
  · exact rowGeometry_of_rowCheck 466 row466 row466_ok
  · exact rowGeometry_of_rowCheck 467 row467 row467_ok
  · exact rowGeometry_of_rowCheck 468 row468 row468_ok
  · exact rowGeometry_of_rowCheck 469 row469 row469_ok
  · exact rowGeometry_of_rowCheck 470 row470 row470_ok
  · exact rowGeometry_of_rowCheck 471 row471 row471_ok
  · exact rowGeometry_of_rowCheck 472 row472 row472_ok
  · exact rowGeometry_of_rowCheck 473 row473 row473_ok
  · exact rowGeometry_of_rowCheck 474 row474 row474_ok
  · exact rowGeometry_of_rowCheck 475 row475 row475_ok
  · exact rowGeometry_of_rowCheck 476 row476 row476_ok
  · exact rowGeometry_of_rowCheck 477 row477 row477_ok
  · exact rowGeometry_of_rowCheck 478 row478 row478_ok
  · exact rowGeometry_of_rowCheck 479 row479 row479_ok
  · exact rowGeometry_of_rowCheck 480 row480 row480_ok
  · exact rowGeometry_of_rowCheck 481 row481 row481_ok
  · exact rowGeometry_of_rowCheck 482 row482 row482_ok
  · exact rowGeometry_of_rowCheck 483 row483 row483_ok
  · exact rowGeometry_of_rowCheck 484 row484 row484_ok
  · exact rowGeometry_of_rowCheck 485 row485 row485_ok
  · exact rowGeometry_of_rowCheck 486 row486 row486_ok
  · exact rowGeometry_of_rowCheck 487 row487 row487_ok
  · exact rowGeometry_of_rowCheck 488 row488 row488_ok
  · exact rowGeometry_of_rowCheck 489 row489 row489_ok
  · exact rowGeometry_of_rowCheck 490 row490 row490_ok
  · exact rowGeometry_of_rowCheck 491 row491 row491_ok
  · exact rowGeometry_of_rowCheck 492 row492 row492_ok
  · exact rowGeometry_of_rowCheck 493 row493 row493_ok
  · exact rowGeometry_of_rowCheck 494 row494 row494_ok
  · exact rowGeometry_of_rowCheck 495 row495 row495_ok
  · exact rowGeometry_of_rowCheck 496 row496 row496_ok
  · exact rowGeometry_of_rowCheck 497 row497 row497_ok
  · exact rowGeometry_of_rowCheck 498 row498 row498_ok
  · exact rowGeometry_of_rowCheck 499 row499 row499_ok
  · exact rowGeometry_of_rowCheck 500 row500 row500_ok
  · exact rowGeometry_of_rowCheck 501 row501 row501_ok
  · exact rowGeometry_of_rowCheck 502 row502 row502_ok
  · exact rowGeometry_of_rowCheck 503 row503 row503_ok
  · exact rowGeometry_of_rowCheck 504 row504 row504_ok
  · exact rowGeometry_of_rowCheck 505 row505 row505_ok
  · exact rowGeometry_of_rowCheck 506 row506 row506_ok
  · exact rowGeometry_of_rowCheck 507 row507 row507_ok
  · exact rowGeometry_of_rowCheck 508 row508 row508_ok
  · exact rowGeometry_of_rowCheck 509 row509 row509_ok
  · exact rowGeometry_of_rowCheck 510 row510 row510_ok
  · exact rowGeometry_of_rowCheck 511 row511 row511_ok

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
    _ = 2^(s+9) := by
      rw [pow_add]
      norm_num
      ring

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
    cases q with
    | zero => trivial
    | succ q => exact le_trans (show 1 ≤ 512 by norm_num) hm
  have hdepth := depth_bound s m hu
  have he := mean_eq_complete m d (s+9) (Real.exp (-(128:ℝ)/(m:ℝ))) hd hdepth
  rw [he] at hklo
  exact actual_band_of_replay s m q (concreteRow (levelRow s m)) hs hl hu hq hbase
    (concrete_geometry h (levelRow s m) hl hu) (replay_row h (levelRow s m) hl hu) k hk hklo hkhi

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
