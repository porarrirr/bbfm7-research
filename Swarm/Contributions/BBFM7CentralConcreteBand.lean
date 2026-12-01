import Swarm.Contributions.BBFM7CentralConcreteAssembly
import Swarm.Contributions.BBFM7CentralConcreteGeometry256
import Swarm.Contributions.BBFM7CentralConcreteGeometry384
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
