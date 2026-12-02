import Swarm.Contributions.BBFM7ModerateArcSource

open Finset MeasureTheory Set Polynomial BinaryResearch
open scoped BigOperators Interval

namespace Swarm.BBFM7.TangentOuterArc
open SourcePathKernel.JointFourier.CenteredBits
noncomputable section

structure Cell where
  l : ℕ
  u : ℕ
  a : ℕ
  vu : ℕ
  dl : ℕ
  deriving DecidableEq

def gridPoint (i : ℕ) : ℝ := 1/3+5*(i:ℝ)/(9*256)
def Cell.lo (c : Cell) : ℝ := gridPoint c.l
def Cell.hi (c : Cell) : ℝ := gridPoint c.u
def Cell.cut (c : Cell) : ℝ := (c.a:ℝ)/256
def Cell.U (c : Cell) : ℝ := (c.vu:ℝ)/10000
def Cell.D (c : Cell) : ℝ := (c.dl:ℝ)/10000

/-- Exact cutoffs from the 55 moderate cells of #463/#466. The last
two integers are merely outward witnesses; all comparisons are proved
below and do not assume the external numerical calculation. -/
def cells : List Cell := [
  ⟨0,8,35,8957,2196⟩,
  ⟨8,16,34,9606,2448⟩,
  ⟨16,24,33,10289,2618⟩,
  ⟨24,32,32,11008,2798⟩,
  ⟨32,40,31,11767,2997⟩,
  ⟨40,48,30,12571,3215⟩,
  ⟨48,56,29,13423,3457⟩,
  ⟨56,64,28,14327,3724⟩,
  ⟨64,72,27,15290,4020⟩,
  ⟨72,80,26,16318,4347⟩,
  ⟨80,88,25,17418,4709⟩,
  ⟨88,96,24,18598,5110⟩,
  ⟨96,104,23,19868,5554⟩,
  ⟨104,112,23,21239,6024⟩,
  ⟨112,120,22,22723,6567⟩,
  ⟨120,128,21,24337,7170⟩,
  ⟨128,136,21,26099,7586⟩,
  ⟨136,144,20,28031,8056⟩,
  ⟨144,152,19,30159,8600⟩,
  ⟨152,160,18,32515,9233⟩,
  ⟨160,164,18,33790,9921⟩,
  ⟨164,168,17,35138,10361⟩,
  ⟨168,172,17,36564,10780⟩,
  ⟨172,176,17,38077,11229⟩,
  ⟨176,180,16,39683,11793⟩,
  ⟨180,184,16,41393,12324⟩,
  ⟨184,192,16,45165,12897⟩,
  ⟨192,200,15,49495,14303⟩,
  ⟨200,208,14,54520,15983⟩,
  ⟨208,212,14,57348,17425⟩,
  ⟨212,216,13,60423,18211⟩,
  ⟨216,220,13,63779,18943⟩,
  ⟨220,224,13,67457,19759⟩,
  ⟨224,226,12,69432,20912⟩,
  ⟨226,228,12,71506,21431⟩,
  ⟨228,230,12,73687,21981⟩,
  ⟨230,231,12,74821,22566⟩,
  ⟨231,232,12,75984,22872⟩,
  ⟨232,233,12,77179,23187⟩,
  ⟨233,234,12,78406,23511⟩,
  ⟨234,235,11,79667,24205⟩,
  ⟨235,236,11,80963,24567⟩,
  ⟨236,237,11,82296,24941⟩,
  ⟨237,238,11,83668,25326⟩,
  ⟨238,240,11,86532,25724⟩,
  ⟨240,242,11,89573,26558⟩,
  ⟨242,244,11,92804,27446⟩,
  ⟨244,246,11,96247,28392⟩,
  ⟨246,248,10,99921,30012⟩,
  ⟨248,250,10,103852,31152⟩,
  ⟨250,252,10,108068,32370⟩,
  ⟨252,253,10,110292,33672⟩,
  ⟨253,254,10,112600,34356⟩,
  ⟨254,255,10,114997,35063⟩,
  ⟨255,256,9,117487,36335⟩
]

def lateGuard (lo a : ℝ) (j : ℕ) : Prop :=
  let t := (2:ℝ)^(j+1)*a
  t ≤ 1 → 27 ≤ 2048*reserve lo (min (2*t) 1)*t^2

def cellGood (c : Cell) : Prop :=
  0 ≤ c.lo ∧ c.hi ≤ 8/9 ∧ 1/32 ≤ c.cut ∧ 2*c.cut ≤ 1 ∧
  varUpper c.hi ≤ c.U ∧ 0 ≤ c.U ∧ c.U ≤ 12 ∧
  0 < c.D ∧ c.D ≤ reserve c.lo (2*c.cut) ∧
  8 ≤ 2048*c.D*c.cut^2 ∧ firstCost c.U c.D c.cut ≤ 1/300 ∧
  lateGuard c.lo c.cut 0 ∧ lateGuard c.lo c.cut 1 ∧
  lateGuard c.lo c.cut 2 ∧ lateGuard c.lo c.cut 3

-- Keep each closed computation separate so that one large proof does
-- not need to reduce every cell's rational powers simultaneously.
set_option maxHeartbeats 4000000 in
private theorem cell_0 : cellGood ⟨0,8,35,8957,2196⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_1 : cellGood ⟨8,16,34,9606,2448⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_2 : cellGood ⟨16,24,33,10289,2618⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_3 : cellGood ⟨24,32,32,11008,2798⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_4 : cellGood ⟨32,40,31,11767,2997⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_5 : cellGood ⟨40,48,30,12571,3215⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_6 : cellGood ⟨48,56,29,13423,3457⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_7 : cellGood ⟨56,64,28,14327,3724⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_8 : cellGood ⟨64,72,27,15290,4020⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_9 : cellGood ⟨72,80,26,16318,4347⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_10 : cellGood ⟨80,88,25,17418,4709⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_11 : cellGood ⟨88,96,24,18598,5110⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_12 : cellGood ⟨96,104,23,19868,5554⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_13 : cellGood ⟨104,112,23,21239,6024⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_14 : cellGood ⟨112,120,22,22723,6567⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_15 : cellGood ⟨120,128,21,24337,7170⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_16 : cellGood ⟨128,136,21,26099,7586⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_17 : cellGood ⟨136,144,20,28031,8056⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_18 : cellGood ⟨144,152,19,30159,8600⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_19 : cellGood ⟨152,160,18,32515,9233⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_20 : cellGood ⟨160,164,18,33790,9921⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_21 : cellGood ⟨164,168,17,35138,10361⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_22 : cellGood ⟨168,172,17,36564,10780⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_23 : cellGood ⟨172,176,17,38077,11229⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_24 : cellGood ⟨176,180,16,39683,11793⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_25 : cellGood ⟨180,184,16,41393,12324⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_26 : cellGood ⟨184,192,16,45165,12897⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_27 : cellGood ⟨192,200,15,49495,14303⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_28 : cellGood ⟨200,208,14,54520,15983⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_29 : cellGood ⟨208,212,14,57348,17425⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_30 : cellGood ⟨212,216,13,60423,18211⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_31 : cellGood ⟨216,220,13,63779,18943⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_32 : cellGood ⟨220,224,13,67457,19759⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_33 : cellGood ⟨224,226,12,69432,20912⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_34 : cellGood ⟨226,228,12,71506,21431⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_35 : cellGood ⟨228,230,12,73687,21981⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_36 : cellGood ⟨230,231,12,74821,22566⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_37 : cellGood ⟨231,232,12,75984,22872⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_38 : cellGood ⟨232,233,12,77179,23187⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_39 : cellGood ⟨233,234,12,78406,23511⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_40 : cellGood ⟨234,235,11,79667,24205⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_41 : cellGood ⟨235,236,11,80963,24567⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_42 : cellGood ⟨236,237,11,82296,24941⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_43 : cellGood ⟨237,238,11,83668,25326⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_44 : cellGood ⟨238,240,11,86532,25724⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_45 : cellGood ⟨240,242,11,89573,26558⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_46 : cellGood ⟨242,244,11,92804,27446⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_47 : cellGood ⟨244,246,11,96247,28392⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_48 : cellGood ⟨246,248,10,99921,30012⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_49 : cellGood ⟨248,250,10,103852,31152⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_50 : cellGood ⟨250,252,10,108068,32370⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_51 : cellGood ⟨252,253,10,110292,33672⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_52 : cellGood ⟨253,254,10,112600,34356⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_53 : cellGood ⟨254,255,10,114997,35063⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

set_option maxHeartbeats 4000000 in
private theorem cell_54 : cellGood ⟨255,256,9,117487,36335⟩ := by
  norm_num [cellGood,lateGuard,Cell.lo,Cell.hi,Cell.cut,Cell.U,Cell.D,gridPoint,
    varUpper,reserve,localReserve,strideR,unitV,firstCost,expPolynomial,
    Finset.sum_range_succ,min_def,Nat.factorial]

theorem all_cells_good (c : Cell) (hc : c ∈ cells) : cellGood c := by
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_0
  · exact cell_1
  · exact cell_2
  · exact cell_3
  · exact cell_4
  · exact cell_5
  · exact cell_6
  · exact cell_7
  · exact cell_8
  · exact cell_9
  · exact cell_10
  · exact cell_11
  · exact cell_12
  · exact cell_13
  · exact cell_14
  · exact cell_15
  · exact cell_16
  · exact cell_17
  · exact cell_18
  · exact cell_19
  · exact cell_20
  · exact cell_21
  · exact cell_22
  · exact cell_23
  · exact cell_24
  · exact cell_25
  · exact cell_26
  · exact cell_27
  · exact cell_28
  · exact cell_29
  · exact cell_30
  · exact cell_31
  · exact cell_32
  · exact cell_33
  · exact cell_34
  · exact cell_35
  · exact cell_36
  · exact cell_37
  · exact cell_38
  · exact cell_39
  · exact cell_40
  · exact cell_41
  · exact cell_42
  · exact cell_43
  · exact cell_44
  · exact cell_45
  · exact cell_46
  · exact cell_47
  · exact cell_48
  · exact cell_49
  · exact cell_50
  · exact cell_51
  · exact cell_52
  · exact cell_53
  · exact cell_54

def chain : ℕ → List Cell → Prop
  | l, [] => l = 256
  | l, c::cs => c.l = l ∧ l < c.u ∧ c.u ≤ 256 ∧ chain c.u cs

theorem cells_chain : chain 0 cells := by norm_num [chain,cells]

theorem grid_cover (cs : List Cell) (l : ℕ) (z : ℝ)
    (hc : chain l cs) (hl : l < 256)
    (hzl : gridPoint l ≤ z) (hzu : z ≤ gridPoint 256) :
    ∃ c ∈ cs, c.lo ≤ z ∧ z ≤ c.hi := by
  induction cs generalizing l with
  | nil =>
    change l=256 at hc
    omega
  | cons c cs ih =>
    change c.l=l ∧ l<c.u ∧ c.u≤256 ∧ chain c.u cs at hc
    obtain ⟨hcl,hcu,hcu',hcs⟩ := hc
    by_cases h : z ≤ c.hi
    · refine ⟨c,by simp,?_,h⟩
      simpa [Cell.lo,hcl] using hzl
    · have hlt : c.u < 256 := by
        by_contra! hn
        have he : c.u=256 := by omega
        exact h (by simpa [Cell.hi,he] using hzu)
      have hnext : gridPoint c.u ≤ z := (lt_of_not_ge h).le
      obtain ⟨b,hb,hbl,hbh⟩ := ih c.u hcs hlt hnext
      exact ⟨b,by simp [hb],hbl,hbh⟩

theorem cell_cover (z : ℝ) (hzl : 1/3 ≤ z) (hzu : z ≤ 8/9) :
    ∃ c ∈ cells, c.lo ≤ z ∧ z ≤ c.hi := by
  apply grid_cover cells 0 z cells_chain (by decide)
  · simpa [gridPoint] using hzl
  · have h : gridPoint 256 = 8/9 := by norm_num [gridPoint]
    rwa [h]

lemma late_phase_payment (m k : ℕ) (lo z theta t : ℝ)
    (hm : 2048 ≤ m) (hlo : 0 ≤ lo) (hlz : lo ≤ z) (hz1 : z ≤ 1)
    (ht : 0 ≤ t) (htt : t ≤ theta) (hb : theta ≤ min (2*t) 1)
    (hg : 27 ≤ 2048*reserve lo (min (2*t) 1)*t^2) :
    |ExactFourier.phase (numB (2*m)) z k theta| ≤
      Real.exp (-(27/2048)*(m:ℝ)) := by
  have hR : 0 ≤ reserve lo (min (2*t) 1) := by
    unfold reserve
    exact sum_nonneg (fun i hi => localReserve_nonneg hlo (mem_range.mp hi))
  have hsq : t^2 ≤ theta^2 := (sq_le_sq₀ ht (ht.trans htt)).2 htt
  have hmul := mul_le_mul_of_nonneg_left hsq hR
  have hbound : (27/2048:ℝ) ≤ reserve lo (min (2*t) 1)*theta^2 := by
    nlinarith only [hmul,hg]
  apply (moderate_slab_phase m k lo z theta (min (2*t) 1) hm hlo hlz hz1
    (ht.trans htt) hb).trans
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg m)
  linarith only [h]

theorem late_phase (m k : ℕ) (c : Cell) (z theta : ℝ)
    (hm : 2048 ≤ m) (hc : cellGood c)
    (hlo : c.lo ≤ z) (hhi : z ≤ c.hi)
    (ht : 2*c.cut ≤ theta) (ht1 : theta ≤ 1) :
    |ExactFourier.phase (numB (2*m)) z k theta| ≤
      Real.exp (-(27/2048)*(m:ℝ)) := by
  obtain ⟨hc0,hc1,ha,ha2,hV,hU,hU12,hD,hDR,h8,hcost,h0,h1,h2,h3⟩ := hc
  have hz1 : z ≤ 1 := by linarith
  have ha0 : 0 ≤ c.cut := by linarith
  norm_num [lateGuard] at h0 h1 h2 h3
  by_cases h4 : theta ≤ 4*c.cut
  · exact late_phase_payment m k c.lo z theta (2*c.cut) hm hc0 hlo hz1
      (by positivity) ht (le_min (by linarith) ht1) (h0 (by linarith))
  by_cases h8' : theta ≤ 8*c.cut
  · exact late_phase_payment m k c.lo z theta (4*c.cut) hm hc0 hlo hz1
      (by positivity) (by linarith) (le_min (by linarith) ht1) (h1 (by linarith))
  by_cases h16 : theta ≤ 16*c.cut
  · exact late_phase_payment m k c.lo z theta (8*c.cut) hm hc0 hlo hz1
      (by positivity) (by linarith) (le_min (by linarith) ht1) (h2 (by linarith))
  · exact late_phase_payment m k c.lo z theta (16*c.cut) hm hc0 hlo hz1
      (by positivity) (by linarith) (le_min (by linarith) ht1) (h3 (by linarith))

/-- The complete absolute exterior-arc bound on each original cell.
No moment, low-margin, independent-lag or finite-row assumption occurs. -/
theorem moderate_upper_arc_cell (m k : ℕ) (c : Cell) (z : ℝ)
    (hm : 2048 ≤ m) (hc : c ∈ cells)
    (hzl : 1/3 ≤ z) (hlo : c.lo ≤ z) (hhi : z ≤ c.hi) :
    let V := refVariance (Nat.log 2 m+1) m z
    scale V*(∫ x in c.cut..Real.pi,
      kernel (fun t => ExactFourier.phase (numB (2*m)) z k t) x) ≤ 1/250 := by
  let d := Nat.log 2 m+1
  let V := refVariance d m z
  let f := fun t => ExactFourier.phase (numB (2*m)) z k t
  let a := c.cut
  change scale V*(∫ x in a..Real.pi,kernel f x) ≤ 1/250
  have hgood := all_cells_good c hc
  obtain ⟨hc0,hc1,ha,ha2,hV,hU,hU12,hD,hDR,h8,hcost,h0,h1,h2,h3⟩ := hgood
  have hm' : 2048 ≤ (m:ℝ) := by exact_mod_cast hm
  have hz : 0 ≤ z := by linarith
  have hz89 : z ≤ 8/9 := hhi.trans hc1
  have hd : m < 2^d := Nat.lt_pow_succ_log_self (by norm_num) m
  have hd9 : 9 ≤ d := by
    by_contra! hn
    interval_cases d <;> norm_num at hd <;> omega
  have hV0 : 0 ≤ V := ref_var_nonneg d m z hz
  have hVU : V ≤ (m:ℝ)*c.U :=
    (reference_variance_upper d m z c.hi hd9 hz hhi hc1).trans
      (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg m))
  have hV12 : V ≤ 12*(m:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hU12 (Nat.cast_nonneg m)
    linarith only [h,hVU]
  have hf : Continuous f := by
    dsimp [f]
    exact ExactFourier.phase_continuous _ _ _
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha2' : 2*a ≤ 1 := ha2
  have hp : (1:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hfirst : scale V*(∫ x in a..2*a,kernel f x) ≤ 1/300 := by
    apply (normalized_first_slab f hf (m:ℝ) c.U V c.D a hm' hU hV0 hVU hD ha0 h8 ?_).trans hcost
    intro x hx
    apply (moderate_slab_phase m k c.lo z x (2*a) hm hc0 hlo (by linarith) (by linarith [hx.1]) hx.2).trans
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDR (Nat.cast_nonneg m)) (sq_nonneg x)
    linarith only [h]
  have hlate0 := normalized_volume f hf (m:ℝ) V (2*a) 1 (27/2048) 1
    hm' hV0 hV12 ha2' (by norm_num) (by norm_num)
    (by
      intro x hx
      have he := late_phase m k c z x hm (all_cells_good c hc) hlo hhi hx.1 hx.2
      have hx0 : 0 ≤ x := by linarith [hx.1]
      have hx2 : x^2 ≤ 1 := by
        have h := (sq_le_sq₀ hx0 (by norm_num : (0:ℝ)≤1)).2 hx.2
        simpa using h
      calc
        _ ≤ x^2*|f x| := kernel_le_sq f x
        _ ≤ 1*Real.exp (-(27/2048)*(m:ℝ)) :=
          mul_le_mul hx2 he (abs_nonneg _) (by norm_num))
  have hlate : scale V*(∫ x in 2*a..1,kernel f x) ≤
      (78*2048*46:ℝ)*(3/8)^27 := by
    have he : Real.exp (-(27/2048:ℝ)*2048) ≤ (3/8:ℝ)^27 := by
      simpa using exp_neg_nat_upper 27
    calc
      _ ≤ (1-2*a)*1*(78*2048*46)*Real.exp (-(27/2048)*2048) := hlate0
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right
          (show (1-2*a)*1*(78*2048*46) ≤ (78*2048*46:ℝ) by linarith)
          (Real.exp_pos (-(27/2048:ℝ)*2048)).le
        exact h.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  have hhigh0 := normalized_volume f hf (m:ℝ) V 1 Real.pi (1/6) 12
    hm' hV0 hV12 hp (by norm_num) (by norm_num)
    (by
      intro x hx
      have he := moderate_high_phase m k z x hzl hz89 hx.1 hx.2
      unfold kernel
      calc
        _ ≤ 4*(3*Real.exp (-(m:ℝ)/6)) :=
          mul_le_mul (by linarith [Real.neg_one_le_cos x]) he (abs_nonneg _) (by norm_num)
        _ = 12*Real.exp (-(1/6)*(m:ℝ)) := by
          rw [show -(m:ℝ)/6 = -(1/6)*(m:ℝ) by ring]
          ring)
  have hhigh : scale V*(∫ x in 1..Real.pi,kernel f x) ≤
      (48*78*2048*46:ℝ)*(3/8)^64 := by
    have he := (Real.exp_le_exp.mpr (show -(1/6:ℝ)*2048 ≤ -(64:ℝ) by norm_num)).trans
      (exp_neg_nat_upper 64)
    calc
      _ ≤ (Real.pi-1)*12*(78*2048*46)*Real.exp (-(1/6)*2048) := hhigh0
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right
          (show (Real.pi-1)*12*(78*2048*46) ≤ (48*78*2048*46:ℝ) by
            linarith [Real.pi_lt_four]) (Real.exp_pos (-(1/6:ℝ)*2048)).le
        exact h.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  have hcont := kernel_continuous f hf
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ:=volume) a (2*a)) (hcont.intervalIntegrable (μ:=volume) (2*a) 1)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ:=volume) a 1) (hcont.intervalIntegrable (μ:=volume) 1 Real.pi)
  have heq : (∫ x in a..Real.pi,kernel f x) =
      (∫ x in a..2*a,kernel f x)+(∫ x in 2*a..1,kernel f x)+
      (∫ x in 1..Real.pi,kernel f x) := by rw [hs1,hs2]
  rw [heq,mul_add,mul_add]
  have hn : (1/300:ℝ)+(78*2048*46)*(3/8)^27+
      (48*78*2048*46)*(3/8)^64 < 1/250 := by norm_num
  linarith only [hfirst,hlate,hhigh,hn]

/-- All continuous moderate tilts have a certified exterior cutoff among
the original 55 cells. The row quantifier is genuinely unbounded. -/
theorem moderate_upper_arc (m k : ℕ) (z : ℝ)
    (hm : 2048 ≤ m) (hzl : 1/3 ≤ z) (hzu : z ≤ 8/9) :
    ∃ c ∈ cells, c.lo ≤ z ∧ z ≤ c.hi ∧
      scale (refVariance (Nat.log 2 m+1) m z)*
        (∫ x in c.cut..Real.pi,
          kernel (fun t => ExactFourier.phase (numB (2*m)) z k t) x) ≤ 1/250 := by
  obtain ⟨c,hc,hl,hh⟩ := cell_cover z hzl hzu
  exact ⟨c,hc,hl,hh,moderate_upper_arc_cell m k c z hm hc hzl hl hh⟩

end
end Swarm.BBFM7.TangentOuterArc
