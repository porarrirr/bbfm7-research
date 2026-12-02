import BBFM.Binary.Results
import BBFM.Binary.Unimodality.PackedBinary
import BBFM.Binary.BlockMonotonicity

open Polynomial Finset BinaryResearch BinaryCertificate

namespace Swarm.BBFM7BulkSlope
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Base used to pack the natural-number coefficients of the even numerator.
It is larger than every coefficient needed here. -/
def packBase : ℕ := 2 ^ 320
@[irreducible] def pb0 : ℕ := packBase
@[irreducible] def pb1 : ℕ := pb0 ^ 2
@[irreducible] def pb2 : ℕ := pb1 ^ 2
@[irreducible] def pb3 : ℕ := pb2 ^ 2
@[irreducible] def pb4 : ℕ := pb3 ^ 2
@[irreducible] def pb5 : ℕ := pb4 ^ 2
@[irreducible] def pb6 : ℕ := pb5 ^ 2
@[irreducible] def pb7 : ℕ := pb6 ^ 2

/-- A recursion certificate for exact packed evaluations.  Carrying the
base explicitly avoids unfolding the large iterated-square constants during
proof typechecking. -/
inductive PEW : ℕ → ℕ → ℕ → Prop
  | zero (b : ℕ) : PEW 0 b 1
  | step (n b x y : ℕ) (hn : 0 < n) :
      PEW (n - 1) b x →
      PEW (n / 2) (b ^ 2) y →
      PEW n b (packedJump (n - 1) b * x + (1 + b) ^ (2 * (n - 1) + 2) * y)

lemma PEW.sound {m b v : ℕ} (h : PEW m b v) : v = packedEven m b := by
  induction h with
  | zero b =>
    rw [packedEven.eq_1]
  | step n b x y hn hp hq ihp ihq =>
    cases n with
    | zero => omega
    | succ m =>
      rw [packedEven.eq_2]
      rw [ihp, ihq]
      simp

/-- Memoized evaluations of the even-numerator packed recurrence.
The dependency graph needed for rows 78 and 79 is small once equal subproblems
are shared explicitly. -/
def pe_0_0 : ℕ := 1
def pe_0_1 : ℕ := 1
def pe_0_2 : ℕ := 1
def pe_0_3 : ℕ := 1
def pe_0_4 : ℕ := 1
def pe_0_5 : ℕ := 1
def pe_0_6 : ℕ := 1
def pe_0_7 : ℕ := 1
def pe_1_0 : ℕ := packedJump 0 pb0 * pe_0_0 + (1 + pb0) ^ (2 * 0 + 2) * pe_0_1
def pe_1_1 : ℕ := packedJump 0 pb1 * pe_0_1 + (1 + pb1) ^ (2 * 0 + 2) * pe_0_2
def pe_1_2 : ℕ := packedJump 0 pb2 * pe_0_2 + (1 + pb2) ^ (2 * 0 + 2) * pe_0_3
def pe_1_3 : ℕ := packedJump 0 pb3 * pe_0_3 + (1 + pb3) ^ (2 * 0 + 2) * pe_0_4
def pe_1_4 : ℕ := packedJump 0 pb4 * pe_0_4 + (1 + pb4) ^ (2 * 0 + 2) * pe_0_5
def pe_1_5 : ℕ := packedJump 0 pb5 * pe_0_5 + (1 + pb5) ^ (2 * 0 + 2) * pe_0_6
def pe_1_6 : ℕ := packedJump 0 pb6 * pe_0_6 + (1 + pb6) ^ (2 * 0 + 2) * pe_0_7
def pe_2_0 : ℕ := packedJump 1 pb0 * pe_1_0 + (1 + pb0) ^ (2 * 1 + 2) * pe_1_1
def pe_2_1 : ℕ := packedJump 1 pb1 * pe_1_1 + (1 + pb1) ^ (2 * 1 + 2) * pe_1_2
def pe_2_2 : ℕ := packedJump 1 pb2 * pe_1_2 + (1 + pb2) ^ (2 * 1 + 2) * pe_1_3
def pe_2_3 : ℕ := packedJump 1 pb3 * pe_1_3 + (1 + pb3) ^ (2 * 1 + 2) * pe_1_4
def pe_2_4 : ℕ := packedJump 1 pb4 * pe_1_4 + (1 + pb4) ^ (2 * 1 + 2) * pe_1_5
def pe_2_5 : ℕ := packedJump 1 pb5 * pe_1_5 + (1 + pb5) ^ (2 * 1 + 2) * pe_1_6
def pe_3_0 : ℕ := packedJump 2 pb0 * pe_2_0 + (1 + pb0) ^ (2 * 2 + 2) * pe_1_1
def pe_3_1 : ℕ := packedJump 2 pb1 * pe_2_1 + (1 + pb1) ^ (2 * 2 + 2) * pe_1_2
def pe_3_2 : ℕ := packedJump 2 pb2 * pe_2_2 + (1 + pb2) ^ (2 * 2 + 2) * pe_1_3
def pe_3_3 : ℕ := packedJump 2 pb3 * pe_2_3 + (1 + pb3) ^ (2 * 2 + 2) * pe_1_4
def pe_3_4 : ℕ := packedJump 2 pb4 * pe_2_4 + (1 + pb4) ^ (2 * 2 + 2) * pe_1_5
def pe_4_0 : ℕ := packedJump 3 pb0 * pe_3_0 + (1 + pb0) ^ (2 * 3 + 2) * pe_2_1
def pe_4_1 : ℕ := packedJump 3 pb1 * pe_3_1 + (1 + pb1) ^ (2 * 3 + 2) * pe_2_2
def pe_4_2 : ℕ := packedJump 3 pb2 * pe_3_2 + (1 + pb2) ^ (2 * 3 + 2) * pe_2_3
def pe_4_3 : ℕ := packedJump 3 pb3 * pe_3_3 + (1 + pb3) ^ (2 * 3 + 2) * pe_2_4
def pe_4_4 : ℕ := packedJump 3 pb4 * pe_3_4 + (1 + pb4) ^ (2 * 3 + 2) * pe_2_5
def pe_5_0 : ℕ := packedJump 4 pb0 * pe_4_0 + (1 + pb0) ^ (2 * 4 + 2) * pe_2_1
def pe_5_1 : ℕ := packedJump 4 pb1 * pe_4_1 + (1 + pb1) ^ (2 * 4 + 2) * pe_2_2
def pe_5_2 : ℕ := packedJump 4 pb2 * pe_4_2 + (1 + pb2) ^ (2 * 4 + 2) * pe_2_3
def pe_5_3 : ℕ := packedJump 4 pb3 * pe_4_3 + (1 + pb3) ^ (2 * 4 + 2) * pe_2_4
def pe_6_0 : ℕ := packedJump 5 pb0 * pe_5_0 + (1 + pb0) ^ (2 * 5 + 2) * pe_3_1
def pe_6_1 : ℕ := packedJump 5 pb1 * pe_5_1 + (1 + pb1) ^ (2 * 5 + 2) * pe_3_2
def pe_6_2 : ℕ := packedJump 5 pb2 * pe_5_2 + (1 + pb2) ^ (2 * 5 + 2) * pe_3_3
def pe_6_3 : ℕ := packedJump 5 pb3 * pe_5_3 + (1 + pb3) ^ (2 * 5 + 2) * pe_3_4
def pe_7_0 : ℕ := packedJump 6 pb0 * pe_6_0 + (1 + pb0) ^ (2 * 6 + 2) * pe_3_1
def pe_7_1 : ℕ := packedJump 6 pb1 * pe_6_1 + (1 + pb1) ^ (2 * 6 + 2) * pe_3_2
def pe_7_2 : ℕ := packedJump 6 pb2 * pe_6_2 + (1 + pb2) ^ (2 * 6 + 2) * pe_3_3
def pe_7_3 : ℕ := packedJump 6 pb3 * pe_6_3 + (1 + pb3) ^ (2 * 6 + 2) * pe_3_4
def pe_8_0 : ℕ := packedJump 7 pb0 * pe_7_0 + (1 + pb0) ^ (2 * 7 + 2) * pe_4_1
def pe_8_1 : ℕ := packedJump 7 pb1 * pe_7_1 + (1 + pb1) ^ (2 * 7 + 2) * pe_4_2
def pe_8_2 : ℕ := packedJump 7 pb2 * pe_7_2 + (1 + pb2) ^ (2 * 7 + 2) * pe_4_3
def pe_8_3 : ℕ := packedJump 7 pb3 * pe_7_3 + (1 + pb3) ^ (2 * 7 + 2) * pe_4_4
def pe_9_0 : ℕ := packedJump 8 pb0 * pe_8_0 + (1 + pb0) ^ (2 * 8 + 2) * pe_4_1
def pe_9_1 : ℕ := packedJump 8 pb1 * pe_8_1 + (1 + pb1) ^ (2 * 8 + 2) * pe_4_2
def pe_9_2 : ℕ := packedJump 8 pb2 * pe_8_2 + (1 + pb2) ^ (2 * 8 + 2) * pe_4_3
def pe_9_3 : ℕ := packedJump 8 pb3 * pe_8_3 + (1 + pb3) ^ (2 * 8 + 2) * pe_4_4
def pe_10_0 : ℕ := packedJump 9 pb0 * pe_9_0 + (1 + pb0) ^ (2 * 9 + 2) * pe_5_1
def pe_10_1 : ℕ := packedJump 9 pb1 * pe_9_1 + (1 + pb1) ^ (2 * 9 + 2) * pe_5_2
def pe_10_2 : ℕ := packedJump 9 pb2 * pe_9_2 + (1 + pb2) ^ (2 * 9 + 2) * pe_5_3
def pe_11_0 : ℕ := packedJump 10 pb0 * pe_10_0 + (1 + pb0) ^ (2 * 10 + 2) * pe_5_1
def pe_11_1 : ℕ := packedJump 10 pb1 * pe_10_1 + (1 + pb1) ^ (2 * 10 + 2) * pe_5_2
def pe_11_2 : ℕ := packedJump 10 pb2 * pe_10_2 + (1 + pb2) ^ (2 * 10 + 2) * pe_5_3
def pe_12_0 : ℕ := packedJump 11 pb0 * pe_11_0 + (1 + pb0) ^ (2 * 11 + 2) * pe_6_1
def pe_12_1 : ℕ := packedJump 11 pb1 * pe_11_1 + (1 + pb1) ^ (2 * 11 + 2) * pe_6_2
def pe_12_2 : ℕ := packedJump 11 pb2 * pe_11_2 + (1 + pb2) ^ (2 * 11 + 2) * pe_6_3
def pe_13_0 : ℕ := packedJump 12 pb0 * pe_12_0 + (1 + pb0) ^ (2 * 12 + 2) * pe_6_1
def pe_13_1 : ℕ := packedJump 12 pb1 * pe_12_1 + (1 + pb1) ^ (2 * 12 + 2) * pe_6_2
def pe_13_2 : ℕ := packedJump 12 pb2 * pe_12_2 + (1 + pb2) ^ (2 * 12 + 2) * pe_6_3
def pe_14_0 : ℕ := packedJump 13 pb0 * pe_13_0 + (1 + pb0) ^ (2 * 13 + 2) * pe_7_1
def pe_14_1 : ℕ := packedJump 13 pb1 * pe_13_1 + (1 + pb1) ^ (2 * 13 + 2) * pe_7_2
def pe_14_2 : ℕ := packedJump 13 pb2 * pe_13_2 + (1 + pb2) ^ (2 * 13 + 2) * pe_7_3
def pe_15_0 : ℕ := packedJump 14 pb0 * pe_14_0 + (1 + pb0) ^ (2 * 14 + 2) * pe_7_1
def pe_15_1 : ℕ := packedJump 14 pb1 * pe_14_1 + (1 + pb1) ^ (2 * 14 + 2) * pe_7_2
def pe_15_2 : ℕ := packedJump 14 pb2 * pe_14_2 + (1 + pb2) ^ (2 * 14 + 2) * pe_7_3
def pe_16_0 : ℕ := packedJump 15 pb0 * pe_15_0 + (1 + pb0) ^ (2 * 15 + 2) * pe_8_1
def pe_16_1 : ℕ := packedJump 15 pb1 * pe_15_1 + (1 + pb1) ^ (2 * 15 + 2) * pe_8_2
def pe_16_2 : ℕ := packedJump 15 pb2 * pe_15_2 + (1 + pb2) ^ (2 * 15 + 2) * pe_8_3
def pe_17_0 : ℕ := packedJump 16 pb0 * pe_16_0 + (1 + pb0) ^ (2 * 16 + 2) * pe_8_1
def pe_17_1 : ℕ := packedJump 16 pb1 * pe_16_1 + (1 + pb1) ^ (2 * 16 + 2) * pe_8_2
def pe_17_2 : ℕ := packedJump 16 pb2 * pe_16_2 + (1 + pb2) ^ (2 * 16 + 2) * pe_8_3
def pe_18_0 : ℕ := packedJump 17 pb0 * pe_17_0 + (1 + pb0) ^ (2 * 17 + 2) * pe_9_1
def pe_18_1 : ℕ := packedJump 17 pb1 * pe_17_1 + (1 + pb1) ^ (2 * 17 + 2) * pe_9_2
def pe_18_2 : ℕ := packedJump 17 pb2 * pe_17_2 + (1 + pb2) ^ (2 * 17 + 2) * pe_9_3
def pe_19_0 : ℕ := packedJump 18 pb0 * pe_18_0 + (1 + pb0) ^ (2 * 18 + 2) * pe_9_1
def pe_19_1 : ℕ := packedJump 18 pb1 * pe_18_1 + (1 + pb1) ^ (2 * 18 + 2) * pe_9_2
def pe_19_2 : ℕ := packedJump 18 pb2 * pe_18_2 + (1 + pb2) ^ (2 * 18 + 2) * pe_9_3
def pe_20_0 : ℕ := packedJump 19 pb0 * pe_19_0 + (1 + pb0) ^ (2 * 19 + 2) * pe_10_1
def pe_20_1 : ℕ := packedJump 19 pb1 * pe_19_1 + (1 + pb1) ^ (2 * 19 + 2) * pe_10_2
def pe_21_0 : ℕ := packedJump 20 pb0 * pe_20_0 + (1 + pb0) ^ (2 * 20 + 2) * pe_10_1
def pe_21_1 : ℕ := packedJump 20 pb1 * pe_20_1 + (1 + pb1) ^ (2 * 20 + 2) * pe_10_2
def pe_22_0 : ℕ := packedJump 21 pb0 * pe_21_0 + (1 + pb0) ^ (2 * 21 + 2) * pe_11_1
def pe_22_1 : ℕ := packedJump 21 pb1 * pe_21_1 + (1 + pb1) ^ (2 * 21 + 2) * pe_11_2
def pe_23_0 : ℕ := packedJump 22 pb0 * pe_22_0 + (1 + pb0) ^ (2 * 22 + 2) * pe_11_1
def pe_23_1 : ℕ := packedJump 22 pb1 * pe_22_1 + (1 + pb1) ^ (2 * 22 + 2) * pe_11_2
def pe_24_0 : ℕ := packedJump 23 pb0 * pe_23_0 + (1 + pb0) ^ (2 * 23 + 2) * pe_12_1
def pe_24_1 : ℕ := packedJump 23 pb1 * pe_23_1 + (1 + pb1) ^ (2 * 23 + 2) * pe_12_2
def pe_25_0 : ℕ := packedJump 24 pb0 * pe_24_0 + (1 + pb0) ^ (2 * 24 + 2) * pe_12_1
def pe_25_1 : ℕ := packedJump 24 pb1 * pe_24_1 + (1 + pb1) ^ (2 * 24 + 2) * pe_12_2
def pe_26_0 : ℕ := packedJump 25 pb0 * pe_25_0 + (1 + pb0) ^ (2 * 25 + 2) * pe_13_1
def pe_26_1 : ℕ := packedJump 25 pb1 * pe_25_1 + (1 + pb1) ^ (2 * 25 + 2) * pe_13_2
def pe_27_0 : ℕ := packedJump 26 pb0 * pe_26_0 + (1 + pb0) ^ (2 * 26 + 2) * pe_13_1
def pe_27_1 : ℕ := packedJump 26 pb1 * pe_26_1 + (1 + pb1) ^ (2 * 26 + 2) * pe_13_2
def pe_28_0 : ℕ := packedJump 27 pb0 * pe_27_0 + (1 + pb0) ^ (2 * 27 + 2) * pe_14_1
def pe_28_1 : ℕ := packedJump 27 pb1 * pe_27_1 + (1 + pb1) ^ (2 * 27 + 2) * pe_14_2
def pe_29_0 : ℕ := packedJump 28 pb0 * pe_28_0 + (1 + pb0) ^ (2 * 28 + 2) * pe_14_1
def pe_29_1 : ℕ := packedJump 28 pb1 * pe_28_1 + (1 + pb1) ^ (2 * 28 + 2) * pe_14_2
def pe_30_0 : ℕ := packedJump 29 pb0 * pe_29_0 + (1 + pb0) ^ (2 * 29 + 2) * pe_15_1
def pe_30_1 : ℕ := packedJump 29 pb1 * pe_29_1 + (1 + pb1) ^ (2 * 29 + 2) * pe_15_2
def pe_31_0 : ℕ := packedJump 30 pb0 * pe_30_0 + (1 + pb0) ^ (2 * 30 + 2) * pe_15_1
def pe_31_1 : ℕ := packedJump 30 pb1 * pe_30_1 + (1 + pb1) ^ (2 * 30 + 2) * pe_15_2
def pe_32_0 : ℕ := packedJump 31 pb0 * pe_31_0 + (1 + pb0) ^ (2 * 31 + 2) * pe_16_1
def pe_32_1 : ℕ := packedJump 31 pb1 * pe_31_1 + (1 + pb1) ^ (2 * 31 + 2) * pe_16_2
def pe_33_0 : ℕ := packedJump 32 pb0 * pe_32_0 + (1 + pb0) ^ (2 * 32 + 2) * pe_16_1
def pe_33_1 : ℕ := packedJump 32 pb1 * pe_32_1 + (1 + pb1) ^ (2 * 32 + 2) * pe_16_2
def pe_34_0 : ℕ := packedJump 33 pb0 * pe_33_0 + (1 + pb0) ^ (2 * 33 + 2) * pe_17_1
def pe_34_1 : ℕ := packedJump 33 pb1 * pe_33_1 + (1 + pb1) ^ (2 * 33 + 2) * pe_17_2
def pe_35_0 : ℕ := packedJump 34 pb0 * pe_34_0 + (1 + pb0) ^ (2 * 34 + 2) * pe_17_1
def pe_35_1 : ℕ := packedJump 34 pb1 * pe_34_1 + (1 + pb1) ^ (2 * 34 + 2) * pe_17_2
def pe_36_0 : ℕ := packedJump 35 pb0 * pe_35_0 + (1 + pb0) ^ (2 * 35 + 2) * pe_18_1
def pe_36_1 : ℕ := packedJump 35 pb1 * pe_35_1 + (1 + pb1) ^ (2 * 35 + 2) * pe_18_2
def pe_37_0 : ℕ := packedJump 36 pb0 * pe_36_0 + (1 + pb0) ^ (2 * 36 + 2) * pe_18_1
def pe_37_1 : ℕ := packedJump 36 pb1 * pe_36_1 + (1 + pb1) ^ (2 * 36 + 2) * pe_18_2
def pe_38_0 : ℕ := packedJump 37 pb0 * pe_37_0 + (1 + pb0) ^ (2 * 37 + 2) * pe_19_1
def pe_38_1 : ℕ := packedJump 37 pb1 * pe_37_1 + (1 + pb1) ^ (2 * 37 + 2) * pe_19_2
def pe_39_0 : ℕ := packedJump 38 pb0 * pe_38_0 + (1 + pb0) ^ (2 * 38 + 2) * pe_19_1
def pe_39_1 : ℕ := packedJump 38 pb1 * pe_38_1 + (1 + pb1) ^ (2 * 38 + 2) * pe_19_2
def pe_40_0 : ℕ := packedJump 39 pb0 * pe_39_0 + (1 + pb0) ^ (2 * 39 + 2) * pe_20_1
def pe_41_0 : ℕ := packedJump 40 pb0 * pe_40_0 + (1 + pb0) ^ (2 * 40 + 2) * pe_20_1
def pe_42_0 : ℕ := packedJump 41 pb0 * pe_41_0 + (1 + pb0) ^ (2 * 41 + 2) * pe_21_1
def pe_43_0 : ℕ := packedJump 42 pb0 * pe_42_0 + (1 + pb0) ^ (2 * 42 + 2) * pe_21_1
def pe_44_0 : ℕ := packedJump 43 pb0 * pe_43_0 + (1 + pb0) ^ (2 * 43 + 2) * pe_22_1
def pe_45_0 : ℕ := packedJump 44 pb0 * pe_44_0 + (1 + pb0) ^ (2 * 44 + 2) * pe_22_1
def pe_46_0 : ℕ := packedJump 45 pb0 * pe_45_0 + (1 + pb0) ^ (2 * 45 + 2) * pe_23_1
def pe_47_0 : ℕ := packedJump 46 pb0 * pe_46_0 + (1 + pb0) ^ (2 * 46 + 2) * pe_23_1
def pe_48_0 : ℕ := packedJump 47 pb0 * pe_47_0 + (1 + pb0) ^ (2 * 47 + 2) * pe_24_1
def pe_49_0 : ℕ := packedJump 48 pb0 * pe_48_0 + (1 + pb0) ^ (2 * 48 + 2) * pe_24_1
def pe_50_0 : ℕ := packedJump 49 pb0 * pe_49_0 + (1 + pb0) ^ (2 * 49 + 2) * pe_25_1
def pe_51_0 : ℕ := packedJump 50 pb0 * pe_50_0 + (1 + pb0) ^ (2 * 50 + 2) * pe_25_1
def pe_52_0 : ℕ := packedJump 51 pb0 * pe_51_0 + (1 + pb0) ^ (2 * 51 + 2) * pe_26_1
def pe_53_0 : ℕ := packedJump 52 pb0 * pe_52_0 + (1 + pb0) ^ (2 * 52 + 2) * pe_26_1
def pe_54_0 : ℕ := packedJump 53 pb0 * pe_53_0 + (1 + pb0) ^ (2 * 53 + 2) * pe_27_1
def pe_55_0 : ℕ := packedJump 54 pb0 * pe_54_0 + (1 + pb0) ^ (2 * 54 + 2) * pe_27_1
def pe_56_0 : ℕ := packedJump 55 pb0 * pe_55_0 + (1 + pb0) ^ (2 * 55 + 2) * pe_28_1
def pe_57_0 : ℕ := packedJump 56 pb0 * pe_56_0 + (1 + pb0) ^ (2 * 56 + 2) * pe_28_1
def pe_58_0 : ℕ := packedJump 57 pb0 * pe_57_0 + (1 + pb0) ^ (2 * 57 + 2) * pe_29_1
def pe_59_0 : ℕ := packedJump 58 pb0 * pe_58_0 + (1 + pb0) ^ (2 * 58 + 2) * pe_29_1
def pe_60_0 : ℕ := packedJump 59 pb0 * pe_59_0 + (1 + pb0) ^ (2 * 59 + 2) * pe_30_1
def pe_61_0 : ℕ := packedJump 60 pb0 * pe_60_0 + (1 + pb0) ^ (2 * 60 + 2) * pe_30_1
def pe_62_0 : ℕ := packedJump 61 pb0 * pe_61_0 + (1 + pb0) ^ (2 * 61 + 2) * pe_31_1
def pe_63_0 : ℕ := packedJump 62 pb0 * pe_62_0 + (1 + pb0) ^ (2 * 62 + 2) * pe_31_1
def pe_64_0 : ℕ := packedJump 63 pb0 * pe_63_0 + (1 + pb0) ^ (2 * 63 + 2) * pe_32_1
def pe_65_0 : ℕ := packedJump 64 pb0 * pe_64_0 + (1 + pb0) ^ (2 * 64 + 2) * pe_32_1
def pe_66_0 : ℕ := packedJump 65 pb0 * pe_65_0 + (1 + pb0) ^ (2 * 65 + 2) * pe_33_1
def pe_67_0 : ℕ := packedJump 66 pb0 * pe_66_0 + (1 + pb0) ^ (2 * 66 + 2) * pe_33_1
def pe_68_0 : ℕ := packedJump 67 pb0 * pe_67_0 + (1 + pb0) ^ (2 * 67 + 2) * pe_34_1
def pe_69_0 : ℕ := packedJump 68 pb0 * pe_68_0 + (1 + pb0) ^ (2 * 68 + 2) * pe_34_1
def pe_70_0 : ℕ := packedJump 69 pb0 * pe_69_0 + (1 + pb0) ^ (2 * 69 + 2) * pe_35_1
def pe_71_0 : ℕ := packedJump 70 pb0 * pe_70_0 + (1 + pb0) ^ (2 * 70 + 2) * pe_35_1
def pe_72_0 : ℕ := packedJump 71 pb0 * pe_71_0 + (1 + pb0) ^ (2 * 71 + 2) * pe_36_1
def pe_73_0 : ℕ := packedJump 72 pb0 * pe_72_0 + (1 + pb0) ^ (2 * 72 + 2) * pe_36_1
def pe_74_0 : ℕ := packedJump 73 pb0 * pe_73_0 + (1 + pb0) ^ (2 * 73 + 2) * pe_37_1
def pe_75_0 : ℕ := packedJump 74 pb0 * pe_74_0 + (1 + pb0) ^ (2 * 74 + 2) * pe_37_1
def pe_76_0 : ℕ := packedJump 75 pb0 * pe_75_0 + (1 + pb0) ^ (2 * 75 + 2) * pe_38_1
def pe_77_0 : ℕ := packedJump 76 pb0 * pe_76_0 + (1 + pb0) ^ (2 * 76 + 2) * pe_38_1
def pe_78_0 : ℕ := packedJump 77 pb0 * pe_77_0 + (1 + pb0) ^ (2 * 77 + 2) * pe_39_1
def pe_79_0 : ℕ := packedJump 78 pb0 * pe_78_0 + (1 + pb0) ^ (2 * 78 + 2) * pe_39_1

lemma pe_0_0_wit : PEW 0 pb0 pe_0_0 := by
  rw [pe_0_0]
  exact PEW.zero pb0
lemma pe_0_1_wit : PEW 0 pb1 pe_0_1 := by
  rw [pe_0_1]
  exact PEW.zero pb1
lemma pe_0_2_wit : PEW 0 pb2 pe_0_2 := by
  rw [pe_0_2]
  exact PEW.zero pb2
lemma pe_0_3_wit : PEW 0 pb3 pe_0_3 := by
  rw [pe_0_3]
  exact PEW.zero pb3
lemma pe_0_4_wit : PEW 0 pb4 pe_0_4 := by
  rw [pe_0_4]
  exact PEW.zero pb4
lemma pe_0_5_wit : PEW 0 pb5 pe_0_5 := by
  rw [pe_0_5]
  exact PEW.zero pb5
lemma pe_0_6_wit : PEW 0 pb6 pe_0_6 := by
  rw [pe_0_6]
  exact PEW.zero pb6
lemma pe_0_7_wit : PEW 0 pb7 pe_0_7 := by
  rw [pe_0_7]
  exact PEW.zero pb7
lemma pe_1_0_wit : PEW 1 pb0 pe_1_0 := by
  rw [pe_1_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (1 / 2) (pb0 ^ 2) pe_0_1 := hpb ▸ pe_0_1_wit
  exact PEW.step 1 pb0 pe_0_0 pe_0_1 (by decide) pe_0_0_wit hh
lemma pe_1_1_wit : PEW 1 pb1 pe_1_1 := by
  rw [pe_1_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (1 / 2) (pb1 ^ 2) pe_0_2 := hpb ▸ pe_0_2_wit
  exact PEW.step 1 pb1 pe_0_1 pe_0_2 (by decide) pe_0_1_wit hh
lemma pe_1_2_wit : PEW 1 pb2 pe_1_2 := by
  rw [pe_1_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (1 / 2) (pb2 ^ 2) pe_0_3 := hpb ▸ pe_0_3_wit
  exact PEW.step 1 pb2 pe_0_2 pe_0_3 (by decide) pe_0_2_wit hh
lemma pe_1_3_wit : PEW 1 pb3 pe_1_3 := by
  rw [pe_1_3]
  have hpb : pb4 = pb3 ^ 2 := by rw [pb4]
  have hh : PEW (1 / 2) (pb3 ^ 2) pe_0_4 := hpb ▸ pe_0_4_wit
  exact PEW.step 1 pb3 pe_0_3 pe_0_4 (by decide) pe_0_3_wit hh
lemma pe_1_4_wit : PEW 1 pb4 pe_1_4 := by
  rw [pe_1_4]
  have hpb : pb5 = pb4 ^ 2 := by rw [pb5]
  have hh : PEW (1 / 2) (pb4 ^ 2) pe_0_5 := hpb ▸ pe_0_5_wit
  exact PEW.step 1 pb4 pe_0_4 pe_0_5 (by decide) pe_0_4_wit hh
lemma pe_1_5_wit : PEW 1 pb5 pe_1_5 := by
  rw [pe_1_5]
  have hpb : pb6 = pb5 ^ 2 := by rw [pb6]
  have hh : PEW (1 / 2) (pb5 ^ 2) pe_0_6 := hpb ▸ pe_0_6_wit
  exact PEW.step 1 pb5 pe_0_5 pe_0_6 (by decide) pe_0_5_wit hh
lemma pe_1_6_wit : PEW 1 pb6 pe_1_6 := by
  rw [pe_1_6]
  have hpb : pb7 = pb6 ^ 2 := by rw [pb7]
  have hh : PEW (1 / 2) (pb6 ^ 2) pe_0_7 := hpb ▸ pe_0_7_wit
  exact PEW.step 1 pb6 pe_0_6 pe_0_7 (by decide) pe_0_6_wit hh
lemma pe_2_0_wit : PEW 2 pb0 pe_2_0 := by
  rw [pe_2_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (2 / 2) (pb0 ^ 2) pe_1_1 := hpb ▸ pe_1_1_wit
  exact PEW.step 2 pb0 pe_1_0 pe_1_1 (by decide) pe_1_0_wit hh
lemma pe_2_1_wit : PEW 2 pb1 pe_2_1 := by
  rw [pe_2_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (2 / 2) (pb1 ^ 2) pe_1_2 := hpb ▸ pe_1_2_wit
  exact PEW.step 2 pb1 pe_1_1 pe_1_2 (by decide) pe_1_1_wit hh
lemma pe_2_2_wit : PEW 2 pb2 pe_2_2 := by
  rw [pe_2_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (2 / 2) (pb2 ^ 2) pe_1_3 := hpb ▸ pe_1_3_wit
  exact PEW.step 2 pb2 pe_1_2 pe_1_3 (by decide) pe_1_2_wit hh
lemma pe_2_3_wit : PEW 2 pb3 pe_2_3 := by
  rw [pe_2_3]
  have hpb : pb4 = pb3 ^ 2 := by rw [pb4]
  have hh : PEW (2 / 2) (pb3 ^ 2) pe_1_4 := hpb ▸ pe_1_4_wit
  exact PEW.step 2 pb3 pe_1_3 pe_1_4 (by decide) pe_1_3_wit hh
lemma pe_2_4_wit : PEW 2 pb4 pe_2_4 := by
  rw [pe_2_4]
  have hpb : pb5 = pb4 ^ 2 := by rw [pb5]
  have hh : PEW (2 / 2) (pb4 ^ 2) pe_1_5 := hpb ▸ pe_1_5_wit
  exact PEW.step 2 pb4 pe_1_4 pe_1_5 (by decide) pe_1_4_wit hh
lemma pe_2_5_wit : PEW 2 pb5 pe_2_5 := by
  rw [pe_2_5]
  have hpb : pb6 = pb5 ^ 2 := by rw [pb6]
  have hh : PEW (2 / 2) (pb5 ^ 2) pe_1_6 := hpb ▸ pe_1_6_wit
  exact PEW.step 2 pb5 pe_1_5 pe_1_6 (by decide) pe_1_5_wit hh
lemma pe_3_0_wit : PEW 3 pb0 pe_3_0 := by
  rw [pe_3_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (3 / 2) (pb0 ^ 2) pe_1_1 := hpb ▸ pe_1_1_wit
  exact PEW.step 3 pb0 pe_2_0 pe_1_1 (by decide) pe_2_0_wit hh
lemma pe_3_1_wit : PEW 3 pb1 pe_3_1 := by
  rw [pe_3_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (3 / 2) (pb1 ^ 2) pe_1_2 := hpb ▸ pe_1_2_wit
  exact PEW.step 3 pb1 pe_2_1 pe_1_2 (by decide) pe_2_1_wit hh
lemma pe_3_2_wit : PEW 3 pb2 pe_3_2 := by
  rw [pe_3_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (3 / 2) (pb2 ^ 2) pe_1_3 := hpb ▸ pe_1_3_wit
  exact PEW.step 3 pb2 pe_2_2 pe_1_3 (by decide) pe_2_2_wit hh
lemma pe_3_3_wit : PEW 3 pb3 pe_3_3 := by
  rw [pe_3_3]
  have hpb : pb4 = pb3 ^ 2 := by rw [pb4]
  have hh : PEW (3 / 2) (pb3 ^ 2) pe_1_4 := hpb ▸ pe_1_4_wit
  exact PEW.step 3 pb3 pe_2_3 pe_1_4 (by decide) pe_2_3_wit hh
lemma pe_3_4_wit : PEW 3 pb4 pe_3_4 := by
  rw [pe_3_4]
  have hpb : pb5 = pb4 ^ 2 := by rw [pb5]
  have hh : PEW (3 / 2) (pb4 ^ 2) pe_1_5 := hpb ▸ pe_1_5_wit
  exact PEW.step 3 pb4 pe_2_4 pe_1_5 (by decide) pe_2_4_wit hh
lemma pe_4_0_wit : PEW 4 pb0 pe_4_0 := by
  rw [pe_4_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (4 / 2) (pb0 ^ 2) pe_2_1 := hpb ▸ pe_2_1_wit
  exact PEW.step 4 pb0 pe_3_0 pe_2_1 (by decide) pe_3_0_wit hh
lemma pe_4_1_wit : PEW 4 pb1 pe_4_1 := by
  rw [pe_4_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (4 / 2) (pb1 ^ 2) pe_2_2 := hpb ▸ pe_2_2_wit
  exact PEW.step 4 pb1 pe_3_1 pe_2_2 (by decide) pe_3_1_wit hh
lemma pe_4_2_wit : PEW 4 pb2 pe_4_2 := by
  rw [pe_4_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (4 / 2) (pb2 ^ 2) pe_2_3 := hpb ▸ pe_2_3_wit
  exact PEW.step 4 pb2 pe_3_2 pe_2_3 (by decide) pe_3_2_wit hh
lemma pe_4_3_wit : PEW 4 pb3 pe_4_3 := by
  rw [pe_4_3]
  have hpb : pb4 = pb3 ^ 2 := by rw [pb4]
  have hh : PEW (4 / 2) (pb3 ^ 2) pe_2_4 := hpb ▸ pe_2_4_wit
  exact PEW.step 4 pb3 pe_3_3 pe_2_4 (by decide) pe_3_3_wit hh
lemma pe_4_4_wit : PEW 4 pb4 pe_4_4 := by
  rw [pe_4_4]
  have hpb : pb5 = pb4 ^ 2 := by rw [pb5]
  have hh : PEW (4 / 2) (pb4 ^ 2) pe_2_5 := hpb ▸ pe_2_5_wit
  exact PEW.step 4 pb4 pe_3_4 pe_2_5 (by decide) pe_3_4_wit hh
lemma pe_5_0_wit : PEW 5 pb0 pe_5_0 := by
  rw [pe_5_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (5 / 2) (pb0 ^ 2) pe_2_1 := hpb ▸ pe_2_1_wit
  exact PEW.step 5 pb0 pe_4_0 pe_2_1 (by decide) pe_4_0_wit hh
lemma pe_5_1_wit : PEW 5 pb1 pe_5_1 := by
  rw [pe_5_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (5 / 2) (pb1 ^ 2) pe_2_2 := hpb ▸ pe_2_2_wit
  exact PEW.step 5 pb1 pe_4_1 pe_2_2 (by decide) pe_4_1_wit hh
lemma pe_5_2_wit : PEW 5 pb2 pe_5_2 := by
  rw [pe_5_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (5 / 2) (pb2 ^ 2) pe_2_3 := hpb ▸ pe_2_3_wit
  exact PEW.step 5 pb2 pe_4_2 pe_2_3 (by decide) pe_4_2_wit hh
lemma pe_5_3_wit : PEW 5 pb3 pe_5_3 := by
  rw [pe_5_3]
  have hpb : pb4 = pb3 ^ 2 := by rw [pb4]
  have hh : PEW (5 / 2) (pb3 ^ 2) pe_2_4 := hpb ▸ pe_2_4_wit
  exact PEW.step 5 pb3 pe_4_3 pe_2_4 (by decide) pe_4_3_wit hh
lemma pe_6_0_wit : PEW 6 pb0 pe_6_0 := by
  rw [pe_6_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (6 / 2) (pb0 ^ 2) pe_3_1 := hpb ▸ pe_3_1_wit
  exact PEW.step 6 pb0 pe_5_0 pe_3_1 (by decide) pe_5_0_wit hh
lemma pe_6_1_wit : PEW 6 pb1 pe_6_1 := by
  rw [pe_6_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (6 / 2) (pb1 ^ 2) pe_3_2 := hpb ▸ pe_3_2_wit
  exact PEW.step 6 pb1 pe_5_1 pe_3_2 (by decide) pe_5_1_wit hh
lemma pe_6_2_wit : PEW 6 pb2 pe_6_2 := by
  rw [pe_6_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (6 / 2) (pb2 ^ 2) pe_3_3 := hpb ▸ pe_3_3_wit
  exact PEW.step 6 pb2 pe_5_2 pe_3_3 (by decide) pe_5_2_wit hh
lemma pe_6_3_wit : PEW 6 pb3 pe_6_3 := by
  rw [pe_6_3]
  have hpb : pb4 = pb3 ^ 2 := by rw [pb4]
  have hh : PEW (6 / 2) (pb3 ^ 2) pe_3_4 := hpb ▸ pe_3_4_wit
  exact PEW.step 6 pb3 pe_5_3 pe_3_4 (by decide) pe_5_3_wit hh
lemma pe_7_0_wit : PEW 7 pb0 pe_7_0 := by
  rw [pe_7_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (7 / 2) (pb0 ^ 2) pe_3_1 := hpb ▸ pe_3_1_wit
  exact PEW.step 7 pb0 pe_6_0 pe_3_1 (by decide) pe_6_0_wit hh
lemma pe_7_1_wit : PEW 7 pb1 pe_7_1 := by
  rw [pe_7_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (7 / 2) (pb1 ^ 2) pe_3_2 := hpb ▸ pe_3_2_wit
  exact PEW.step 7 pb1 pe_6_1 pe_3_2 (by decide) pe_6_1_wit hh
lemma pe_7_2_wit : PEW 7 pb2 pe_7_2 := by
  rw [pe_7_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (7 / 2) (pb2 ^ 2) pe_3_3 := hpb ▸ pe_3_3_wit
  exact PEW.step 7 pb2 pe_6_2 pe_3_3 (by decide) pe_6_2_wit hh
lemma pe_7_3_wit : PEW 7 pb3 pe_7_3 := by
  rw [pe_7_3]
  have hpb : pb4 = pb3 ^ 2 := by rw [pb4]
  have hh : PEW (7 / 2) (pb3 ^ 2) pe_3_4 := hpb ▸ pe_3_4_wit
  exact PEW.step 7 pb3 pe_6_3 pe_3_4 (by decide) pe_6_3_wit hh
lemma pe_8_0_wit : PEW 8 pb0 pe_8_0 := by
  rw [pe_8_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (8 / 2) (pb0 ^ 2) pe_4_1 := hpb ▸ pe_4_1_wit
  exact PEW.step 8 pb0 pe_7_0 pe_4_1 (by decide) pe_7_0_wit hh
lemma pe_8_1_wit : PEW 8 pb1 pe_8_1 := by
  rw [pe_8_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (8 / 2) (pb1 ^ 2) pe_4_2 := hpb ▸ pe_4_2_wit
  exact PEW.step 8 pb1 pe_7_1 pe_4_2 (by decide) pe_7_1_wit hh
lemma pe_8_2_wit : PEW 8 pb2 pe_8_2 := by
  rw [pe_8_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (8 / 2) (pb2 ^ 2) pe_4_3 := hpb ▸ pe_4_3_wit
  exact PEW.step 8 pb2 pe_7_2 pe_4_3 (by decide) pe_7_2_wit hh
lemma pe_8_3_wit : PEW 8 pb3 pe_8_3 := by
  rw [pe_8_3]
  have hpb : pb4 = pb3 ^ 2 := by rw [pb4]
  have hh : PEW (8 / 2) (pb3 ^ 2) pe_4_4 := hpb ▸ pe_4_4_wit
  exact PEW.step 8 pb3 pe_7_3 pe_4_4 (by decide) pe_7_3_wit hh
lemma pe_9_0_wit : PEW 9 pb0 pe_9_0 := by
  rw [pe_9_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (9 / 2) (pb0 ^ 2) pe_4_1 := hpb ▸ pe_4_1_wit
  exact PEW.step 9 pb0 pe_8_0 pe_4_1 (by decide) pe_8_0_wit hh
lemma pe_9_1_wit : PEW 9 pb1 pe_9_1 := by
  rw [pe_9_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (9 / 2) (pb1 ^ 2) pe_4_2 := hpb ▸ pe_4_2_wit
  exact PEW.step 9 pb1 pe_8_1 pe_4_2 (by decide) pe_8_1_wit hh
lemma pe_9_2_wit : PEW 9 pb2 pe_9_2 := by
  rw [pe_9_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (9 / 2) (pb2 ^ 2) pe_4_3 := hpb ▸ pe_4_3_wit
  exact PEW.step 9 pb2 pe_8_2 pe_4_3 (by decide) pe_8_2_wit hh
lemma pe_9_3_wit : PEW 9 pb3 pe_9_3 := by
  rw [pe_9_3]
  have hpb : pb4 = pb3 ^ 2 := by rw [pb4]
  have hh : PEW (9 / 2) (pb3 ^ 2) pe_4_4 := hpb ▸ pe_4_4_wit
  exact PEW.step 9 pb3 pe_8_3 pe_4_4 (by decide) pe_8_3_wit hh
lemma pe_10_0_wit : PEW 10 pb0 pe_10_0 := by
  rw [pe_10_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (10 / 2) (pb0 ^ 2) pe_5_1 := hpb ▸ pe_5_1_wit
  exact PEW.step 10 pb0 pe_9_0 pe_5_1 (by decide) pe_9_0_wit hh
lemma pe_10_1_wit : PEW 10 pb1 pe_10_1 := by
  rw [pe_10_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (10 / 2) (pb1 ^ 2) pe_5_2 := hpb ▸ pe_5_2_wit
  exact PEW.step 10 pb1 pe_9_1 pe_5_2 (by decide) pe_9_1_wit hh
lemma pe_10_2_wit : PEW 10 pb2 pe_10_2 := by
  rw [pe_10_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (10 / 2) (pb2 ^ 2) pe_5_3 := hpb ▸ pe_5_3_wit
  exact PEW.step 10 pb2 pe_9_2 pe_5_3 (by decide) pe_9_2_wit hh
lemma pe_11_0_wit : PEW 11 pb0 pe_11_0 := by
  rw [pe_11_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (11 / 2) (pb0 ^ 2) pe_5_1 := hpb ▸ pe_5_1_wit
  exact PEW.step 11 pb0 pe_10_0 pe_5_1 (by decide) pe_10_0_wit hh
lemma pe_11_1_wit : PEW 11 pb1 pe_11_1 := by
  rw [pe_11_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (11 / 2) (pb1 ^ 2) pe_5_2 := hpb ▸ pe_5_2_wit
  exact PEW.step 11 pb1 pe_10_1 pe_5_2 (by decide) pe_10_1_wit hh
lemma pe_11_2_wit : PEW 11 pb2 pe_11_2 := by
  rw [pe_11_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (11 / 2) (pb2 ^ 2) pe_5_3 := hpb ▸ pe_5_3_wit
  exact PEW.step 11 pb2 pe_10_2 pe_5_3 (by decide) pe_10_2_wit hh
lemma pe_12_0_wit : PEW 12 pb0 pe_12_0 := by
  rw [pe_12_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (12 / 2) (pb0 ^ 2) pe_6_1 := hpb ▸ pe_6_1_wit
  exact PEW.step 12 pb0 pe_11_0 pe_6_1 (by decide) pe_11_0_wit hh
lemma pe_12_1_wit : PEW 12 pb1 pe_12_1 := by
  rw [pe_12_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (12 / 2) (pb1 ^ 2) pe_6_2 := hpb ▸ pe_6_2_wit
  exact PEW.step 12 pb1 pe_11_1 pe_6_2 (by decide) pe_11_1_wit hh
lemma pe_12_2_wit : PEW 12 pb2 pe_12_2 := by
  rw [pe_12_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (12 / 2) (pb2 ^ 2) pe_6_3 := hpb ▸ pe_6_3_wit
  exact PEW.step 12 pb2 pe_11_2 pe_6_3 (by decide) pe_11_2_wit hh
lemma pe_13_0_wit : PEW 13 pb0 pe_13_0 := by
  rw [pe_13_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (13 / 2) (pb0 ^ 2) pe_6_1 := hpb ▸ pe_6_1_wit
  exact PEW.step 13 pb0 pe_12_0 pe_6_1 (by decide) pe_12_0_wit hh
lemma pe_13_1_wit : PEW 13 pb1 pe_13_1 := by
  rw [pe_13_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (13 / 2) (pb1 ^ 2) pe_6_2 := hpb ▸ pe_6_2_wit
  exact PEW.step 13 pb1 pe_12_1 pe_6_2 (by decide) pe_12_1_wit hh
lemma pe_13_2_wit : PEW 13 pb2 pe_13_2 := by
  rw [pe_13_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (13 / 2) (pb2 ^ 2) pe_6_3 := hpb ▸ pe_6_3_wit
  exact PEW.step 13 pb2 pe_12_2 pe_6_3 (by decide) pe_12_2_wit hh
lemma pe_14_0_wit : PEW 14 pb0 pe_14_0 := by
  rw [pe_14_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (14 / 2) (pb0 ^ 2) pe_7_1 := hpb ▸ pe_7_1_wit
  exact PEW.step 14 pb0 pe_13_0 pe_7_1 (by decide) pe_13_0_wit hh
lemma pe_14_1_wit : PEW 14 pb1 pe_14_1 := by
  rw [pe_14_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (14 / 2) (pb1 ^ 2) pe_7_2 := hpb ▸ pe_7_2_wit
  exact PEW.step 14 pb1 pe_13_1 pe_7_2 (by decide) pe_13_1_wit hh
lemma pe_14_2_wit : PEW 14 pb2 pe_14_2 := by
  rw [pe_14_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (14 / 2) (pb2 ^ 2) pe_7_3 := hpb ▸ pe_7_3_wit
  exact PEW.step 14 pb2 pe_13_2 pe_7_3 (by decide) pe_13_2_wit hh
lemma pe_15_0_wit : PEW 15 pb0 pe_15_0 := by
  rw [pe_15_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (15 / 2) (pb0 ^ 2) pe_7_1 := hpb ▸ pe_7_1_wit
  exact PEW.step 15 pb0 pe_14_0 pe_7_1 (by decide) pe_14_0_wit hh
lemma pe_15_1_wit : PEW 15 pb1 pe_15_1 := by
  rw [pe_15_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (15 / 2) (pb1 ^ 2) pe_7_2 := hpb ▸ pe_7_2_wit
  exact PEW.step 15 pb1 pe_14_1 pe_7_2 (by decide) pe_14_1_wit hh
lemma pe_15_2_wit : PEW 15 pb2 pe_15_2 := by
  rw [pe_15_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (15 / 2) (pb2 ^ 2) pe_7_3 := hpb ▸ pe_7_3_wit
  exact PEW.step 15 pb2 pe_14_2 pe_7_3 (by decide) pe_14_2_wit hh
lemma pe_16_0_wit : PEW 16 pb0 pe_16_0 := by
  rw [pe_16_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (16 / 2) (pb0 ^ 2) pe_8_1 := hpb ▸ pe_8_1_wit
  exact PEW.step 16 pb0 pe_15_0 pe_8_1 (by decide) pe_15_0_wit hh
lemma pe_16_1_wit : PEW 16 pb1 pe_16_1 := by
  rw [pe_16_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (16 / 2) (pb1 ^ 2) pe_8_2 := hpb ▸ pe_8_2_wit
  exact PEW.step 16 pb1 pe_15_1 pe_8_2 (by decide) pe_15_1_wit hh
lemma pe_16_2_wit : PEW 16 pb2 pe_16_2 := by
  rw [pe_16_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (16 / 2) (pb2 ^ 2) pe_8_3 := hpb ▸ pe_8_3_wit
  exact PEW.step 16 pb2 pe_15_2 pe_8_3 (by decide) pe_15_2_wit hh
lemma pe_17_0_wit : PEW 17 pb0 pe_17_0 := by
  rw [pe_17_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (17 / 2) (pb0 ^ 2) pe_8_1 := hpb ▸ pe_8_1_wit
  exact PEW.step 17 pb0 pe_16_0 pe_8_1 (by decide) pe_16_0_wit hh
lemma pe_17_1_wit : PEW 17 pb1 pe_17_1 := by
  rw [pe_17_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (17 / 2) (pb1 ^ 2) pe_8_2 := hpb ▸ pe_8_2_wit
  exact PEW.step 17 pb1 pe_16_1 pe_8_2 (by decide) pe_16_1_wit hh
lemma pe_17_2_wit : PEW 17 pb2 pe_17_2 := by
  rw [pe_17_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (17 / 2) (pb2 ^ 2) pe_8_3 := hpb ▸ pe_8_3_wit
  exact PEW.step 17 pb2 pe_16_2 pe_8_3 (by decide) pe_16_2_wit hh
lemma pe_18_0_wit : PEW 18 pb0 pe_18_0 := by
  rw [pe_18_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (18 / 2) (pb0 ^ 2) pe_9_1 := hpb ▸ pe_9_1_wit
  exact PEW.step 18 pb0 pe_17_0 pe_9_1 (by decide) pe_17_0_wit hh
lemma pe_18_1_wit : PEW 18 pb1 pe_18_1 := by
  rw [pe_18_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (18 / 2) (pb1 ^ 2) pe_9_2 := hpb ▸ pe_9_2_wit
  exact PEW.step 18 pb1 pe_17_1 pe_9_2 (by decide) pe_17_1_wit hh
lemma pe_18_2_wit : PEW 18 pb2 pe_18_2 := by
  rw [pe_18_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (18 / 2) (pb2 ^ 2) pe_9_3 := hpb ▸ pe_9_3_wit
  exact PEW.step 18 pb2 pe_17_2 pe_9_3 (by decide) pe_17_2_wit hh
lemma pe_19_0_wit : PEW 19 pb0 pe_19_0 := by
  rw [pe_19_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (19 / 2) (pb0 ^ 2) pe_9_1 := hpb ▸ pe_9_1_wit
  exact PEW.step 19 pb0 pe_18_0 pe_9_1 (by decide) pe_18_0_wit hh
lemma pe_19_1_wit : PEW 19 pb1 pe_19_1 := by
  rw [pe_19_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (19 / 2) (pb1 ^ 2) pe_9_2 := hpb ▸ pe_9_2_wit
  exact PEW.step 19 pb1 pe_18_1 pe_9_2 (by decide) pe_18_1_wit hh
lemma pe_19_2_wit : PEW 19 pb2 pe_19_2 := by
  rw [pe_19_2]
  have hpb : pb3 = pb2 ^ 2 := by rw [pb3]
  have hh : PEW (19 / 2) (pb2 ^ 2) pe_9_3 := hpb ▸ pe_9_3_wit
  exact PEW.step 19 pb2 pe_18_2 pe_9_3 (by decide) pe_18_2_wit hh
lemma pe_20_0_wit : PEW 20 pb0 pe_20_0 := by
  rw [pe_20_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (20 / 2) (pb0 ^ 2) pe_10_1 := hpb ▸ pe_10_1_wit
  exact PEW.step 20 pb0 pe_19_0 pe_10_1 (by decide) pe_19_0_wit hh
lemma pe_20_1_wit : PEW 20 pb1 pe_20_1 := by
  rw [pe_20_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (20 / 2) (pb1 ^ 2) pe_10_2 := hpb ▸ pe_10_2_wit
  exact PEW.step 20 pb1 pe_19_1 pe_10_2 (by decide) pe_19_1_wit hh
lemma pe_21_0_wit : PEW 21 pb0 pe_21_0 := by
  rw [pe_21_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (21 / 2) (pb0 ^ 2) pe_10_1 := hpb ▸ pe_10_1_wit
  exact PEW.step 21 pb0 pe_20_0 pe_10_1 (by decide) pe_20_0_wit hh
lemma pe_21_1_wit : PEW 21 pb1 pe_21_1 := by
  rw [pe_21_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (21 / 2) (pb1 ^ 2) pe_10_2 := hpb ▸ pe_10_2_wit
  exact PEW.step 21 pb1 pe_20_1 pe_10_2 (by decide) pe_20_1_wit hh
lemma pe_22_0_wit : PEW 22 pb0 pe_22_0 := by
  rw [pe_22_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (22 / 2) (pb0 ^ 2) pe_11_1 := hpb ▸ pe_11_1_wit
  exact PEW.step 22 pb0 pe_21_0 pe_11_1 (by decide) pe_21_0_wit hh
lemma pe_22_1_wit : PEW 22 pb1 pe_22_1 := by
  rw [pe_22_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (22 / 2) (pb1 ^ 2) pe_11_2 := hpb ▸ pe_11_2_wit
  exact PEW.step 22 pb1 pe_21_1 pe_11_2 (by decide) pe_21_1_wit hh
lemma pe_23_0_wit : PEW 23 pb0 pe_23_0 := by
  rw [pe_23_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (23 / 2) (pb0 ^ 2) pe_11_1 := hpb ▸ pe_11_1_wit
  exact PEW.step 23 pb0 pe_22_0 pe_11_1 (by decide) pe_22_0_wit hh
lemma pe_23_1_wit : PEW 23 pb1 pe_23_1 := by
  rw [pe_23_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (23 / 2) (pb1 ^ 2) pe_11_2 := hpb ▸ pe_11_2_wit
  exact PEW.step 23 pb1 pe_22_1 pe_11_2 (by decide) pe_22_1_wit hh
lemma pe_24_0_wit : PEW 24 pb0 pe_24_0 := by
  rw [pe_24_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (24 / 2) (pb0 ^ 2) pe_12_1 := hpb ▸ pe_12_1_wit
  exact PEW.step 24 pb0 pe_23_0 pe_12_1 (by decide) pe_23_0_wit hh
lemma pe_24_1_wit : PEW 24 pb1 pe_24_1 := by
  rw [pe_24_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (24 / 2) (pb1 ^ 2) pe_12_2 := hpb ▸ pe_12_2_wit
  exact PEW.step 24 pb1 pe_23_1 pe_12_2 (by decide) pe_23_1_wit hh
lemma pe_25_0_wit : PEW 25 pb0 pe_25_0 := by
  rw [pe_25_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (25 / 2) (pb0 ^ 2) pe_12_1 := hpb ▸ pe_12_1_wit
  exact PEW.step 25 pb0 pe_24_0 pe_12_1 (by decide) pe_24_0_wit hh
lemma pe_25_1_wit : PEW 25 pb1 pe_25_1 := by
  rw [pe_25_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (25 / 2) (pb1 ^ 2) pe_12_2 := hpb ▸ pe_12_2_wit
  exact PEW.step 25 pb1 pe_24_1 pe_12_2 (by decide) pe_24_1_wit hh
lemma pe_26_0_wit : PEW 26 pb0 pe_26_0 := by
  rw [pe_26_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (26 / 2) (pb0 ^ 2) pe_13_1 := hpb ▸ pe_13_1_wit
  exact PEW.step 26 pb0 pe_25_0 pe_13_1 (by decide) pe_25_0_wit hh
lemma pe_26_1_wit : PEW 26 pb1 pe_26_1 := by
  rw [pe_26_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (26 / 2) (pb1 ^ 2) pe_13_2 := hpb ▸ pe_13_2_wit
  exact PEW.step 26 pb1 pe_25_1 pe_13_2 (by decide) pe_25_1_wit hh
lemma pe_27_0_wit : PEW 27 pb0 pe_27_0 := by
  rw [pe_27_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (27 / 2) (pb0 ^ 2) pe_13_1 := hpb ▸ pe_13_1_wit
  exact PEW.step 27 pb0 pe_26_0 pe_13_1 (by decide) pe_26_0_wit hh
lemma pe_27_1_wit : PEW 27 pb1 pe_27_1 := by
  rw [pe_27_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (27 / 2) (pb1 ^ 2) pe_13_2 := hpb ▸ pe_13_2_wit
  exact PEW.step 27 pb1 pe_26_1 pe_13_2 (by decide) pe_26_1_wit hh
lemma pe_28_0_wit : PEW 28 pb0 pe_28_0 := by
  rw [pe_28_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (28 / 2) (pb0 ^ 2) pe_14_1 := hpb ▸ pe_14_1_wit
  exact PEW.step 28 pb0 pe_27_0 pe_14_1 (by decide) pe_27_0_wit hh
lemma pe_28_1_wit : PEW 28 pb1 pe_28_1 := by
  rw [pe_28_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (28 / 2) (pb1 ^ 2) pe_14_2 := hpb ▸ pe_14_2_wit
  exact PEW.step 28 pb1 pe_27_1 pe_14_2 (by decide) pe_27_1_wit hh
lemma pe_29_0_wit : PEW 29 pb0 pe_29_0 := by
  rw [pe_29_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (29 / 2) (pb0 ^ 2) pe_14_1 := hpb ▸ pe_14_1_wit
  exact PEW.step 29 pb0 pe_28_0 pe_14_1 (by decide) pe_28_0_wit hh
lemma pe_29_1_wit : PEW 29 pb1 pe_29_1 := by
  rw [pe_29_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (29 / 2) (pb1 ^ 2) pe_14_2 := hpb ▸ pe_14_2_wit
  exact PEW.step 29 pb1 pe_28_1 pe_14_2 (by decide) pe_28_1_wit hh
lemma pe_30_0_wit : PEW 30 pb0 pe_30_0 := by
  rw [pe_30_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (30 / 2) (pb0 ^ 2) pe_15_1 := hpb ▸ pe_15_1_wit
  exact PEW.step 30 pb0 pe_29_0 pe_15_1 (by decide) pe_29_0_wit hh
lemma pe_30_1_wit : PEW 30 pb1 pe_30_1 := by
  rw [pe_30_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (30 / 2) (pb1 ^ 2) pe_15_2 := hpb ▸ pe_15_2_wit
  exact PEW.step 30 pb1 pe_29_1 pe_15_2 (by decide) pe_29_1_wit hh
lemma pe_31_0_wit : PEW 31 pb0 pe_31_0 := by
  rw [pe_31_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (31 / 2) (pb0 ^ 2) pe_15_1 := hpb ▸ pe_15_1_wit
  exact PEW.step 31 pb0 pe_30_0 pe_15_1 (by decide) pe_30_0_wit hh
lemma pe_31_1_wit : PEW 31 pb1 pe_31_1 := by
  rw [pe_31_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (31 / 2) (pb1 ^ 2) pe_15_2 := hpb ▸ pe_15_2_wit
  exact PEW.step 31 pb1 pe_30_1 pe_15_2 (by decide) pe_30_1_wit hh
lemma pe_32_0_wit : PEW 32 pb0 pe_32_0 := by
  rw [pe_32_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (32 / 2) (pb0 ^ 2) pe_16_1 := hpb ▸ pe_16_1_wit
  exact PEW.step 32 pb0 pe_31_0 pe_16_1 (by decide) pe_31_0_wit hh
lemma pe_32_1_wit : PEW 32 pb1 pe_32_1 := by
  rw [pe_32_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (32 / 2) (pb1 ^ 2) pe_16_2 := hpb ▸ pe_16_2_wit
  exact PEW.step 32 pb1 pe_31_1 pe_16_2 (by decide) pe_31_1_wit hh
lemma pe_33_0_wit : PEW 33 pb0 pe_33_0 := by
  rw [pe_33_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (33 / 2) (pb0 ^ 2) pe_16_1 := hpb ▸ pe_16_1_wit
  exact PEW.step 33 pb0 pe_32_0 pe_16_1 (by decide) pe_32_0_wit hh
lemma pe_33_1_wit : PEW 33 pb1 pe_33_1 := by
  rw [pe_33_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (33 / 2) (pb1 ^ 2) pe_16_2 := hpb ▸ pe_16_2_wit
  exact PEW.step 33 pb1 pe_32_1 pe_16_2 (by decide) pe_32_1_wit hh
lemma pe_34_0_wit : PEW 34 pb0 pe_34_0 := by
  rw [pe_34_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (34 / 2) (pb0 ^ 2) pe_17_1 := hpb ▸ pe_17_1_wit
  exact PEW.step 34 pb0 pe_33_0 pe_17_1 (by decide) pe_33_0_wit hh
lemma pe_34_1_wit : PEW 34 pb1 pe_34_1 := by
  rw [pe_34_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (34 / 2) (pb1 ^ 2) pe_17_2 := hpb ▸ pe_17_2_wit
  exact PEW.step 34 pb1 pe_33_1 pe_17_2 (by decide) pe_33_1_wit hh
lemma pe_35_0_wit : PEW 35 pb0 pe_35_0 := by
  rw [pe_35_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (35 / 2) (pb0 ^ 2) pe_17_1 := hpb ▸ pe_17_1_wit
  exact PEW.step 35 pb0 pe_34_0 pe_17_1 (by decide) pe_34_0_wit hh
lemma pe_35_1_wit : PEW 35 pb1 pe_35_1 := by
  rw [pe_35_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (35 / 2) (pb1 ^ 2) pe_17_2 := hpb ▸ pe_17_2_wit
  exact PEW.step 35 pb1 pe_34_1 pe_17_2 (by decide) pe_34_1_wit hh
lemma pe_36_0_wit : PEW 36 pb0 pe_36_0 := by
  rw [pe_36_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (36 / 2) (pb0 ^ 2) pe_18_1 := hpb ▸ pe_18_1_wit
  exact PEW.step 36 pb0 pe_35_0 pe_18_1 (by decide) pe_35_0_wit hh
lemma pe_36_1_wit : PEW 36 pb1 pe_36_1 := by
  rw [pe_36_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (36 / 2) (pb1 ^ 2) pe_18_2 := hpb ▸ pe_18_2_wit
  exact PEW.step 36 pb1 pe_35_1 pe_18_2 (by decide) pe_35_1_wit hh
lemma pe_37_0_wit : PEW 37 pb0 pe_37_0 := by
  rw [pe_37_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (37 / 2) (pb0 ^ 2) pe_18_1 := hpb ▸ pe_18_1_wit
  exact PEW.step 37 pb0 pe_36_0 pe_18_1 (by decide) pe_36_0_wit hh
lemma pe_37_1_wit : PEW 37 pb1 pe_37_1 := by
  rw [pe_37_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (37 / 2) (pb1 ^ 2) pe_18_2 := hpb ▸ pe_18_2_wit
  exact PEW.step 37 pb1 pe_36_1 pe_18_2 (by decide) pe_36_1_wit hh
lemma pe_38_0_wit : PEW 38 pb0 pe_38_0 := by
  rw [pe_38_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (38 / 2) (pb0 ^ 2) pe_19_1 := hpb ▸ pe_19_1_wit
  exact PEW.step 38 pb0 pe_37_0 pe_19_1 (by decide) pe_37_0_wit hh
lemma pe_38_1_wit : PEW 38 pb1 pe_38_1 := by
  rw [pe_38_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (38 / 2) (pb1 ^ 2) pe_19_2 := hpb ▸ pe_19_2_wit
  exact PEW.step 38 pb1 pe_37_1 pe_19_2 (by decide) pe_37_1_wit hh
lemma pe_39_0_wit : PEW 39 pb0 pe_39_0 := by
  rw [pe_39_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (39 / 2) (pb0 ^ 2) pe_19_1 := hpb ▸ pe_19_1_wit
  exact PEW.step 39 pb0 pe_38_0 pe_19_1 (by decide) pe_38_0_wit hh
lemma pe_39_1_wit : PEW 39 pb1 pe_39_1 := by
  rw [pe_39_1]
  have hpb : pb2 = pb1 ^ 2 := by rw [pb2]
  have hh : PEW (39 / 2) (pb1 ^ 2) pe_19_2 := hpb ▸ pe_19_2_wit
  exact PEW.step 39 pb1 pe_38_1 pe_19_2 (by decide) pe_38_1_wit hh
lemma pe_40_0_wit : PEW 40 pb0 pe_40_0 := by
  rw [pe_40_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (40 / 2) (pb0 ^ 2) pe_20_1 := hpb ▸ pe_20_1_wit
  exact PEW.step 40 pb0 pe_39_0 pe_20_1 (by decide) pe_39_0_wit hh
lemma pe_41_0_wit : PEW 41 pb0 pe_41_0 := by
  rw [pe_41_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (41 / 2) (pb0 ^ 2) pe_20_1 := hpb ▸ pe_20_1_wit
  exact PEW.step 41 pb0 pe_40_0 pe_20_1 (by decide) pe_40_0_wit hh
lemma pe_42_0_wit : PEW 42 pb0 pe_42_0 := by
  rw [pe_42_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (42 / 2) (pb0 ^ 2) pe_21_1 := hpb ▸ pe_21_1_wit
  exact PEW.step 42 pb0 pe_41_0 pe_21_1 (by decide) pe_41_0_wit hh
lemma pe_43_0_wit : PEW 43 pb0 pe_43_0 := by
  rw [pe_43_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (43 / 2) (pb0 ^ 2) pe_21_1 := hpb ▸ pe_21_1_wit
  exact PEW.step 43 pb0 pe_42_0 pe_21_1 (by decide) pe_42_0_wit hh
lemma pe_44_0_wit : PEW 44 pb0 pe_44_0 := by
  rw [pe_44_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (44 / 2) (pb0 ^ 2) pe_22_1 := hpb ▸ pe_22_1_wit
  exact PEW.step 44 pb0 pe_43_0 pe_22_1 (by decide) pe_43_0_wit hh
lemma pe_45_0_wit : PEW 45 pb0 pe_45_0 := by
  rw [pe_45_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (45 / 2) (pb0 ^ 2) pe_22_1 := hpb ▸ pe_22_1_wit
  exact PEW.step 45 pb0 pe_44_0 pe_22_1 (by decide) pe_44_0_wit hh
lemma pe_46_0_wit : PEW 46 pb0 pe_46_0 := by
  rw [pe_46_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (46 / 2) (pb0 ^ 2) pe_23_1 := hpb ▸ pe_23_1_wit
  exact PEW.step 46 pb0 pe_45_0 pe_23_1 (by decide) pe_45_0_wit hh
lemma pe_47_0_wit : PEW 47 pb0 pe_47_0 := by
  rw [pe_47_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (47 / 2) (pb0 ^ 2) pe_23_1 := hpb ▸ pe_23_1_wit
  exact PEW.step 47 pb0 pe_46_0 pe_23_1 (by decide) pe_46_0_wit hh
lemma pe_48_0_wit : PEW 48 pb0 pe_48_0 := by
  rw [pe_48_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (48 / 2) (pb0 ^ 2) pe_24_1 := hpb ▸ pe_24_1_wit
  exact PEW.step 48 pb0 pe_47_0 pe_24_1 (by decide) pe_47_0_wit hh
lemma pe_49_0_wit : PEW 49 pb0 pe_49_0 := by
  rw [pe_49_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (49 / 2) (pb0 ^ 2) pe_24_1 := hpb ▸ pe_24_1_wit
  exact PEW.step 49 pb0 pe_48_0 pe_24_1 (by decide) pe_48_0_wit hh
lemma pe_50_0_wit : PEW 50 pb0 pe_50_0 := by
  rw [pe_50_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (50 / 2) (pb0 ^ 2) pe_25_1 := hpb ▸ pe_25_1_wit
  exact PEW.step 50 pb0 pe_49_0 pe_25_1 (by decide) pe_49_0_wit hh
lemma pe_51_0_wit : PEW 51 pb0 pe_51_0 := by
  rw [pe_51_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (51 / 2) (pb0 ^ 2) pe_25_1 := hpb ▸ pe_25_1_wit
  exact PEW.step 51 pb0 pe_50_0 pe_25_1 (by decide) pe_50_0_wit hh
lemma pe_52_0_wit : PEW 52 pb0 pe_52_0 := by
  rw [pe_52_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (52 / 2) (pb0 ^ 2) pe_26_1 := hpb ▸ pe_26_1_wit
  exact PEW.step 52 pb0 pe_51_0 pe_26_1 (by decide) pe_51_0_wit hh
lemma pe_53_0_wit : PEW 53 pb0 pe_53_0 := by
  rw [pe_53_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (53 / 2) (pb0 ^ 2) pe_26_1 := hpb ▸ pe_26_1_wit
  exact PEW.step 53 pb0 pe_52_0 pe_26_1 (by decide) pe_52_0_wit hh
lemma pe_54_0_wit : PEW 54 pb0 pe_54_0 := by
  rw [pe_54_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (54 / 2) (pb0 ^ 2) pe_27_1 := hpb ▸ pe_27_1_wit
  exact PEW.step 54 pb0 pe_53_0 pe_27_1 (by decide) pe_53_0_wit hh
lemma pe_55_0_wit : PEW 55 pb0 pe_55_0 := by
  rw [pe_55_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (55 / 2) (pb0 ^ 2) pe_27_1 := hpb ▸ pe_27_1_wit
  exact PEW.step 55 pb0 pe_54_0 pe_27_1 (by decide) pe_54_0_wit hh
lemma pe_56_0_wit : PEW 56 pb0 pe_56_0 := by
  rw [pe_56_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (56 / 2) (pb0 ^ 2) pe_28_1 := hpb ▸ pe_28_1_wit
  exact PEW.step 56 pb0 pe_55_0 pe_28_1 (by decide) pe_55_0_wit hh
lemma pe_57_0_wit : PEW 57 pb0 pe_57_0 := by
  rw [pe_57_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (57 / 2) (pb0 ^ 2) pe_28_1 := hpb ▸ pe_28_1_wit
  exact PEW.step 57 pb0 pe_56_0 pe_28_1 (by decide) pe_56_0_wit hh
lemma pe_58_0_wit : PEW 58 pb0 pe_58_0 := by
  rw [pe_58_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (58 / 2) (pb0 ^ 2) pe_29_1 := hpb ▸ pe_29_1_wit
  exact PEW.step 58 pb0 pe_57_0 pe_29_1 (by decide) pe_57_0_wit hh
lemma pe_59_0_wit : PEW 59 pb0 pe_59_0 := by
  rw [pe_59_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (59 / 2) (pb0 ^ 2) pe_29_1 := hpb ▸ pe_29_1_wit
  exact PEW.step 59 pb0 pe_58_0 pe_29_1 (by decide) pe_58_0_wit hh
lemma pe_60_0_wit : PEW 60 pb0 pe_60_0 := by
  rw [pe_60_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (60 / 2) (pb0 ^ 2) pe_30_1 := hpb ▸ pe_30_1_wit
  exact PEW.step 60 pb0 pe_59_0 pe_30_1 (by decide) pe_59_0_wit hh
lemma pe_61_0_wit : PEW 61 pb0 pe_61_0 := by
  rw [pe_61_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (61 / 2) (pb0 ^ 2) pe_30_1 := hpb ▸ pe_30_1_wit
  exact PEW.step 61 pb0 pe_60_0 pe_30_1 (by decide) pe_60_0_wit hh
lemma pe_62_0_wit : PEW 62 pb0 pe_62_0 := by
  rw [pe_62_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (62 / 2) (pb0 ^ 2) pe_31_1 := hpb ▸ pe_31_1_wit
  exact PEW.step 62 pb0 pe_61_0 pe_31_1 (by decide) pe_61_0_wit hh
lemma pe_63_0_wit : PEW 63 pb0 pe_63_0 := by
  rw [pe_63_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (63 / 2) (pb0 ^ 2) pe_31_1 := hpb ▸ pe_31_1_wit
  exact PEW.step 63 pb0 pe_62_0 pe_31_1 (by decide) pe_62_0_wit hh
lemma pe_64_0_wit : PEW 64 pb0 pe_64_0 := by
  rw [pe_64_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (64 / 2) (pb0 ^ 2) pe_32_1 := hpb ▸ pe_32_1_wit
  exact PEW.step 64 pb0 pe_63_0 pe_32_1 (by decide) pe_63_0_wit hh
lemma pe_65_0_wit : PEW 65 pb0 pe_65_0 := by
  rw [pe_65_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (65 / 2) (pb0 ^ 2) pe_32_1 := hpb ▸ pe_32_1_wit
  exact PEW.step 65 pb0 pe_64_0 pe_32_1 (by decide) pe_64_0_wit hh
lemma pe_66_0_wit : PEW 66 pb0 pe_66_0 := by
  rw [pe_66_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (66 / 2) (pb0 ^ 2) pe_33_1 := hpb ▸ pe_33_1_wit
  exact PEW.step 66 pb0 pe_65_0 pe_33_1 (by decide) pe_65_0_wit hh
lemma pe_67_0_wit : PEW 67 pb0 pe_67_0 := by
  rw [pe_67_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (67 / 2) (pb0 ^ 2) pe_33_1 := hpb ▸ pe_33_1_wit
  exact PEW.step 67 pb0 pe_66_0 pe_33_1 (by decide) pe_66_0_wit hh
lemma pe_68_0_wit : PEW 68 pb0 pe_68_0 := by
  rw [pe_68_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (68 / 2) (pb0 ^ 2) pe_34_1 := hpb ▸ pe_34_1_wit
  exact PEW.step 68 pb0 pe_67_0 pe_34_1 (by decide) pe_67_0_wit hh
lemma pe_69_0_wit : PEW 69 pb0 pe_69_0 := by
  rw [pe_69_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (69 / 2) (pb0 ^ 2) pe_34_1 := hpb ▸ pe_34_1_wit
  exact PEW.step 69 pb0 pe_68_0 pe_34_1 (by decide) pe_68_0_wit hh
lemma pe_70_0_wit : PEW 70 pb0 pe_70_0 := by
  rw [pe_70_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (70 / 2) (pb0 ^ 2) pe_35_1 := hpb ▸ pe_35_1_wit
  exact PEW.step 70 pb0 pe_69_0 pe_35_1 (by decide) pe_69_0_wit hh
lemma pe_71_0_wit : PEW 71 pb0 pe_71_0 := by
  rw [pe_71_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (71 / 2) (pb0 ^ 2) pe_35_1 := hpb ▸ pe_35_1_wit
  exact PEW.step 71 pb0 pe_70_0 pe_35_1 (by decide) pe_70_0_wit hh
lemma pe_72_0_wit : PEW 72 pb0 pe_72_0 := by
  rw [pe_72_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (72 / 2) (pb0 ^ 2) pe_36_1 := hpb ▸ pe_36_1_wit
  exact PEW.step 72 pb0 pe_71_0 pe_36_1 (by decide) pe_71_0_wit hh
lemma pe_73_0_wit : PEW 73 pb0 pe_73_0 := by
  rw [pe_73_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (73 / 2) (pb0 ^ 2) pe_36_1 := hpb ▸ pe_36_1_wit
  exact PEW.step 73 pb0 pe_72_0 pe_36_1 (by decide) pe_72_0_wit hh
lemma pe_74_0_wit : PEW 74 pb0 pe_74_0 := by
  rw [pe_74_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (74 / 2) (pb0 ^ 2) pe_37_1 := hpb ▸ pe_37_1_wit
  exact PEW.step 74 pb0 pe_73_0 pe_37_1 (by decide) pe_73_0_wit hh
lemma pe_75_0_wit : PEW 75 pb0 pe_75_0 := by
  rw [pe_75_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (75 / 2) (pb0 ^ 2) pe_37_1 := hpb ▸ pe_37_1_wit
  exact PEW.step 75 pb0 pe_74_0 pe_37_1 (by decide) pe_74_0_wit hh
lemma pe_76_0_wit : PEW 76 pb0 pe_76_0 := by
  rw [pe_76_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (76 / 2) (pb0 ^ 2) pe_38_1 := hpb ▸ pe_38_1_wit
  exact PEW.step 76 pb0 pe_75_0 pe_38_1 (by decide) pe_75_0_wit hh
lemma pe_77_0_wit : PEW 77 pb0 pe_77_0 := by
  rw [pe_77_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (77 / 2) (pb0 ^ 2) pe_38_1 := hpb ▸ pe_38_1_wit
  exact PEW.step 77 pb0 pe_76_0 pe_38_1 (by decide) pe_76_0_wit hh
lemma pe_78_0_wit : PEW 78 pb0 pe_78_0 := by
  rw [pe_78_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (78 / 2) (pb0 ^ 2) pe_39_1 := hpb ▸ pe_39_1_wit
  exact PEW.step 78 pb0 pe_77_0 pe_39_1 (by decide) pe_77_0_wit hh
lemma pe_79_0_wit : PEW 79 pb0 pe_79_0 := by
  rw [pe_79_0]
  have hpb : pb1 = pb0 ^ 2 := by rw [pb1]
  have hh : PEW (79 / 2) (pb0 ^ 2) pe_39_1 := hpb ▸ pe_39_1_wit
  exact PEW.step 79 pb0 pe_78_0 pe_39_1 (by decide) pe_78_0_wit hh

lemma pe_78_0_correct : pe_78_0 = packedEven 78 packBase := by
  have h := PEW.sound pe_78_0_wit
  rw [pb0] at h
  exact h

lemma pe_79_0_correct : pe_79_0 = packedEven 79 packBase := by
  have h := PEW.sound pe_79_0_wit
  rw [pb0] at h
  exact h

/-- A small recursive upper bound for evaluation at one.  Unlike the
exact value, this recurrence is inexpensive enough to use directly in a kernel
arithmetic check. -/
def packedOneBound : ℕ → ℕ
  | 0 => 1
  | m + 1 => jumpLength m * packedOneBound m +
      (1 + 1) ^ (2 * m + 2) * packedOneBound ((m + 1) / 2)
termination_by m => m
decreasing_by all_goals omega

lemma packedJump_one (m : ℕ) : packedJump m 1 = jumpLength m := by
  simp [packedJump]

lemma packedEven_one_le_bound (m : ℕ) : packedEven m 1 ≤ packedOneBound m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [packedEven.eq_1]
      simp [packedOneBound]
    | succ m =>
      rw [packedEven.eq_2]
      simp only [one_pow]
      rw [packedJump_one, packedOneBound]
      gcongr
      · exact ih m (by omega)
      · exact ih ((m + 1) / 2) (by omega)

lemma packBase_one_lt : 1 < packBase := by
  decide +kernel

lemma packedEven78_one_lt_base : packedEven 78 1 < packBase := by
  unfold packBase
  exact lt_of_le_of_lt (packedEven_one_le_bound 78) (by decide +kernel)

lemma packedEven79_one_lt_base : packedEven 79 1 < packBase := by
  unfold packBase
  exact lt_of_le_of_lt (packedEven_one_le_bound 79) (by decide +kernel)

def row78 : List ℕ := Nat.digits packBase pe_78_0
def row79 : List ℕ := Nat.digits packBase pe_79_0

/-- Iterated division by the packing base.  This shares the long division
work along a digit chain instead of recomputing a large power for each digit. -/
def divBase (v : ℕ) : ℕ → ℕ
  | 0 => v
  | k + 1 => divBase v k / packBase

lemma divBase_eq (v k : ℕ) : divBase v k = v / packBase ^ k := by
  induction k with
  | zero => simp [divBase]
  | succ k ih =>
    rw [divBase, ih, Nat.div_div_eq_div_mul, pow_succ]

lemma digits_getD_eq_div_mod (b n k : ℕ) (hb : 1 < b) :
    (Nat.digits b n)[k]?.getD 0 = n / b ^ k % b := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [hn]
    · rw [Nat.digits_eq_cons_digits_div hb hn]
      simp
  | succ k ih =>
    by_cases hn : n = 0
    · simp [hn]
    · rw [Nat.digits_eq_cons_digits_div hb hn]
      simp only [List.getElem?_cons_succ]
      rw [ih (n / b)]
      congr 1
      rw [Nat.div_div_eq_div_mul, ← pow_succ']

lemma row78_getD (k : ℕ) : row78[k]?.getD 0 = divBase pe_78_0 k % packBase := by
  rw [row78, digits_getD_eq_div_mod packBase pe_78_0 k packBase_one_lt,
    ← divBase_eq]

lemma row79_getD (k : ℕ) : row79[k]?.getD 0 = divBase pe_79_0 k % packBase := by
  rw [row79, digits_getD_eq_div_mod packBase pe_79_0 k packBase_one_lt,
    ← divBase_eq]

/-- The few packed digits needed by the counterexample.  Keeping them as
irreducible atoms prevents proof rewriting from trying to evaluate them, while
kernel computation can still unfold them in the arithmetic witness. -/
@[irreducible] def d78_450 : ℕ := divBase pe_78_0 450 % packBase
@[irreducible] def d78_451 : ℕ := divBase pe_78_0 451 % packBase
@[irreducible] def d78_452 : ℕ := divBase pe_78_0 452 % packBase
@[irreducible] def d78_453 : ℕ := divBase pe_78_0 453 % packBase
@[irreducible] def d79_452 : ℕ := divBase pe_79_0 452 % packBase
@[irreducible] def d79_453 : ℕ := divBase pe_79_0 453 % packBase

lemma row78_450_eq : row78[450]?.getD 0 = d78_450 := by
  rw [row78_getD 450, d78_450]

lemma row78_451_eq : row78[451]?.getD 0 = d78_451 := by
  rw [row78_getD 451, d78_451]

lemma row78_452_eq : row78[452]?.getD 0 = d78_452 := by
  rw [row78_getD 452, d78_452]

lemma row78_453_eq : row78[453]?.getD 0 = d78_453 := by
  rw [row78_getD 453, d78_453]

lemma row79_452_eq : row79[452]?.getD 0 = d79_452 := by
  rw [row79_getD 452, d79_452]

lemma row79_453_eq : row79[453]?.getD 0 = d79_453 := by
  rw [row79_getD 453, d79_453]

lemma row78_digits_lt (a : ℕ) (ha : a ∈ row78) : a < packBase := by
  exact Nat.digits_lt_base packBase_one_lt (by simpa [row78] using ha)

lemma row79_digits_lt (a : ℕ) (ha : a ∈ row79) : a < packBase := by
  exact Nat.digits_lt_base packBase_one_lt (by simpa [row79] using ha)

lemma row78_correct : listPoly row78 = numB 156 := by
  apply numB_eq_of_packed 78 packBase row78 packedEven78_one_lt_base row78_digits_lt
  rw [row78, Nat.ofDigits_digits, pe_78_0_correct]

lemma row79_correct : listPoly row79 = numB 158 := by
  apply numB_eq_of_packed 79 packBase row79 packedEven79_one_lt_base row79_digits_lt
  rw [row79, Nat.ofDigits_digits, pe_79_0_correct]

private noncomputable def A : ℤ[X] := jump 78 * numB 156
private noncomputable def B : ℤ[X] := (1 + X) ^ 158 * (numB 79).comp (X ^ 2)

private lemma row_identity : numB 158 = A + B := by
  exact numB_even_recurrence 78

private lemma geom_coeff (k : ℕ) (hk : 2 ≤ k) :
    A.coeff k = (numB 156).coeff k + (numB 156).coeff (k - 2) := by
  unfold A
  rw [show jump 78 = 1 + X ^ 2 from jump_even_index 39,
    add_mul, one_mul, coeff_add, coeff_X_pow_mul']
  simp [hk]

private lemma witness :
    (d78_453 + d78_451) * d79_452 > (d78_452 + d78_450) * d79_453 := by
  decide +kernel

private lemma numB156_coeff450 : (numB 156).coeff 450 = ((d78_450 : ℕ) : ℤ) := by
  rw [← row78_correct, listPoly_coeff, row78_450_eq]

private lemma numB156_coeff451 : (numB 156).coeff 451 = ((d78_451 : ℕ) : ℤ) := by
  rw [← row78_correct, listPoly_coeff, row78_451_eq]

private lemma numB156_coeff452 : (numB 156).coeff 452 = ((d78_452 : ℕ) : ℤ) := by
  rw [← row78_correct, listPoly_coeff, row78_452_eq]

private lemma numB156_coeff453 : (numB 156).coeff 453 = ((d78_453 : ℕ) : ℤ) := by
  rw [← row78_correct, listPoly_coeff, row78_453_eq]

private lemma numB158_coeff452 : (numB 158).coeff 452 = ((d79_452 : ℕ) : ℤ) := by
  rw [← row79_correct, listPoly_coeff, row79_452_eq]

private lemma numB158_coeff453 : (numB 158).coeff 453 = ((d79_453 : ℕ) : ℤ) := by
  rw [← row79_correct, listPoly_coeff, row79_453_eq]

private lemma A452_eq :
    A.coeff 452 = ((d78_452 : ℕ) : ℤ) + ((d78_450 : ℕ) : ℤ) := by
  rw [geom_coeff 452 (by decide), show 452 - 2 = 450 by omega,
    numB156_coeff452, numB156_coeff450]

private lemma A453_eq :
    A.coeff 453 = ((d78_453 : ℕ) : ℤ) + ((d78_451 : ℕ) : ℤ) := by
  rw [geom_coeff 453 (by decide), show 453 - 2 = 451 by omega,
    numB156_coeff453, numB156_coeff451]

private lemma AB452_eq : (A + B).coeff 452 = ((d79_452 : ℕ) : ℤ) := by
  rw [← row_identity, ← row79_correct, listPoly_coeff, row79_452_eq]

private lemma AB453_eq : (A + B).coeff 453 = ((d79_453 : ℕ) : ℤ) := by
  rw [← row_identity, ← row79_correct, listPoly_coeff, row79_453_eq]

private lemma expanded_witness :
    A.coeff 453 * (A.coeff 452 + B.coeff 452) >
      A.coeff 452 * (A.coeff 453 + B.coeff 453) := by
  have hInt :
      (((d78_453 : ℕ) : ℤ) + ((d78_451 : ℕ) : ℤ)) * ((d79_452 : ℕ) : ℤ) >
      (((d78_452 : ℕ) : ℤ) + ((d78_450 : ℕ) : ℤ)) * ((d79_453 : ℕ) : ℤ) := by
    exact Nat.cast_lt.mpr witness
  rw [← A453_eq, ← A452_eq, ← AB452_eq, ← AB453_eq] at hInt
  exact hInt

/-- Adjacent ratio ordering fails even in the induction range m >= 50.
This refutes a proposed sufficient method, not revised Conjecture 7. -/
theorem recurrence_ratio_rises_at_m79 :
    A.coeff 453 * B.coeff 452 > A.coeff 452 * B.coeff 453 := by
  have hring :
      A.coeff 453 * (A.coeff 452 + B.coeff 452) -
          A.coeff 452 * (A.coeff 453 + B.coeff 453) =
        A.coeff 453 * B.coeff 452 - A.coeff 452 * B.coeff 453 := by
    ring
  have hpos : 0 < A.coeff 453 * (A.coeff 452 + B.coeff 452) -
      A.coeff 452 * (A.coeff 453 + B.coeff 453) := sub_pos.mpr expanded_witness
  rw [hring] at hpos
  exact sub_pos.mp hpos

/-- The actual universal left-half ratio-ordering claim in the induction range
has a counterexample. -/
theorem no_uniform_decreasing_ratio :
    ¬ (∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k → k + 1 ≤ center (2 * m) →
      (jump (m - 1) * numB (2 * (m - 1))).coeff (k + 1) *
          ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff k ≤
      (jump (m - 1) * numB (2 * (m - 1))).coeff k *
          ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff (k + 1)) := by
  intro h
  have hc : 453 ≤ center 158 := by decide +kernel
  have hle : A.coeff 453 * B.coeff 452 ≤ A.coeff 452 * B.coeff 453 :=
    h 79 (by decide) 452 (by decide) hc
  exact (not_le_of_gt recurrence_ratio_rises_at_m79) hle

end Swarm.BBFM7BulkSlope

#print axioms Swarm.BBFM7BulkSlope.no_uniform_decreasing_ratio
