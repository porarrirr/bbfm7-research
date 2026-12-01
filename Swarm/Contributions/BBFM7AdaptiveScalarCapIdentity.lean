import Swarm.Contributions.BBFM7AdaptiveDeterministicSource
import Swarm.Contributions.BBFM7AdaptiveScalarSoundness
import Swarm.Contributions.BBFM7AdaptiveTwoLayerReserve
import Swarm.Contributions.BBFM7AdaptiveBellmanRounding

/-! Same-cell identities, not a comparison between different partitions.
Each original directed row calculation is checked independently. -/
namespace Swarm.BBFM7.AdaptiveScalarCapIdentity
open Finset AdaptiveScalarSoundness AdaptiveDeterministicBudget
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false

structure CapMatch (i : Fin 10) : Prop where
  count : (BellmanExactBreakpoints.baseNum i.val:ℝ)/288=(caps i).n
  vl : (varianceLo i.val:ℝ)=(caps i).vl
  vu : (varianceHi i.val:ℝ)=(caps i).vu
  J : (cubicHi i.val:ℝ)=(caps i).J
  Q : (quarticHi i.val:ℝ)=(caps i).Q
  D : AdaptiveBellmanRounding.D i.val=AdaptiveScalarSoundness.D i
  root : AdaptiveTwoLayerReserve.rootLower i.val=(caps i).root
  child : AdaptiveTwoLayerReserve.childLower i.val=(caps i).child

private theorem lo_0_1 : rlo 0 1 = (972790:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_0_1 : rhi 0 1 = (1000000:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_0_2 : rlo 0 2 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_0_2 : rhi 0 2 = (13889:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_0_4 : rlo 0 4 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_0_4 : rhi 0 4 = (3:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_0_8 : rlo 0 8 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_0_8 : rhi 0 8 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_0_16 : rlo 0 16 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_0_16 : rhi 0 16 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_0_32 : rlo 0 32 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_0_32 : rhi 0 32 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_0_64 : rlo 0 64 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_0_64 : rhi 0 64 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem cubic_0_1 : Jhi 0 1 = (2001738:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_0_1, hi_0_2]
  first | rfl | decide +kernel

private theorem quartic_0_1 : Qhi 0 1 = (13902:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_0_1]
  first | rfl | decide +kernel

private theorem cubic_0_2 : Jhi 0 2 = (111118:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_0_2, hi_0_4]
  first | rfl | decide +kernel

private theorem quartic_0_2 : Qhi 0 2 = (22:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_0_2]
  first | rfl | decide +kernel

private theorem cubic_0_4 : Jhi 0 4 = (129:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_0_4, hi_0_8]
  first | rfl | decide +kernel

private theorem quartic_0_4 : Qhi 0 4 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_0_4]
  first | rfl | decide +kernel

private theorem cubic_0_8 : Jhi 0 8 = (513:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_0_8, hi_0_16]
  first | rfl | decide +kernel

private theorem quartic_0_8 : Qhi 0 8 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_0_8]
  first | rfl | decide +kernel

private theorem cubic_0_16 : Jhi 0 16 = (2049:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_0_16, hi_0_32]
  first | rfl | decide +kernel

private theorem quartic_0_16 : Qhi 0 16 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_0_16]
  first | rfl | decide +kernel

private theorem cubic_0_32 : Jhi 0 32 = (8193:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_0_32, hi_0_64]
  first | rfl | decide +kernel

private theorem quartic_0_32 : Qhi 0 32 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_0_32]
  first | rfl | decide +kernel

private theorem vlo_0 : varianceLo 0 = (1944630:ℚ)/1000000 := by
  unfold varianceLo
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, lo_0_1, lo_0_2, lo_0_4, lo_0_8, lo_0_16, lo_0_32] <;> decide +kernel

private theorem vhi_0 : varianceHi 0 = (2055693:ℚ)/1000000 := by
  unfold varianceHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, hi_0_1, hi_0_2, hi_0_4, hi_0_8, hi_0_16, hi_0_32] <;> decide +kernel

private theorem jcap_0 : cubicHi 0 = (2123740:ℚ)/1000000+1/10^12 := by
  unfold cubicHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, cubic_0_1, cubic_0_2, cubic_0_4, cubic_0_8, cubic_0_16, cubic_0_32] <;> decide +kernel

private theorem qcap_0 : quarticHi 0 = 2*((6966:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_0_1, quartic_0_2, quartic_0_4, quartic_0_8, quartic_0_16, quartic_0_32] <;> decide +kernel

private theorem match_0 : CapMatch (0:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [vlo_0]
    norm_num [caps,mkCaps,scaled]
  · rw [vhi_0]
    norm_num [caps,mkCaps,scaled]
  · rw [jcap_0]
    norm_num [caps,mkCaps,scaled]
  · rw [qcap_0]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]

private theorem lo_1_1 : rlo 1 1 = (940312:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_1_1 : rhi 1 1 = (972791:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_1_2 : rlo 1 2 = (13861:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_1_2 : rhi 1 2 = (31238:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_1_4 : rlo 1 4 = (2:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_1_4 : rhi 1 4 = (31:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_1_8 : rlo 1 8 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_1_8 : rhi 1 8 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_1_16 : rlo 1 16 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_1_16 : rhi 1 16 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_1_32 : rlo 1 32 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_1_32 : rhi 1 32 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_1_64 : rlo 1 64 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_1_64 : rhi 1 64 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem cubic_1_1 : Jhi 1 1 = (1895881:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_1_1, hi_1_2]
  first | rfl | decide +kernel

private theorem quartic_1_1 : Qhi 1 1 = (29630:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_1_1]
  first | rfl | decide +kernel

private theorem cubic_1_2 : Jhi 1 2 = (249869:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_1_2, hi_1_4]
  first | rfl | decide +kernel

private theorem quartic_1_2 : Qhi 1 2 = (246:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_1_2]
  first | rfl | decide +kernel

private theorem cubic_1_4 : Jhi 1 4 = (993:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_1_4, hi_1_8]
  first | rfl | decide +kernel

private theorem quartic_1_4 : Qhi 1 4 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_1_4]
  first | rfl | decide +kernel

private theorem cubic_1_8 : Jhi 1 8 = (513:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_1_8, hi_1_16]
  first | rfl | decide +kernel

private theorem quartic_1_8 : Qhi 1 8 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_1_8]
  first | rfl | decide +kernel

private theorem cubic_1_16 : Jhi 1 16 = (2049:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_1_16, hi_1_32]
  first | rfl | decide +kernel

private theorem quartic_1_16 : Qhi 1 16 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_1_16]
  first | rfl | decide +kernel

private theorem cubic_1_32 : Jhi 1 32 = (8193:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_1_32, hi_1_64]
  first | rfl | decide +kernel

private theorem quartic_1_32 : Qhi 1 32 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_1_32]
  first | rfl | decide +kernel

private theorem vlo_1 : varianceLo 1 = (1935111:ℚ)/1000000 := by
  unfold varianceLo
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, lo_1_1, lo_1_2, lo_1_4, lo_1_8, lo_1_16, lo_1_32] <;> decide +kernel

private theorem vhi_1 : varianceHi 1 = (2070895:ℚ)/1000000 := by
  unfold varianceHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, hi_1_1, hi_1_2, hi_1_4, hi_1_8, hi_1_16, hi_1_32] <;> decide +kernel

private theorem jcap_1 : cubicHi 1 = (2157498:ℚ)/1000000+1/10^12 := by
  unfold cubicHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, cubic_1_1, cubic_1_2, cubic_1_4, cubic_1_8, cubic_1_16, cubic_1_32] <;> decide +kernel

private theorem qcap_1 : quarticHi 1 = 2*((14942:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_1_1, quartic_1_2, quartic_1_4, quartic_1_8, quartic_1_16, quartic_1_32] <;> decide +kernel

private theorem match_1 : CapMatch (1:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [vlo_1]
    norm_num [caps,mkCaps,scaled]
  · rw [vhi_1]
    norm_num [caps,mkCaps,scaled]
  · rw [jcap_1]
    norm_num [caps,mkCaps,scaled]
  · rw [qcap_1]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]

private theorem lo_2_1 : rlo 2 1 = (880051:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_2_1 : rhi 2 1 = (940313:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_2_2 : rlo 2 2 = (30979:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_2_2 : rhi 2 2 = (65844:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_2_4 : rlo 2 4 = (30:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_2_4 : rhi 2 4 = (288:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_2_8 : rlo 2 8 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_2_8 : rhi 2 8 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_2_16 : rlo 2 16 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_2_16 : rhi 2 16 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_2_32 : rlo 2 32 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_2_32 : rhi 2 32 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_2_64 : rlo 2 64 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_2_64 : rhi 2 64 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem cubic_2_1 : Jhi 2 1 = (1773525:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_2_1, hi_2_2]
  first | rfl | decide +kernel

private theorem quartic_2_1 : Qhi 2 1 = (58560:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_2_1]
  first | rfl | decide +kernel

private theorem cubic_2_2 : Jhi 2 2 = (526296:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_2_2, hi_2_4]
  first | rfl | decide +kernel

private theorem quartic_2_2 : Qhi 2 2 = (2292:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_2_2]
  first | rfl | decide +kernel

private theorem cubic_2_4 : Jhi 2 4 = (9217:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_2_4, hi_2_8]
  first | rfl | decide +kernel

private theorem quartic_2_4 : Qhi 2 4 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_2_4]
  first | rfl | decide +kernel

private theorem cubic_2_8 : Jhi 2 8 = (513:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_2_8, hi_2_16]
  first | rfl | decide +kernel

private theorem quartic_2_8 : Qhi 2 8 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_2_8]
  first | rfl | decide +kernel

private theorem cubic_2_16 : Jhi 2 16 = (2049:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_2_16, hi_2_32]
  first | rfl | decide +kernel

private theorem quartic_2_16 : Qhi 2 16 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_2_16]
  first | rfl | decide +kernel

private theorem cubic_2_32 : Jhi 2 32 = (8193:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_2_32, hi_2_64]
  first | rfl | decide +kernel

private theorem quartic_2_32 : Qhi 2 32 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_2_32]
  first | rfl | decide +kernel

private theorem vlo_2 : varianceLo 2 = (1883277:ℚ)/1000000 := by
  unfold varianceLo
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, lo_2_1, lo_2_2, lo_2_4, lo_2_8, lo_2_16, lo_2_32] <;> decide +kernel

private theorem vhi_2 : varianceHi 2 = (2146419:ℚ)/1000000 := by
  unfold varianceHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, hi_2_1, hi_2_2, hi_2_4, hi_2_8, hi_2_16, hi_2_32] <;> decide +kernel

private theorem jcap_2 : cubicHi 2 = (2319793:ℚ)/1000000+1/10^12 := by
  unfold cubicHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, cubic_2_1, cubic_2_2, cubic_2_4, cubic_2_8, cubic_2_16, cubic_2_32] <;> decide +kernel

private theorem qcap_2 : quarticHi 2 = 2*((30430:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_2_1, quartic_2_2, quartic_2_4, quartic_2_8, quartic_2_16, quartic_2_32] <;> decide +kernel

private theorem match_2 : CapMatch (2:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [vlo_2]
    norm_num [caps,mkCaps,scaled]
  · rw [vhi_2]
    norm_num [caps,mkCaps,scaled]
  · rw [jcap_2]
    norm_num [caps,mkCaps,scaled]
  · rw [qcap_2]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]

private theorem lo_3_1 : rlo 3 1 = (766290:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_3_1 : rhi 3 1 = (880052:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_3_2 : rlo 3 2 = (63377:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_3_2 : rhi 3 2 = (141130:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_3_4 : rlo 3 4 = (286:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_3_4 : rhi 3 4 = (2886:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_3_8 : rlo 3 8 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_3_8 : rhi 3 8 = (2:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_3_16 : rlo 3 16 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_3_16 : rhi 3 16 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_3_32 : rlo 3 32 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_3_32 : rhi 3 32 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_3_64 : rlo 3 64 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_3_64 : rhi 3 64 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem cubic_3_1 : Jhi 3 1 = (1554413:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_3_1, hi_3_2]
  first | rfl | decide +kernel

private theorem quartic_3_1 : Qhi 3 1 = (111128:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_3_1]
  first | rfl | decide +kernel

private theorem cubic_3_2 : Jhi 3 2 = (1124905:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_3_2, hi_3_4]
  first | rfl | decide +kernel

private theorem quartic_3_2 : Qhi 3 2 = (22800:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_3_2]
  first | rfl | decide +kernel

private theorem cubic_3_4 : Jhi 3 4 = (92387:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_3_4, hi_3_8]
  first | rfl | decide +kernel

private theorem quartic_3_4 : Qhi 3 4 = (76:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_3_4]
  first | rfl | decide +kernel

private theorem cubic_3_8 : Jhi 3 8 = (513:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_3_8, hi_3_16]
  first | rfl | decide +kernel

private theorem quartic_3_8 : Qhi 3 8 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_3_8]
  first | rfl | decide +kernel

private theorem cubic_3_16 : Jhi 3 16 = (2049:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_3_16, hi_3_32]
  first | rfl | decide +kernel

private theorem quartic_3_16 : Qhi 3 16 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_3_16]
  first | rfl | decide +kernel

private theorem cubic_3_32 : Jhi 3 32 = (8193:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_3_32, hi_3_64]
  first | rfl | decide +kernel

private theorem quartic_3_32 : Qhi 3 32 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_3_32]
  first | rfl | decide +kernel

private theorem vlo_3 : varianceLo 3 = (1787375:ℚ)/1000000 := by
  unfold varianceLo
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, lo_3_1, lo_3_2, lo_3_4, lo_3_8, lo_3_16, lo_3_32] <;> decide +kernel

private theorem vhi_3 : varianceHi 3 = (2347841:ℚ)/1000000 := by
  unfold varianceHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, hi_3_1, hi_3_2, hi_3_4, hi_3_8, hi_3_16, hi_3_32] <;> decide +kernel

private theorem jcap_3 : cubicHi 3 = (2782460:ℚ)/1000000+1/10^12 := by
  unfold cubicHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, cubic_3_1, cubic_3_2, cubic_3_4, cubic_3_8, cubic_3_16, cubic_3_32] <;> decide +kernel

private theorem qcap_3 : quarticHi 3 = 2*((67005:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_3_1, quartic_3_2, quartic_3_4, quartic_3_8, quartic_3_16, quartic_3_32] <;> decide +kernel

private theorem match_3 : CapMatch (3:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [vlo_3]
    norm_num [caps,mkCaps,scaled]
  · rw [vhi_3]
    norm_num [caps,mkCaps,scaled]
  · rw [jcap_3]
    norm_num [caps,mkCaps,scaled]
  · rw [qcap_3]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]

private theorem lo_4_1 : rlo 4 1 = (700919:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_4_1 : rhi 4 1 = (766291:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_4_2 : rlo 4 2 = (132177:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_4_2 : rhi 4 2 = (186797:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_4_4 : rlo 4 4 = (2876:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_4_4 : rhi 4 4 = (7346:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_4_8 : rlo 4 8 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_4_8 : rhi 4 8 = (11:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_4_16 : rlo 4 16 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_4_16 : rhi 4 16 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_4_32 : rlo 4 32 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_4_32 : rhi 4 32 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_4_64 : rlo 4 64 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_4_64 : rhi 4 64 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem cubic_4_1 : Jhi 4 1 = (1448157:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_4_1, hi_4_2]
  first | rfl | decide +kernel

private theorem quartic_4_1 : Qhi 4 1 = (115252:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_4_1]
  first | rfl | decide +kernel

private theorem cubic_4_2 : Jhi 4 2 = (1448157:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_4_2, hi_4_4]
  first | rfl | decide +kernel

private theorem quartic_4_2 : Qhi 4 2 = (54776:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_4_2]
  first | rfl | decide +kernel

private theorem cubic_4_4 : Jhi 4 4 = (235215:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_4_4, hi_4_8]
  first | rfl | decide +kernel

private theorem quartic_4_4 : Qhi 4 4 = (674:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_4_4]
  first | rfl | decide +kernel

private theorem cubic_4_8 : Jhi 4 8 = (1409:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_4_8, hi_4_16]
  first | rfl | decide +kernel

private theorem quartic_4_8 : Qhi 4 8 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_4_8]
  first | rfl | decide +kernel

private theorem cubic_4_16 : Jhi 4 16 = (2049:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_4_16, hi_4_32]
  first | rfl | decide +kernel

private theorem quartic_4_16 : Qhi 4 16 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_4_16]
  first | rfl | decide +kernel

private theorem cubic_4_32 : Jhi 4 32 = (8193:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_4_32, hi_4_64]
  first | rfl | decide +kernel

private theorem quartic_4_32 : Qhi 4 32 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_4_32]
  first | rfl | decide +kernel

private theorem vlo_4 : varianceLo 4 = (1952324:ℚ)/1000000 := by
  unfold varianceLo
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, lo_4_1, lo_4_2, lo_4_4, lo_4_8, lo_4_16, lo_4_32] <;> decide +kernel

private theorem vhi_4 : varianceHi 4 = (2338811:ℚ)/1000000 := by
  unfold varianceHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, hi_4_1, hi_4_2, hi_4_4, hi_4_8, hi_4_16, hi_4_32] <;> decide +kernel

private theorem jcap_4 : cubicHi 4 = (3143180:ℚ)/1000000+1/10^12 := by
  unfold cubicHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, cubic_4_1, cubic_4_2, cubic_4_4, cubic_4_8, cubic_4_16, cubic_4_32] <;> decide +kernel

private theorem qcap_4 : quarticHi 4 = 2*((85354:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_4_1, quartic_4_2, quartic_4_4, quartic_4_8, quartic_4_16, quartic_4_32] <;> decide +kernel

private theorem match_4 : CapMatch (4:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [vlo_4]
    norm_num [caps,mkCaps,scaled]
  · rw [vhi_4]
    norm_num [caps,mkCaps,scaled]
  · rw [jcap_4]
    norm_num [caps,mkCaps,scaled]
  · rw [qcap_4]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]

private theorem lo_5_1 : rlo 5 1 = (661878:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_5_1 : rhi 5 1 = (700920:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_5_2 : rlo 5 2 = (175524:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_5_2 : rhi 5 2 = (212774:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_5_4 : rlo 5 4 = (7311:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_5_4 : rhi 5 4 = (12001:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_5_8 : rlo 5 8 = (10:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_5_8 : rhi 5 8 = (34:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_5_16 : rlo 5 16 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_5_16 : rhi 5 16 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_5_32 : rlo 5 32 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_5_32 : rhi 5 32 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_5_64 : rlo 5 64 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_5_64 : rhi 5 64 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem cubic_5_1 : Jhi 5 1 = (1597642:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_5_1, hi_5_2]
  first | rfl | decide +kernel

private theorem quartic_5_1 : Qhi 5 1 = (113730:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_5_1]
  first | rfl | decide +kernel

private theorem cubic_5_2 : Jhi 5 2 = (1597642:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_5_2, hi_5_4]
  first | rfl | decide +kernel

private theorem quartic_5_2 : Qhi 5 2 = (84026:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_5_2]
  first | rfl | decide +kernel

private theorem cubic_5_4 : Jhi 5 4 = (383992:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_5_4, hi_5_8]
  first | rfl | decide +kernel

private theorem quartic_5_4 : Qhi 5 4 = (2120:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_5_4]
  first | rfl | decide +kernel

private theorem cubic_5_8 : Jhi 5 8 = (4353:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_5_8, hi_5_16]
  first | rfl | decide +kernel

private theorem quartic_5_8 : Qhi 5 8 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_5_8]
  first | rfl | decide +kernel

private theorem cubic_5_16 : Jhi 5 16 = (2049:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_5_16, hi_5_32]
  first | rfl | decide +kernel

private theorem quartic_5_16 : Qhi 5 16 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_5_16]
  first | rfl | decide +kernel

private theorem cubic_5_32 : Jhi 5 32 = (8193:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_5_32, hi_5_64]
  first | rfl | decide +kernel

private theorem quartic_5_32 : Qhi 5 32 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_5_32]
  first | rfl | decide +kernel

private theorem vlo_5 : varianceLo 5 = (2083053:ℚ)/1000000 := by
  unfold varianceLo
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, lo_5_1, lo_5_2, lo_5_4, lo_5_8, lo_5_16, lo_5_32] <;> decide +kernel

private theorem vhi_5 : varianceHi 5 = (2349585:ℚ)/1000000 := by
  unfold varianceHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, hi_5_1, hi_5_2, hi_5_4, hi_5_8, hi_5_16, hi_5_32] <;> decide +kernel

private theorem jcap_5 : cubicHi 5 = (3593871:ℚ)/1000000+1/10^12 := by
  unfold cubicHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, cubic_5_1, cubic_5_2, cubic_5_4, cubic_5_8, cubic_5_16, cubic_5_32] <;> decide +kernel

private theorem qcap_5 : quarticHi 5 = 2*((99941:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_5_1, quartic_5_2, quartic_5_4, quartic_5_8, quartic_5_16, quartic_5_32] <;> decide +kernel

private theorem match_5 : CapMatch (5:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [vlo_5]
    norm_num [caps,mkCaps,scaled]
  · rw [vhi_5]
    norm_num [caps,mkCaps,scaled]
  · rw [jcap_5]
    norm_num [caps,mkCaps,scaled]
  · rw [qcap_5]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]

private theorem lo_6_1 : rlo 6 1 = (629465:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_6_1 : rhi 6 1 = (661879:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_6_2 : rlo 6 2 = (200982:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_6_2 : rhi 6 2 = (235078:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_6_4 : rlo 6 4 = (11925:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_6_4 : rhi 6 4 = (17564:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_6_8 : rlo 6 8 = (33:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_6_8 : rhi 6 8 = (82:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_6_16 : rlo 6 16 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_6_16 : rhi 6 16 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_6_32 : rlo 6 32 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_6_32 : rhi 6 32 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_6_64 : rlo 6 64 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_6_64 : rhi 6 64 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem cubic_6_1 : Jhi 6 1 = (1719262:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_6_1, hi_6_2]
  first | rfl | decide +kernel

private theorem quartic_6_1 : Qhi 6 1 = (115328:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_6_1]
  first | rfl | decide +kernel

private theorem cubic_6_2 : Jhi 6 2 = (1719262:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_6_2, hi_6_4]
  first | rfl | decide +kernel

private theorem quartic_6_2 : Qhi 6 2 = (116918:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_6_2]
  first | rfl | decide +kernel

private theorem cubic_6_4 : Jhi 6 4 = (561525:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_6_4, hi_6_8]
  first | rfl | decide +kernel

private theorem quartic_6_4 : Qhi 6 4 = (5166:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_6_4]
  first | rfl | decide +kernel

private theorem cubic_6_8 : Jhi 6 8 = (10497:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_6_8, hi_6_16]
  first | rfl | decide +kernel

private theorem quartic_6_8 : Qhi 6 8 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_6_8]
  first | rfl | decide +kernel

private theorem cubic_6_16 : Jhi 6 16 = (2049:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_6_16, hi_6_32]
  first | rfl | decide +kernel

private theorem quartic_6_16 : Qhi 6 16 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_6_16]
  first | rfl | decide +kernel

private theorem cubic_6_32 : Jhi 6 32 = (8193:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_6_32, hi_6_64]
  first | rfl | decide +kernel

private theorem quartic_6_32 : Qhi 6 32 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_6_32]
  first | rfl | decide +kernel

private theorem vlo_6 : varianceLo 6 = (2157197:ℚ)/1000000 := by
  unfold varianceLo
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, lo_6_1, lo_6_2, lo_6_4, lo_6_8, lo_6_16, lo_6_32] <;> decide +kernel

private theorem vhi_6 : varianceHi 6 = (2405991:ℚ)/1000000 := by
  unfold varianceHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, hi_6_1, hi_6_2, hi_6_4, hi_6_8, hi_6_16, hi_6_32] <;> decide +kernel

private theorem jcap_6 : cubicHi 6 = (4020788:ℚ)/1000000+1/10^12 := by
  unfold cubicHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, cubic_6_1, cubic_6_2, cubic_6_4, cubic_6_8, cubic_6_16, cubic_6_32] <;> decide +kernel

private theorem qcap_6 : quarticHi 6 = 2*((118709:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_6_1, quartic_6_2, quartic_6_4, quartic_6_8, quartic_6_16, quartic_6_32] <;> decide +kernel

private theorem match_6 : CapMatch (6:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [vlo_6]
    norm_num [caps,mkCaps,scaled]
  · rw [vhi_6]
    norm_num [caps,mkCaps,scaled]
  · rw [jcap_6]
    norm_num [caps,mkCaps,scaled]
  · rw [qcap_6]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]

private theorem lo_7_1 : rlo 7 1 = (602611:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_7_1 : rhi 7 1 = (629466:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_7_2 : rlo 7 2 = (222007:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_7_2 : rhi 7 2 = (252751:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_7_4 : rlo 7 4 = (17419:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_7_4 : rhi 7 4 = (23718:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_7_8 : rlo 7 8 = (81:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_7_8 : rhi 7 8 = (166:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_7_16 : rlo 7 16 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_7_16 : rhi 7 16 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_7_32 : rlo 7 32 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_7_32 : rhi 7 32 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_7_64 : rlo 7 64 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_7_64 : rhi 7 64 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem cubic_7_1 : Jhi 7 1 = (1797914:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_7_1, hi_7_2]
  first | rfl | decide +kernel

private theorem quartic_7_1 : Qhi 7 1 = (115502:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_7_1]
  first | rfl | decide +kernel

private theorem cubic_7_2 : Jhi 7 2 = (1797914:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_7_2, hi_7_4]
  first | rfl | decide +kernel

private theorem quartic_7_2 : Qhi 7 2 = (150018:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_7_2]
  first | rfl | decide +kernel

private theorem cubic_7_4 : Jhi 7 4 = (757203:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_7_4, hi_7_8]
  first | rfl | decide +kernel

private theorem quartic_7_4 : Qhi 7 4 = (10448:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_7_4]
  first | rfl | decide +kernel

private theorem cubic_7_8 : Jhi 7 8 = (21252:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_7_8, hi_7_16]
  first | rfl | decide +kernel

private theorem quartic_7_8 : Qhi 7 8 = (6:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_7_8]
  first | rfl | decide +kernel

private theorem cubic_7_16 : Jhi 7 16 = (2049:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_7_16, hi_7_32]
  first | rfl | decide +kernel

private theorem quartic_7_16 : Qhi 7 16 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_7_16]
  first | rfl | decide +kernel

private theorem cubic_7_32 : Jhi 7 32 = (8193:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_7_32, hi_7_64]
  first | rfl | decide +kernel

private theorem quartic_7_32 : Qhi 7 32 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_7_32]
  first | rfl | decide +kernel

private theorem vlo_7 : varianceLo 7 = (2232165:ℚ)/1000000 := by
  unfold varianceLo
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, lo_7_1, lo_7_2, lo_7_4, lo_7_8, lo_7_16, lo_7_32] <;> decide +kernel

private theorem vhi_7 : varianceHi 7 = (2462433:ℚ)/1000000 := by
  unfold varianceHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, hi_7_1, hi_7_2, hi_7_4, hi_7_8, hi_7_16, hi_7_32] <;> decide +kernel

private theorem jcap_7 : cubicHi 7 = (4384525:ℚ)/1000000+1/10^12 := by
  unfold cubicHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, cubic_7_1, cubic_7_2, cubic_7_4, cubic_7_8, cubic_7_16, cubic_7_32] <;> decide +kernel

private theorem qcap_7 : quarticHi 7 = 2*((137989:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_7_1, quartic_7_2, quartic_7_4, quartic_7_8, quartic_7_16, quartic_7_32] <;> decide +kernel

private theorem match_7 : CapMatch (7:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [vlo_7]
    norm_num [caps,mkCaps,scaled]
  · rw [vhi_7]
    norm_num [caps,mkCaps,scaled]
  · rw [jcap_7]
    norm_num [caps,mkCaps,scaled]
  · rw [qcap_7]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]

private theorem lo_8_1 : rlo 8 1 = (580498:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_8_1 : rhi 8 1 = (602612:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_8_2 : rlo 8 2 = (239195:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_8_2 : rhi 8 2 = (266409:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_8_4 : rlo 8 4 = (23486:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_8_4 : rhi 8 4 = (30101:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_8_8 : rlo 8 8 = (165:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_8_8 : rhi 8 8 = (292:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_8_16 : rlo 8 16 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_8_16 : rhi 8 16 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_8_32 : rlo 8 32 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_8_32 : rhi 8 32 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_8_64 : rlo 8 64 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_8_64 : rhi 8 64 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem cubic_8_1 : Jhi 8 1 = (1842745:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_8_1, hi_8_2]
  first | rfl | decide +kernel

private theorem quartic_8_1 : Qhi 8 1 = (114834:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_8_1]
  first | rfl | decide +kernel

private theorem cubic_8_2 : Jhi 8 2 = (1842745:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_8_2, hi_8_4]
  first | rfl | decide +kernel

private theorem quartic_8_2 : Qhi 8 2 = (181206:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_8_2]
  first | rfl | decide +kernel

private theorem cubic_8_4 : Jhi 8 4 = (959056:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_8_4, hi_8_8]
  first | rfl | decide +kernel

private theorem quartic_8_4 : Qhi 8 4 = (18294:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_8_4]
  first | rfl | decide +kernel

private theorem cubic_8_8 : Jhi 8 8 = (37387:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_8_8, hi_8_16]
  first | rfl | decide +kernel

private theorem quartic_8_8 : Qhi 8 8 = (14:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_8_8]
  first | rfl | decide +kernel

private theorem cubic_8_16 : Jhi 8 16 = (2049:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_8_16, hi_8_32]
  first | rfl | decide +kernel

private theorem quartic_8_16 : Qhi 8 16 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_8_16]
  first | rfl | decide +kernel

private theorem cubic_8_32 : Jhi 8 32 = (8193:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_8_32, hi_8_64]
  first | rfl | decide +kernel

private theorem quartic_8_32 : Qhi 8 32 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_8_32]
  first | rfl | decide +kernel

private theorem vlo_8 : varianceLo 8 = (2306425:ℚ)/1000000 := by
  unfold varianceLo
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, lo_8_1, lo_8_2, lo_8_4, lo_8_8, lo_8_16, lo_8_32] <;> decide +kernel

private theorem vhi_8 : varianceHi 8 = (2516437:ℚ)/1000000 := by
  unfold varianceHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, hi_8_1, hi_8_2, hi_8_4, hi_8_8, hi_8_16, hi_8_32] <;> decide +kernel

private theorem jcap_8 : cubicHi 8 = (4692175:ℚ)/1000000+1/10^12 := by
  unfold cubicHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, cubic_8_1, cubic_8_2, cubic_8_4, cubic_8_8, cubic_8_16, cubic_8_32] <;> decide +kernel

private theorem qcap_8 : quarticHi 8 = 2*((157176:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_8_1, quartic_8_2, quartic_8_4, quartic_8_8, quartic_8_16, quartic_8_32] <;> decide +kernel

private theorem match_8 : CapMatch (8:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [vlo_8]
    norm_num [caps,mkCaps,scaled]
  · rw [vhi_8]
    norm_num [caps,mkCaps,scaled]
  · rw [jcap_8]
    norm_num [caps,mkCaps,scaled]
  · rw [qcap_8]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]

private theorem lo_9_1 : rlo 9 1 = (562500:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_9_1 : rhi 9 1 = (580499:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_9_2 : rlo 9 2 = (253125:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_9_2 : rhi 9 2 = (276660:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_9_4 : rlo 9 4 = (29777:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_9_4 : rhi 9 4 = (36341:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_9_8 : rlo 9 8 = (290:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_9_8 : rhi 9 8 = (458:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_9_16 : rlo 9 16 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_9_16 : rhi 9 16 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_9_32 : rlo 9 32 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_9_32 : rhi 9 32 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem lo_9_64 : rlo 9 64 = (0:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem hi_9_64 : rhi 9 64 = (1:ℚ)/1000000 := by
  first | rfl | decide +kernel

private theorem cubic_9_1 : Jhi 9 1 = (1862396:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_9_1, hi_9_2]
  first | rfl | decide +kernel

private theorem quartic_9_1 : Qhi 9 1 = (113702:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_9_1]
  first | rfl | decide +kernel

private theorem cubic_9_2 : Jhi 9 2 = (1862396:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_9_2, hi_9_4]
  first | rfl | decide +kernel

private theorem quartic_9_2 : Qhi 9 2 = (208926:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_9_2]
  first | rfl | decide +kernel

private theorem cubic_9_4 : Jhi 9 4 = (1154932:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_9_4, hi_9_8]
  first | rfl | decide +kernel

private theorem quartic_9_4 : Qhi 9 4 = (28520:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_9_4]
  first | rfl | decide +kernel

private theorem cubic_9_8 : Jhi 9 8 = (58650:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_9_8, hi_9_16]
  first | rfl | decide +kernel

private theorem quartic_9_8 : Qhi 9 8 = (36:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_9_8]
  first | rfl | decide +kernel

private theorem cubic_9_16 : Jhi 9 16 = (2049:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_9_16, hi_9_32]
  first | rfl | decide +kernel

private theorem quartic_9_16 : Qhi 9 16 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_9_16]
  first | rfl | decide +kernel

private theorem cubic_9_32 : Jhi 9 32 = (8193:ℚ)/1000000 := by
  unfold Jhi dlow
  rw [hi_9_32, hi_9_64]
  first | rfl | decide +kernel

private theorem quartic_9_32 : Qhi 9 32 = (2:ℚ)/1000000 := by
  unfold Qhi dlow
  rw [hi_9_32]
  first | rfl | decide +kernel

private theorem vlo_9 : varianceLo 9 = (2378334:ℚ)/1000000 := by
  unfold varianceLo
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, lo_9_1, lo_9_2, lo_9_4, lo_9_8, lo_9_16, lo_9_32] <;> decide +kernel

private theorem vhi_9 : varianceHi 9 = (2565791:ℚ)/1000000 := by
  unfold varianceHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, hi_9_1, hi_9_2, hi_9_4, hi_9_8, hi_9_16, hi_9_32] <;> decide +kernel

private theorem jcap_9 : cubicHi 9 = (4948616:ℚ)/1000000+1/10^12 := by
  unfold cubicHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, cubic_9_1, cubic_9_2, cubic_9_4, cubic_9_8, cubic_9_16, cubic_9_32] <;> decide +kernel

private theorem qcap_9 : quarticHi 9 = 2*((175594:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_9_1, quartic_9_2, quartic_9_4, quartic_9_8, quartic_9_16, quartic_9_32] <;> decide +kernel

private theorem match_9 : CapMatch (9:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [vlo_9]
    norm_num [caps,mkCaps,scaled]
  · rw [vhi_9]
    norm_num [caps,mkCaps,scaled]
  · rw [jcap_9]
    norm_num [caps,mkCaps,scaled]
  · rw [qcap_9]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]


theorem cap_match (i : Fin 10) : CapMatch i := by
  fin_cases i
  · exact match_0
  · exact match_1
  · exact match_2
  · exact match_3
  · exact match_4
  · exact match_5
  · exact match_6
  · exact match_7
  · exact match_8
  · exact match_9

end
end Swarm.BBFM7.AdaptiveScalarCapIdentity

#print axioms Swarm.BBFM7.AdaptiveScalarCapIdentity.cap_match
