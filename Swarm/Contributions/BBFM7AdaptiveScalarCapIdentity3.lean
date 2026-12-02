import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentityCore

namespace Swarm.BBFM7.AdaptiveScalarCapIdentity
open Finset AdaptiveScalarSoundness AdaptiveDeterministicBudget
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
set_option linter.auxLemma false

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
  norm_num [W, cubic_3_1, cubic_3_2, cubic_3_4, cubic_3_8, cubic_3_16, cubic_3_32]

private theorem qcap_3 : quarticHi 3 = 2*((67005:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_3_1, quartic_3_2, quartic_3_4, quartic_3_8, quartic_3_16, quartic_3_32]

theorem match_3 : CapMatch (3:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [show ((3 : Fin 10) : ℕ) = 3 from rfl, vlo_3]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((3 : Fin 10) : ℕ) = 3 from rfl, vhi_3]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((3 : Fin 10) : ℕ) = 3 from rfl, jcap_3]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((3 : Fin 10) : ℕ) = 3 from rfl, qcap_3]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]


end
end Swarm.BBFM7.AdaptiveScalarCapIdentity
