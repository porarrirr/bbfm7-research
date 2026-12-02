import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentityCore

namespace Swarm.BBFM7.AdaptiveScalarCapIdentity
open Finset AdaptiveScalarSoundness AdaptiveDeterministicBudget
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
set_option linter.auxLemma false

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
  norm_num [W, cubic_8_1, cubic_8_2, cubic_8_4, cubic_8_8, cubic_8_16, cubic_8_32]

private theorem qcap_8 : quarticHi 8 = 2*((157176:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_8_1, quartic_8_2, quartic_8_4, quartic_8_8, quartic_8_16, quartic_8_32]

theorem match_8 : CapMatch (8:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [show ((8 : Fin 10) : ℕ) = 8 from rfl, vlo_8]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((8 : Fin 10) : ℕ) = 8 from rfl, vhi_8]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((8 : Fin 10) : ℕ) = 8 from rfl, jcap_8]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((8 : Fin 10) : ℕ) = 8 from rfl, qcap_8]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]


end
end Swarm.BBFM7.AdaptiveScalarCapIdentity
