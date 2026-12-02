import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentityCore

namespace Swarm.BBFM7.AdaptiveScalarCapIdentity
open Finset AdaptiveScalarSoundness AdaptiveDeterministicBudget
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
set_option linter.auxLemma false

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
  norm_num [W, cubic_1_1, cubic_1_2, cubic_1_4, cubic_1_8, cubic_1_16, cubic_1_32]

private theorem qcap_1 : quarticHi 1 = 2*((14942:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_1_1, quartic_1_2, quartic_1_4, quartic_1_8, quartic_1_16, quartic_1_32]

theorem match_1 : CapMatch (1:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [show ((1 : Fin 10) : ℕ) = 1 from rfl, vlo_1]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((1 : Fin 10) : ℕ) = 1 from rfl, vhi_1]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((1 : Fin 10) : ℕ) = 1 from rfl, jcap_1]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((1 : Fin 10) : ℕ) = 1 from rfl, qcap_1]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]


end
end Swarm.BBFM7.AdaptiveScalarCapIdentity
