import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentityCore

namespace Swarm.BBFM7.AdaptiveScalarCapIdentity
open Finset AdaptiveScalarSoundness AdaptiveDeterministicBudget
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
set_option linter.auxLemma false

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
  norm_num [W, cubic_5_1, cubic_5_2, cubic_5_4, cubic_5_8, cubic_5_16, cubic_5_32]

private theorem qcap_5 : quarticHi 5 = 2*((99941:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_5_1, quartic_5_2, quartic_5_4, quartic_5_8, quartic_5_16, quartic_5_32]

theorem match_5 : CapMatch (5:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [show ((5 : Fin 10) : ℕ) = 5 from rfl, vlo_5]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((5 : Fin 10) : ℕ) = 5 from rfl, vhi_5]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((5 : Fin 10) : ℕ) = 5 from rfl, jcap_5]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((5 : Fin 10) : ℕ) = 5 from rfl, qcap_5]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]


end
end Swarm.BBFM7.AdaptiveScalarCapIdentity
