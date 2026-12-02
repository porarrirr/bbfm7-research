import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentityCore

namespace Swarm.BBFM7.AdaptiveScalarCapIdentity
open Finset AdaptiveScalarSoundness AdaptiveDeterministicBudget
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
set_option linter.auxLemma false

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
  norm_num [W, cubic_7_1, cubic_7_2, cubic_7_4, cubic_7_8, cubic_7_16, cubic_7_32]

private theorem qcap_7 : quarticHi 7 = 2*((137989:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_7_1, quartic_7_2, quartic_7_4, quartic_7_8, quartic_7_16, quartic_7_32]

theorem match_7 : CapMatch (7:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [show ((7 : Fin 10) : ℕ) = 7 from rfl, vlo_7]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((7 : Fin 10) : ℕ) = 7 from rfl, vhi_7]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((7 : Fin 10) : ℕ) = 7 from rfl, jcap_7]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((7 : Fin 10) : ℕ) = 7 from rfl, qcap_7]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]


end
end Swarm.BBFM7.AdaptiveScalarCapIdentity
