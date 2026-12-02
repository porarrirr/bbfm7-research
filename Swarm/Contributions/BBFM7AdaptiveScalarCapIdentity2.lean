import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentityCore

namespace Swarm.BBFM7.AdaptiveScalarCapIdentity
open Finset AdaptiveScalarSoundness AdaptiveDeterministicBudget
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
set_option linter.auxLemma false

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
  norm_num [W, cubic_2_1, cubic_2_2, cubic_2_4, cubic_2_8, cubic_2_16, cubic_2_32]

private theorem qcap_2 : quarticHi 2 = 2*((30430:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_2_1, quartic_2_2, quartic_2_4, quartic_2_8, quartic_2_16, quartic_2_32]

theorem match_2 : CapMatch (2:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [show ((2 : Fin 10) : ℕ) = 2 from rfl, vlo_2]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((2 : Fin 10) : ℕ) = 2 from rfl, vhi_2]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((2 : Fin 10) : ℕ) = 2 from rfl, jcap_2]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((2 : Fin 10) : ℕ) = 2 from rfl, qcap_2]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]


end
end Swarm.BBFM7.AdaptiveScalarCapIdentity
