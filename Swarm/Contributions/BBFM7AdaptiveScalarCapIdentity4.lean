import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentityCore

namespace Swarm.BBFM7.AdaptiveScalarCapIdentity
open Finset AdaptiveScalarSoundness AdaptiveDeterministicBudget
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
set_option linter.auxLemma false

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
  norm_num [W, cubic_4_1, cubic_4_2, cubic_4_4, cubic_4_8, cubic_4_16, cubic_4_32]

private theorem qcap_4 : quarticHi 4 = 2*((85354:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_4_1, quartic_4_2, quartic_4_4, quartic_4_8, quartic_4_16, quartic_4_32]

theorem match_4 : CapMatch (4:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [show ((4 : Fin 10) : ℕ) = 4 from rfl, vlo_4]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((4 : Fin 10) : ℕ) = 4 from rfl, vhi_4]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((4 : Fin 10) : ℕ) = 4 from rfl, jcap_4]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((4 : Fin 10) : ℕ) = 4 from rfl, qcap_4]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]


end
end Swarm.BBFM7.AdaptiveScalarCapIdentity
