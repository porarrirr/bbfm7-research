import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentityCore

namespace Swarm.BBFM7.AdaptiveScalarCapIdentity
open Finset AdaptiveScalarSoundness AdaptiveDeterministicBudget
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
set_option linter.auxLemma false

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
  norm_num [W, cubic_9_1, cubic_9_2, cubic_9_4, cubic_9_8, cubic_9_16, cubic_9_32]

private theorem qcap_9 : quarticHi 9 = 2*((175594:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_9_1, quartic_9_2, quartic_9_4, quartic_9_8, quartic_9_16, quartic_9_32]

theorem match_9 : CapMatch (9:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [show ((9 : Fin 10) : ℕ) = 9 from rfl, vlo_9]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((9 : Fin 10) : ℕ) = 9 from rfl, vhi_9]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((9 : Fin 10) : ℕ) = 9 from rfl, jcap_9]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((9 : Fin 10) : ℕ) = 9 from rfl, qcap_9]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]



end
end Swarm.BBFM7.AdaptiveScalarCapIdentity
