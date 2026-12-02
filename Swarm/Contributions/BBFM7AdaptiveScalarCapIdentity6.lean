import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentityCore

namespace Swarm.BBFM7.AdaptiveScalarCapIdentity
open Finset AdaptiveScalarSoundness AdaptiveDeterministicBudget
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
set_option linter.auxLemma false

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
  norm_num [W, cubic_6_1, cubic_6_2, cubic_6_4, cubic_6_8, cubic_6_16, cubic_6_32]

private theorem qcap_6 : quarticHi 6 = 2*((118709:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_6_1, quartic_6_2, quartic_6_4, quartic_6_8, quartic_6_16, quartic_6_32]

theorem match_6 : CapMatch (6:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [show ((6 : Fin 10) : ℕ) = 6 from rfl, vlo_6]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((6 : Fin 10) : ℕ) = 6 from rfl, vhi_6]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((6 : Fin 10) : ℕ) = 6 from rfl, jcap_6]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((6 : Fin 10) : ℕ) = 6 from rfl, qcap_6]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]


end
end Swarm.BBFM7.AdaptiveScalarCapIdentity
