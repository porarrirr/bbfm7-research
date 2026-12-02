import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentityCore

namespace Swarm.BBFM7.AdaptiveScalarCapIdentity
open Finset AdaptiveScalarSoundness AdaptiveDeterministicBudget
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
set_option linter.auxLemma false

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
  norm_num [W, cubic_0_1, cubic_0_2, cubic_0_4, cubic_0_8, cubic_0_16, cubic_0_32]

private theorem qcap_0 : quarticHi 0 = 2*((6966:ℚ)/1000000+1/10^12) := by
  unfold quarticHi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [W, quartic_0_1, quartic_0_2, quartic_0_4, quartic_0_8, quartic_0_16, quartic_0_32]

theorem match_0 : CapMatch (0:Fin 10) := by
  constructor
  · norm_num [caps,mkCaps,scaled,BellmanExactBreakpoints.baseNum,BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries]
  · rw [show ((0 : Fin 10) : ℕ) = 0 from rfl, vlo_0]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((0 : Fin 10) : ℕ) = 0 from rfl, vhi_0]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((0 : Fin 10) : ℕ) = 0 from rfl, jcap_0]
    norm_num [caps,mkCaps,scaled]
  · rw [show ((0 : Fin 10) : ℕ) = 0 from rfl, qcap_0]
    norm_num [caps,mkCaps,scaled]
  · norm_num [AdaptiveBellmanRounding.D,BellmanExactBreakpoints.witness,BellmanExactBreakpoints.witnesses,D,data,mkCell]
  · norm_num [AdaptiveTwoLayerReserve.rootLower,AdaptiveTwoLayerReserve.rootDigits,caps,mkCaps,scaled]
  · norm_num [AdaptiveTwoLayerReserve.childLower,AdaptiveTwoLayerReserve.childDigits,caps,mkCaps,scaled]


end
end Swarm.BBFM7.AdaptiveScalarCapIdentity
