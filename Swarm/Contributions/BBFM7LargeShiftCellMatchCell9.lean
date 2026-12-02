import Swarm.Contributions.BBFM7LargeShiftCellMatchData

namespace Swarm.BBFM7.LargeShiftCellMatch.Cell9
open AdaptiveDeterministicBudget AdaptivePolarScalar Finset
set_option maxRecDepth 10000

/-! Stage each original rounded dyadic row before checking the aggregate.
No external row equality is assumed. -/
private theorem lo0 : rlo 9 (W 0) = AdaptivePolarScalar.scale 562500 := by
  decide +kernel

private theorem lo1 : rlo 9 (W 1) = AdaptivePolarScalar.scale 253125 := by
  decide +kernel

private theorem lo2 : rlo 9 (W 2) = AdaptivePolarScalar.scale 29777 := by
  decide +kernel

private theorem lo3 : rlo 9 (W 3) = AdaptivePolarScalar.scale 290 := by
  decide +kernel

private theorem lo4 : rlo 9 (W 4) = AdaptivePolarScalar.scale 0 := by
  decide +kernel

private theorem lo5 : rlo 9 (W 5) = AdaptivePolarScalar.scale 0 := by
  decide +kernel

private theorem hi0 : rhi 9 (W 0) = AdaptivePolarScalar.scale 580499 := by
  decide +kernel

private theorem hi1 : rhi 9 (W 1) = AdaptivePolarScalar.scale 276660 := by
  decide +kernel

private theorem hi2 : rhi 9 (W 2) = AdaptivePolarScalar.scale 36341 := by
  decide +kernel

private theorem hi3 : rhi 9 (W 3) = AdaptivePolarScalar.scale 458 := by
  decide +kernel

private theorem hi4 : rhi 9 (W 4) = AdaptivePolarScalar.scale 1 := by
  decide +kernel

private theorem hi5 : rhi 9 (W 5) = AdaptivePolarScalar.scale 1 := by
  decide +kernel

private theorem hi6 : rhi 9 (W 6) = AdaptivePolarScalar.scale 1 := by
  decide +kernel

private theorem J0 : Jhi 9 (W 0) = AdaptivePolarScalar.scale 1862396 := by
  unfold Jhi dlow
  rw [show 2*W 0 = W 1 by norm_num [W]]
  simp only [hi0,hi1]
  decide +kernel

private theorem Q0 : Qhi 9 (W 0) = AdaptivePolarScalar.scale 113702 := by
  unfold Qhi dlow
  simp only [hi0]
  decide +kernel

private theorem J1 : Jhi 9 (W 1) = AdaptivePolarScalar.scale 1862396 := by
  unfold Jhi dlow
  rw [show 2*W 1 = W 2 by norm_num [W]]
  simp only [hi1,hi2]
  decide +kernel

private theorem Q1 : Qhi 9 (W 1) = AdaptivePolarScalar.scale 208926 := by
  unfold Qhi dlow
  simp only [hi1]
  decide +kernel

private theorem J2 : Jhi 9 (W 2) = AdaptivePolarScalar.scale 1154932 := by
  unfold Jhi dlow
  rw [show 2*W 2 = W 3 by norm_num [W]]
  simp only [hi2,hi3]
  decide +kernel

private theorem Q2 : Qhi 9 (W 2) = AdaptivePolarScalar.scale 28520 := by
  unfold Qhi dlow
  simp only [hi2]
  decide +kernel

private theorem J3 : Jhi 9 (W 3) = AdaptivePolarScalar.scale 58650 := by
  unfold Jhi dlow
  rw [show 2*W 3 = W 4 by norm_num [W]]
  simp only [hi3,hi4]
  decide +kernel

private theorem Q3 : Qhi 9 (W 3) = AdaptivePolarScalar.scale 36 := by
  unfold Qhi dlow
  simp only [hi3]
  decide +kernel

private theorem J4 : Jhi 9 (W 4) = AdaptivePolarScalar.scale 2049 := by
  unfold Jhi dlow
  rw [show 2*W 4 = W 5 by norm_num [W]]
  simp only [hi4,hi5]
  decide +kernel

private theorem Q4 : Qhi 9 (W 4) = AdaptivePolarScalar.scale 2 := by
  unfold Qhi dlow
  simp only [hi4]
  decide +kernel

private theorem J5 : Jhi 9 (W 5) = AdaptivePolarScalar.scale 8193 := by
  unfold Jhi dlow
  rw [show 2*W 5 = W 6 by norm_num [W]]
  simp only [hi5,hi6]
  decide +kernel

private theorem Q5 : Qhi 9 (W 5) = AdaptivePolarScalar.scale 2 := by
  unfold Qhi dlow
  simp only [hi5]
  decide +kernel

theorem matched : Matches (9:Fin 10) := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change (AdaptivePolarScalar.data 9).vl ≤ varianceLo 9
    unfold varianceLo
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,lo0,lo1,lo2,lo3,lo4,lo5]
    decide +kernel
  · change varianceHi 9 ≤ (AdaptivePolarScalar.data 9).vu
    unfold varianceHi
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,hi0,hi1,hi2,hi3,hi4,hi5]
    decide +kernel
  · change cubicHi 9 ≤ (AdaptivePolarScalar.data 9).j3
    unfold cubicHi
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,J0,J1,J2,J3,J4,J5]
    decide +kernel
  · change quarticHi 9 ≤ (AdaptivePolarScalar.data 9).q4
    unfold quarticHi
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Q0,Q1,Q2,Q3,Q4,Q5]
    decide +kernel
  · change (AdaptivePolarScalar.data 9).root ≤ rlo 9 (W 0)
    rw [lo0]
    decide +kernel
  · change (AdaptivePolarScalar.data 9).r ≤
      2*((191/192:ℚ)*rlo 9 (W 0)+(11/3:ℚ)*(1-2/2048)*rlo 9 (W 2))
    rw [lo0,lo2]
    decide +kernel

end Swarm.BBFM7.LargeShiftCellMatch.Cell9
