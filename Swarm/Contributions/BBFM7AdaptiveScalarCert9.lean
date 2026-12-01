import Swarm.Contributions.BBFM7AdaptiveScalarData

namespace Swarm.BBFM7.AdaptiveScalar

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem physical9 : PhysicalCert (data 9) (count 9) (normWitness 9) := by
  constructor <;> decide +kernel

theorem scalar9 : ScalarCert (data 9) := by
  constructor <;> decide +kernel

private theorem lo_1 : rlo 9 1 = scaled 562500 := by
  decide +kernel

private theorem hi_1 : rhi 9 1 = scaled 580499 := by
  decide +kernel

private theorem cubic_1 : cubicRow 9 1 = scaled 1862396 := by
  decide +kernel

private theorem fourth_1 : fourthRow 9 1 = scaled 56851 := by
  decide +kernel

private theorem lo_2 : rlo 9 2 = scaled 253125 := by
  decide +kernel

private theorem hi_2 : rhi 9 2 = scaled 276660 := by
  decide +kernel

private theorem cubic_2 : cubicRow 9 2 = scaled 1862396 := by
  decide +kernel

private theorem fourth_2 : fourthRow 9 2 = scaled 104463 := by
  decide +kernel

private theorem lo_4 : rlo 9 4 = scaled 29777 := by
  decide +kernel

private theorem hi_4 : rhi 9 4 = scaled 36341 := by
  decide +kernel

private theorem cubic_4 : cubicRow 9 4 = scaled 1154932 := by
  decide +kernel

private theorem fourth_4 : fourthRow 9 4 = scaled 14260 := by
  decide +kernel

private theorem lo_8 : rlo 9 8 = scaled 290 := by
  decide +kernel

private theorem hi_8 : rhi 9 8 = scaled 458 := by
  decide +kernel

private theorem cubic_8 : cubicRow 9 8 = scaled 58650 := by
  decide +kernel

private theorem fourth_8 : fourthRow 9 8 = scaled 18 := by
  decide +kernel

private theorem lo_16 : rlo 9 16 = scaled 0 := by
  decide +kernel

private theorem hi_16 : rhi 9 16 = scaled 1 := by
  decide +kernel

private theorem cubic_16 : cubicRow 9 16 = scaled 2049 := by
  decide +kernel

private theorem fourth_16 : fourthRow 9 16 = scaled 1 := by
  decide +kernel

private theorem lo_32 : rlo 9 32 = scaled 0 := by
  decide +kernel

private theorem hi_32 : rhi 9 32 = scaled 1 := by
  decide +kernel

private theorem cubic_32 : cubicRow 9 32 = scaled 8193 := by
  decide +kernel

private theorem fourth_32 : fourthRow 9 32 = scaled 1 := by
  decide +kernel

theorem caps9 : CapsCert 9 := by
  constructor
  · exact lo_1.symm
  · exact lo_4.symm
  · simp only [lowerSum, strides, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lo_1, lo_2, lo_4, lo_8, lo_16, lo_32]
    decide +kernel
  · simp only [upperSum, strides, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hi_1, hi_2, hi_4, hi_8, hi_16, hi_32]
    decide +kernel
  · simp only [cubicSum, strides, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cubic_1, cubic_2, cubic_4, cubic_8, cubic_16, cubic_32]
    decide +kernel
  · simp only [quarticSum, strides, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fourth_1, fourth_2, fourth_4, fourth_8, fourth_16, fourth_32]
    decide +kernel

end Swarm.BBFM7.AdaptiveScalar
