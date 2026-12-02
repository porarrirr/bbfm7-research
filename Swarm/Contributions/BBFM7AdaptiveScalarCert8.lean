import Swarm.Contributions.BBFM7AdaptiveScalarData

namespace Swarm.BBFM7.AdaptiveScalar

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem physical8 : PhysicalCert (data 8) (count 8) (normWitness 8) := by
  constructor <;> decide +kernel

theorem scalar8 : ScalarCert (data 8) := by
  constructor <;> decide +kernel

private theorem lo_1 : rlo 8 1 = scaled 580498 := by
  decide +kernel

private theorem hi_1 : rhi 8 1 = scaled 602612 := by
  decide +kernel

private theorem cubic_1 : cubicRow 8 1 = scaled 1842745 := by
  decide +kernel

private theorem fourth_1 : fourthRow 8 1 = scaled 57417 := by
  decide +kernel

private theorem lo_2 : rlo 8 2 = scaled 239195 := by
  decide +kernel

private theorem hi_2 : rhi 8 2 = scaled 266409 := by
  decide +kernel

private theorem cubic_2 : cubicRow 8 2 = scaled 1842745 := by
  decide +kernel

private theorem fourth_2 : fourthRow 8 2 = scaled 90603 := by
  decide +kernel

private theorem lo_4 : rlo 8 4 = scaled 23486 := by
  decide +kernel

private theorem hi_4 : rhi 8 4 = scaled 30101 := by
  decide +kernel

private theorem cubic_4 : cubicRow 8 4 = scaled 959056 := by
  decide +kernel

private theorem fourth_4 : fourthRow 8 4 = scaled 9147 := by
  decide +kernel

private theorem lo_8 : rlo 8 8 = scaled 165 := by
  decide +kernel

private theorem hi_8 : rhi 8 8 = scaled 292 := by
  decide +kernel

private theorem cubic_8 : cubicRow 8 8 = scaled 37387 := by
  decide +kernel

private theorem fourth_8 : fourthRow 8 8 = scaled 7 := by
  decide +kernel

private theorem lo_16 : rlo 8 16 = scaled 0 := by
  decide +kernel

private theorem hi_16 : rhi 8 16 = scaled 1 := by
  decide +kernel

private theorem cubic_16 : cubicRow 8 16 = scaled 2049 := by
  decide +kernel

private theorem fourth_16 : fourthRow 8 16 = scaled 1 := by
  decide +kernel

private theorem lo_32 : rlo 8 32 = scaled 0 := by
  decide +kernel

private theorem hi_32 : rhi 8 32 = scaled 1 := by
  decide +kernel

private theorem cubic_32 : cubicRow 8 32 = scaled 8193 := by
  decide +kernel

private theorem fourth_32 : fourthRow 8 32 = scaled 1 := by
  decide +kernel

theorem caps8 : CapsCert 8 := by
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
