import Swarm.Contributions.BBFM7AdaptiveScalarData

namespace Swarm.BBFM7.AdaptiveScalar

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem physical6 : PhysicalCert (data 6) (count 6) (normWitness 6) := by
  constructor <;> decide +kernel

theorem scalar6 : ScalarCert (data 6) := by
  constructor <;> decide +kernel

private theorem lo_1 : rlo 6 1 = scaled 629465 := by
  decide +kernel

private theorem hi_1 : rhi 6 1 = scaled 661879 := by
  decide +kernel

private theorem cubic_1 : cubicRow 6 1 = scaled 1719262 := by
  decide +kernel

private theorem fourth_1 : fourthRow 6 1 = scaled 57664 := by
  decide +kernel

private theorem lo_2 : rlo 6 2 = scaled 200982 := by
  decide +kernel

private theorem hi_2 : rhi 6 2 = scaled 235078 := by
  decide +kernel

private theorem cubic_2 : cubicRow 6 2 = scaled 1719262 := by
  decide +kernel

private theorem fourth_2 : fourthRow 6 2 = scaled 58459 := by
  decide +kernel

private theorem lo_4 : rlo 6 4 = scaled 11925 := by
  decide +kernel

private theorem hi_4 : rhi 6 4 = scaled 17564 := by
  decide +kernel

private theorem cubic_4 : cubicRow 6 4 = scaled 561525 := by
  decide +kernel

private theorem fourth_4 : fourthRow 6 4 = scaled 2583 := by
  decide +kernel

private theorem lo_8 : rlo 6 8 = scaled 33 := by
  decide +kernel

private theorem hi_8 : rhi 6 8 = scaled 82 := by
  decide +kernel

private theorem cubic_8 : cubicRow 6 8 = scaled 10497 := by
  decide +kernel

private theorem fourth_8 : fourthRow 6 8 = scaled 1 := by
  decide +kernel

private theorem lo_16 : rlo 6 16 = scaled 0 := by
  decide +kernel

private theorem hi_16 : rhi 6 16 = scaled 1 := by
  decide +kernel

private theorem cubic_16 : cubicRow 6 16 = scaled 2049 := by
  decide +kernel

private theorem fourth_16 : fourthRow 6 16 = scaled 1 := by
  decide +kernel

private theorem lo_32 : rlo 6 32 = scaled 0 := by
  decide +kernel

private theorem hi_32 : rhi 6 32 = scaled 1 := by
  decide +kernel

private theorem cubic_32 : cubicRow 6 32 = scaled 8193 := by
  decide +kernel

private theorem fourth_32 : fourthRow 6 32 = scaled 1 := by
  decide +kernel

theorem caps6 : CapsCert 6 := by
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
