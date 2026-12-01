import Swarm.Contributions.BBFM7AdaptiveScalarData

namespace Swarm.BBFM7.AdaptiveScalar

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem physical0 : PhysicalCert (data 0) (count 0) (normWitness 0) := by
  constructor <;> decide +kernel

theorem scalar0 : ScalarCert (data 0) := by
  constructor <;> decide +kernel

private theorem lo_1 : rlo 0 1 = scaled 972790 := by
  decide +kernel

private theorem hi_1 : rhi 0 1 = scaled 1000000 := by
  decide +kernel

private theorem cubic_1 : cubicRow 0 1 = scaled 2001738 := by
  decide +kernel

private theorem fourth_1 : fourthRow 0 1 = scaled 6951 := by
  decide +kernel

private theorem lo_2 : rlo 0 2 = scaled 0 := by
  decide +kernel

private theorem hi_2 : rhi 0 2 = scaled 13889 := by
  decide +kernel

private theorem cubic_2 : cubicRow 0 2 = scaled 111118 := by
  decide +kernel

private theorem fourth_2 : fourthRow 0 2 = scaled 11 := by
  decide +kernel

private theorem lo_4 : rlo 0 4 = scaled 0 := by
  decide +kernel

private theorem hi_4 : rhi 0 4 = scaled 3 := by
  decide +kernel

private theorem cubic_4 : cubicRow 0 4 = scaled 129 := by
  decide +kernel

private theorem fourth_4 : fourthRow 0 4 = scaled 1 := by
  decide +kernel

private theorem lo_8 : rlo 0 8 = scaled 0 := by
  decide +kernel

private theorem hi_8 : rhi 0 8 = scaled 1 := by
  decide +kernel

private theorem cubic_8 : cubicRow 0 8 = scaled 513 := by
  decide +kernel

private theorem fourth_8 : fourthRow 0 8 = scaled 1 := by
  decide +kernel

private theorem lo_16 : rlo 0 16 = scaled 0 := by
  decide +kernel

private theorem hi_16 : rhi 0 16 = scaled 1 := by
  decide +kernel

private theorem cubic_16 : cubicRow 0 16 = scaled 2049 := by
  decide +kernel

private theorem fourth_16 : fourthRow 0 16 = scaled 1 := by
  decide +kernel

private theorem lo_32 : rlo 0 32 = scaled 0 := by
  decide +kernel

private theorem hi_32 : rhi 0 32 = scaled 1 := by
  decide +kernel

private theorem cubic_32 : cubicRow 0 32 = scaled 8193 := by
  decide +kernel

private theorem fourth_32 : fourthRow 0 32 = scaled 1 := by
  decide +kernel

theorem caps0 : CapsCert 0 := by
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
