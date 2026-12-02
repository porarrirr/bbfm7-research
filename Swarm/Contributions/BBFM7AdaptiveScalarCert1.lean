import Swarm.Contributions.BBFM7AdaptiveScalarData

namespace Swarm.BBFM7.AdaptiveScalar

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem physical1 : PhysicalCert (data 1) (count 1) (normWitness 1) := by
  constructor <;> decide +kernel

theorem scalar1 : ScalarCert (data 1) := by
  constructor <;> decide +kernel

private theorem lo_1 : rlo 1 1 = scaled 940312 := by
  decide +kernel

private theorem hi_1 : rhi 1 1 = scaled 972791 := by
  decide +kernel

private theorem cubic_1 : cubicRow 1 1 = scaled 1895881 := by
  decide +kernel

private theorem fourth_1 : fourthRow 1 1 = scaled 14815 := by
  decide +kernel

private theorem lo_2 : rlo 1 2 = scaled 13861 := by
  decide +kernel

private theorem hi_2 : rhi 1 2 = scaled 31238 := by
  decide +kernel

private theorem cubic_2 : cubicRow 1 2 = scaled 249869 := by
  decide +kernel

private theorem fourth_2 : fourthRow 1 2 = scaled 123 := by
  decide +kernel

private theorem lo_4 : rlo 1 4 = scaled 2 := by
  decide +kernel

private theorem hi_4 : rhi 1 4 = scaled 31 := by
  decide +kernel

private theorem cubic_4 : cubicRow 1 4 = scaled 993 := by
  decide +kernel

private theorem fourth_4 : fourthRow 1 4 = scaled 1 := by
  decide +kernel

private theorem lo_8 : rlo 1 8 = scaled 0 := by
  decide +kernel

private theorem hi_8 : rhi 1 8 = scaled 1 := by
  decide +kernel

private theorem cubic_8 : cubicRow 1 8 = scaled 513 := by
  decide +kernel

private theorem fourth_8 : fourthRow 1 8 = scaled 1 := by
  decide +kernel

private theorem lo_16 : rlo 1 16 = scaled 0 := by
  decide +kernel

private theorem hi_16 : rhi 1 16 = scaled 1 := by
  decide +kernel

private theorem cubic_16 : cubicRow 1 16 = scaled 2049 := by
  decide +kernel

private theorem fourth_16 : fourthRow 1 16 = scaled 1 := by
  decide +kernel

private theorem lo_32 : rlo 1 32 = scaled 0 := by
  decide +kernel

private theorem hi_32 : rhi 1 32 = scaled 1 := by
  decide +kernel

private theorem cubic_32 : cubicRow 1 32 = scaled 8193 := by
  decide +kernel

private theorem fourth_32 : fourthRow 1 32 = scaled 1 := by
  decide +kernel

theorem caps1 : CapsCert 1 := by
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
