import Swarm.Contributions.BBFM7AdaptiveScalarData

namespace Swarm.BBFM7.AdaptiveScalar

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem physical7 : PhysicalCert (data 7) (count 7) (normWitness 7) := by
  constructor <;> decide +kernel

theorem scalar7 : ScalarCert (data 7) := by
  constructor <;> decide +kernel

private theorem lo_1 : rlo 7 1 = scaled 602611 := by
  decide +kernel

private theorem hi_1 : rhi 7 1 = scaled 629466 := by
  decide +kernel

private theorem cubic_1 : cubicRow 7 1 = scaled 1797914 := by
  decide +kernel

private theorem fourth_1 : fourthRow 7 1 = scaled 57751 := by
  decide +kernel

private theorem lo_2 : rlo 7 2 = scaled 222007 := by
  decide +kernel

private theorem hi_2 : rhi 7 2 = scaled 252751 := by
  decide +kernel

private theorem cubic_2 : cubicRow 7 2 = scaled 1797914 := by
  decide +kernel

private theorem fourth_2 : fourthRow 7 2 = scaled 75009 := by
  decide +kernel

private theorem lo_4 : rlo 7 4 = scaled 17419 := by
  decide +kernel

private theorem hi_4 : rhi 7 4 = scaled 23718 := by
  decide +kernel

private theorem cubic_4 : cubicRow 7 4 = scaled 757203 := by
  decide +kernel

private theorem fourth_4 : fourthRow 7 4 = scaled 5224 := by
  decide +kernel

private theorem lo_8 : rlo 7 8 = scaled 81 := by
  decide +kernel

private theorem hi_8 : rhi 7 8 = scaled 166 := by
  decide +kernel

private theorem cubic_8 : cubicRow 7 8 = scaled 21252 := by
  decide +kernel

private theorem fourth_8 : fourthRow 7 8 = scaled 3 := by
  decide +kernel

private theorem lo_16 : rlo 7 16 = scaled 0 := by
  decide +kernel

private theorem hi_16 : rhi 7 16 = scaled 1 := by
  decide +kernel

private theorem cubic_16 : cubicRow 7 16 = scaled 2049 := by
  decide +kernel

private theorem fourth_16 : fourthRow 7 16 = scaled 1 := by
  decide +kernel

private theorem lo_32 : rlo 7 32 = scaled 0 := by
  decide +kernel

private theorem hi_32 : rhi 7 32 = scaled 1 := by
  decide +kernel

private theorem cubic_32 : cubicRow 7 32 = scaled 8193 := by
  decide +kernel

private theorem fourth_32 : fourthRow 7 32 = scaled 1 := by
  decide +kernel

theorem caps7 : CapsCert 7 := by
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
