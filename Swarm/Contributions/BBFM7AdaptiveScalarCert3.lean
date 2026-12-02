import Swarm.Contributions.BBFM7AdaptiveScalarData

namespace Swarm.BBFM7.AdaptiveScalar

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem physical3 : PhysicalCert (data 3) (count 3) (normWitness 3) := by
  constructor <;> decide +kernel

theorem scalar3 : ScalarCert (data 3) := by
  constructor <;> decide +kernel

private theorem lo_1 : rlo 3 1 = scaled 766290 := by
  decide +kernel

private theorem hi_1 : rhi 3 1 = scaled 880052 := by
  decide +kernel

private theorem cubic_1 : cubicRow 3 1 = scaled 1554413 := by
  decide +kernel

private theorem fourth_1 : fourthRow 3 1 = scaled 55564 := by
  decide +kernel

private theorem lo_2 : rlo 3 2 = scaled 63377 := by
  decide +kernel

private theorem hi_2 : rhi 3 2 = scaled 141130 := by
  decide +kernel

private theorem cubic_2 : cubicRow 3 2 = scaled 1124905 := by
  decide +kernel

private theorem fourth_2 : fourthRow 3 2 = scaled 11400 := by
  decide +kernel

private theorem lo_4 : rlo 3 4 = scaled 286 := by
  decide +kernel

private theorem hi_4 : rhi 3 4 = scaled 2886 := by
  decide +kernel

private theorem cubic_4 : cubicRow 3 4 = scaled 92387 := by
  decide +kernel

private theorem fourth_4 : fourthRow 3 4 = scaled 38 := by
  decide +kernel

private theorem lo_8 : rlo 3 8 = scaled 0 := by
  decide +kernel

private theorem hi_8 : rhi 3 8 = scaled 2 := by
  decide +kernel

private theorem cubic_8 : cubicRow 3 8 = scaled 513 := by
  decide +kernel

private theorem fourth_8 : fourthRow 3 8 = scaled 1 := by
  decide +kernel

private theorem lo_16 : rlo 3 16 = scaled 0 := by
  decide +kernel

private theorem hi_16 : rhi 3 16 = scaled 1 := by
  decide +kernel

private theorem cubic_16 : cubicRow 3 16 = scaled 2049 := by
  decide +kernel

private theorem fourth_16 : fourthRow 3 16 = scaled 1 := by
  decide +kernel

private theorem lo_32 : rlo 3 32 = scaled 0 := by
  decide +kernel

private theorem hi_32 : rhi 3 32 = scaled 1 := by
  decide +kernel

private theorem cubic_32 : cubicRow 3 32 = scaled 8193 := by
  decide +kernel

private theorem fourth_32 : fourthRow 3 32 = scaled 1 := by
  decide +kernel

theorem caps3 : CapsCert 3 := by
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
