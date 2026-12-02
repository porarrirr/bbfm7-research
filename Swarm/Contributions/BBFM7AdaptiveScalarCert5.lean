import Swarm.Contributions.BBFM7AdaptiveScalarData

namespace Swarm.BBFM7.AdaptiveScalar

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem physical5 : PhysicalCert (data 5) (count 5) (normWitness 5) := by
  constructor <;> decide +kernel

theorem scalar5 : ScalarCert (data 5) := by
  constructor <;> decide +kernel

private theorem lo_1 : rlo 5 1 = scaled 661878 := by
  decide +kernel

private theorem hi_1 : rhi 5 1 = scaled 700920 := by
  decide +kernel

private theorem cubic_1 : cubicRow 5 1 = scaled 1597642 := by
  decide +kernel

private theorem fourth_1 : fourthRow 5 1 = scaled 56865 := by
  decide +kernel

private theorem lo_2 : rlo 5 2 = scaled 175524 := by
  decide +kernel

private theorem hi_2 : rhi 5 2 = scaled 212774 := by
  decide +kernel

private theorem cubic_2 : cubicRow 5 2 = scaled 1597642 := by
  decide +kernel

private theorem fourth_2 : fourthRow 5 2 = scaled 42013 := by
  decide +kernel

private theorem lo_4 : rlo 5 4 = scaled 7311 := by
  decide +kernel

private theorem hi_4 : rhi 5 4 = scaled 12001 := by
  decide +kernel

private theorem cubic_4 : cubicRow 5 4 = scaled 383992 := by
  decide +kernel

private theorem fourth_4 : fourthRow 5 4 = scaled 1060 := by
  decide +kernel

private theorem lo_8 : rlo 5 8 = scaled 10 := by
  decide +kernel

private theorem hi_8 : rhi 5 8 = scaled 34 := by
  decide +kernel

private theorem cubic_8 : cubicRow 5 8 = scaled 4353 := by
  decide +kernel

private theorem fourth_8 : fourthRow 5 8 = scaled 1 := by
  decide +kernel

private theorem lo_16 : rlo 5 16 = scaled 0 := by
  decide +kernel

private theorem hi_16 : rhi 5 16 = scaled 1 := by
  decide +kernel

private theorem cubic_16 : cubicRow 5 16 = scaled 2049 := by
  decide +kernel

private theorem fourth_16 : fourthRow 5 16 = scaled 1 := by
  decide +kernel

private theorem lo_32 : rlo 5 32 = scaled 0 := by
  decide +kernel

private theorem hi_32 : rhi 5 32 = scaled 1 := by
  decide +kernel

private theorem cubic_32 : cubicRow 5 32 = scaled 8193 := by
  decide +kernel

private theorem fourth_32 : fourthRow 5 32 = scaled 1 := by
  decide +kernel

theorem caps5 : CapsCert 5 := by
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
