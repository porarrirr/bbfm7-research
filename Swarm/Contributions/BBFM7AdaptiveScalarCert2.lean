import Swarm.Contributions.BBFM7AdaptiveScalarData

namespace Swarm.BBFM7.AdaptiveScalar

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem physical2 : PhysicalCert (data 2) (count 2) (normWitness 2) := by
  constructor <;> decide +kernel

theorem scalar2 : ScalarCert (data 2) := by
  constructor <;> decide +kernel

private theorem lo_1 : rlo 2 1 = scaled 880051 := by
  decide +kernel

private theorem hi_1 : rhi 2 1 = scaled 940313 := by
  decide +kernel

private theorem cubic_1 : cubicRow 2 1 = scaled 1773525 := by
  decide +kernel

private theorem fourth_1 : fourthRow 2 1 = scaled 29280 := by
  decide +kernel

private theorem lo_2 : rlo 2 2 = scaled 30979 := by
  decide +kernel

private theorem hi_2 : rhi 2 2 = scaled 65844 := by
  decide +kernel

private theorem cubic_2 : cubicRow 2 2 = scaled 526296 := by
  decide +kernel

private theorem fourth_2 : fourthRow 2 2 = scaled 1146 := by
  decide +kernel

private theorem lo_4 : rlo 2 4 = scaled 30 := by
  decide +kernel

private theorem hi_4 : rhi 2 4 = scaled 288 := by
  decide +kernel

private theorem cubic_4 : cubicRow 2 4 = scaled 9217 := by
  decide +kernel

private theorem fourth_4 : fourthRow 2 4 = scaled 1 := by
  decide +kernel

private theorem lo_8 : rlo 2 8 = scaled 0 := by
  decide +kernel

private theorem hi_8 : rhi 2 8 = scaled 1 := by
  decide +kernel

private theorem cubic_8 : cubicRow 2 8 = scaled 513 := by
  decide +kernel

private theorem fourth_8 : fourthRow 2 8 = scaled 1 := by
  decide +kernel

private theorem lo_16 : rlo 2 16 = scaled 0 := by
  decide +kernel

private theorem hi_16 : rhi 2 16 = scaled 1 := by
  decide +kernel

private theorem cubic_16 : cubicRow 2 16 = scaled 2049 := by
  decide +kernel

private theorem fourth_16 : fourthRow 2 16 = scaled 1 := by
  decide +kernel

private theorem lo_32 : rlo 2 32 = scaled 0 := by
  decide +kernel

private theorem hi_32 : rhi 2 32 = scaled 1 := by
  decide +kernel

private theorem cubic_32 : cubicRow 2 32 = scaled 8193 := by
  decide +kernel

private theorem fourth_32 : fourthRow 2 32 = scaled 1 := by
  decide +kernel

theorem caps2 : CapsCert 2 := by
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
