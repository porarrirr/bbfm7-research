import Swarm.Contributions.BBFM7AdaptiveScalarData

namespace Swarm.BBFM7.AdaptiveScalar

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem physical4 : PhysicalCert (data 4) (count 4) (normWitness 4) := by
  constructor <;> decide +kernel

theorem scalar4 : ScalarCert (data 4) := by
  constructor <;> decide +kernel

private theorem lo_1 : rlo 4 1 = scaled 700919 := by
  decide +kernel

private theorem hi_1 : rhi 4 1 = scaled 766291 := by
  decide +kernel

private theorem cubic_1 : cubicRow 4 1 = scaled 1448157 := by
  decide +kernel

private theorem fourth_1 : fourthRow 4 1 = scaled 57626 := by
  decide +kernel

private theorem lo_2 : rlo 4 2 = scaled 132177 := by
  decide +kernel

private theorem hi_2 : rhi 4 2 = scaled 186797 := by
  decide +kernel

private theorem cubic_2 : cubicRow 4 2 = scaled 1448157 := by
  decide +kernel

private theorem fourth_2 : fourthRow 4 2 = scaled 27388 := by
  decide +kernel

private theorem lo_4 : rlo 4 4 = scaled 2876 := by
  decide +kernel

private theorem hi_4 : rhi 4 4 = scaled 7346 := by
  decide +kernel

private theorem cubic_4 : cubicRow 4 4 = scaled 235215 := by
  decide +kernel

private theorem fourth_4 : fourthRow 4 4 = scaled 337 := by
  decide +kernel

private theorem lo_8 : rlo 4 8 = scaled 1 := by
  decide +kernel

private theorem hi_8 : rhi 4 8 = scaled 11 := by
  decide +kernel

private theorem cubic_8 : cubicRow 4 8 = scaled 1409 := by
  decide +kernel

private theorem fourth_8 : fourthRow 4 8 = scaled 1 := by
  decide +kernel

private theorem lo_16 : rlo 4 16 = scaled 0 := by
  decide +kernel

private theorem hi_16 : rhi 4 16 = scaled 1 := by
  decide +kernel

private theorem cubic_16 : cubicRow 4 16 = scaled 2049 := by
  decide +kernel

private theorem fourth_16 : fourthRow 4 16 = scaled 1 := by
  decide +kernel

private theorem lo_32 : rlo 4 32 = scaled 0 := by
  decide +kernel

private theorem hi_32 : rhi 4 32 = scaled 1 := by
  decide +kernel

private theorem cubic_32 : cubicRow 4 32 = scaled 8193 := by
  decide +kernel

private theorem fourth_32 : fourthRow 4 32 = scaled 1 := by
  decide +kernel

theorem caps4 : CapsCert 4 := by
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
