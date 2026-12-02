import Swarm.Contributions.BBFM7CompactPackedPilot

namespace Swarm.BBFM7.LazyCarry.CompactPilot
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def value4 : Stream :=
  restore 4 ⟨16, 5, 0xa003600b6019602e2046a063a07ea094e0a000a700aa00acc0aa00a700a00094e07ea063a046a02e2019600b60036000a⟩
    [⟨7, 4, 0x414489142448504⟩,
     ⟨3, 2, 0x92⟩,
     ⟨1, 0, 0x1⟩,
     ⟨1, 0, 0x1⟩,
     ⟨1, 0, 0x1⟩,
     ⟨1, 0, 0x1⟩,
     ⟨1, 0, 0x1⟩,
     ⟨1, 0, 0x1⟩]

theorem run0 : replayRun radix 1026 4 0 (mass 0) value0 =
    (mass 4, value4, true) := by
  decide +kernel

theorem advanceMass0 : advance 1 0 4 0 (mass 0) = mass 4 := by
  rw [← replayRun_ms radix 1026 4 0 (mass 0) value0, run0]

theorem advanceValue0 : advance radix (radix^1026) 4 0 value0 = value4 := by
  rw [← replayRun_vs radix 1026 4 0 (mass 0) value0, run0]

theorem segment0 : replay radix 1026 4 0 (mass 0) value0 = true := by
  rw [← replayRun_bool radix 1026 4 0 (mass 0) value0, run0]

end Swarm.BBFM7.LazyCarry.CompactPilot
