import Swarm.Contributions.BBFM7CompactPackedState004

namespace Swarm.BBFM7.LazyCarry.CompactPilot
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def value8 : Stream :=
  restore 8 ⟨32, 7, 0x240000019a00000a7a00002f3a0000a51a0001d9a200048fc20009f4620013ad020023b95a003c3d9a005f1c9a008dc38a00c8e8b2011099120164189201c2386402294fae029768ee0309b60e037cb78603ec27a60453d06604afbb6604fd4c1e053b80de056b823e058f801e05aa2dd605bd940605cb338605d36c2605d640b005d36c2605cb338605bd940605aa2dd6058f801e056b823e053b80de04fd4c1e04afbb660453d06603ec27a6037cb7860309b60e029768ee02294fae01c23864016418920110991200c8e8b2008dc38a005f1c9a003c3d9a0023b95a0013ad020009f46200048fc20001d9a20000a51a00002f3a00000a7a0000019a00000024⟩
    [⟨16, 5, 0xa003600b6019602e2046a063a07ea094e0a000a700aa00acc0aa00a700a00094e07ea063a046a02e2019600b60036000a⟩,
     ⟨7, 4, 0x414489142448504⟩,
     ⟨3, 2, 0x92⟩,
     ⟨1, 0, 0x1⟩,
     ⟨1, 0, 0x1⟩,
     ⟨1, 0, 0x1⟩,
     ⟨1, 0, 0x1⟩,
     ⟨1, 0, 0x1⟩]

theorem run4 : replayRun radix 1026 4 4 (mass 4) value4 =
    (mass 8, value8, true) := by
  decide +kernel

theorem advanceMass4 : advance 1 0 4 4 (mass 4) = mass 8 := by
  rw [← replayRun_ms radix 1026 4 4 (mass 4) value4, run4]

theorem advanceValue4 : advance radix (radix^1026) 4 4 value4 = value8 := by
  rw [← replayRun_vs radix 1026 4 4 (mass 4) value4, run4]

theorem segment4 : replay radix 1026 4 4 (mass 4) value4 = true := by
  rw [← replayRun_bool radix 1026 4 4 (mass 4) value4, run4]

end Swarm.BBFM7.LazyCarry.CompactPilot
