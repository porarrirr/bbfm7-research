import BBFM7Projected1729To1920Data1904

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1729To1920ProjectedCert1920 : replayBelow finiteCut 8174 8312 16 1904
    p1729To1920ProjectedState1904.mass p1729To1920ProjectedState1904.value = true := by
  decide +kernel

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
