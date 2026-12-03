import BBFM7Resume1281To1344M1280
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1281To1344Cert1296 : replayBelow finiteCut 8174 5148 16 1280
    p1281To1344State1280.mass p1281To1344State1280.value = true := by
  decide +kernel

theorem p1281To1344Source1296 (han : p2047To2047State1248.Rep 8174 9014 1248 11) (m k : ℕ) (hlo : 1280 < m) (hhi : m ≤ 1296)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  block_sound (p1281To1344Rep1280 han) (by decide) p1281To1344Cert1296 m k hlo hhi hk hcut
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
