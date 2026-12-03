import BBFM7Resume1281To1344M1328
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1281To1344Cert1344 : replayBelow finiteCut 8174 5148 16 1328
    p1281To1344State1328.mass p1281To1344State1328.value = true := by
  decide +kernel

theorem p1281To1344Source1344 (han : p2047To2047State1248.Rep 8174 9014 1248 11) (m k : ℕ) (hlo : 1328 < m) (hhi : m ≤ 1344)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  block_sound (p1281To1344Rep1328 han) (by decide) p1281To1344Cert1344 m k hlo hhi hk hcut
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
