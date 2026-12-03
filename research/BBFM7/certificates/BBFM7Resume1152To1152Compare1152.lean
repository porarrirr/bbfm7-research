import BBFM7Resume1152To1152M1151
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1152To1152Cert1152 : replayBelow finiteCut 4607 4167 1 1151
    p1152To1152State1151.mass p1152To1152State1151.value = true := by
  decide +kernel

theorem p1152To1152Source1152 (m k : ℕ) (hlo : 1151 < m) (hhi : m ≤ 1152)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  block_sound p1152To1152Rep1151 (by decide) p1152To1152Cert1152 m k hlo hhi hk hcut
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
