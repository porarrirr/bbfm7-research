import BBFM7Resume1152To1152M1008
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0


theorem p948To1023FillCert1023 : replayBelow finiteCut 4607 4167 15 1008
      p1152To1152State1008.mass p1152To1152State1008.value = true := by
  decide +kernel
theorem p948To1023FillSource1023 (m k : ℕ) (hlo : 1008 < m) (hhi : m ≤ 1023)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  block_sound p1152To1152Rep1008 (by decide) p948To1023FillCert1023 m k hlo hhi hk hcut
#print axioms p948To1023FillSource1023
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
