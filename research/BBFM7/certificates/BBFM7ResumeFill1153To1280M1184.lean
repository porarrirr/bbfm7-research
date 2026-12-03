import BBFM7Resume1153To1280M1152
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0


theorem p1153To1280FillCert1184 : replayBelow finiteCut 5119 4817 32 1152
      p1153To1280State1152.mass p1153To1280State1152.value = true := by
  decide +kernel
theorem p1153To1280FillSource1184 (m k : ℕ) (hlo : 1152 < m) (hhi : m ≤ 1184)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  block_sound p1153To1280Rep1152 (by decide) p1153To1280FillCert1184 m k hlo hhi hk hcut
#print axioms p1153To1280FillSource1184
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
