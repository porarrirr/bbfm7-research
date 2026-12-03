import BBFM7Resume1153To1280M1248
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0


theorem p1153To1280FillCert1280 : replayBelow finiteCut 5119 4817 32 1248
      p1153To1280State1248.mass p1153To1280State1248.value = true := by
  decide +kernel
theorem p1153To1280FillSource1280 (m k : ℕ) (hlo : 1248 < m) (hhi : m ≤ 1280)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  block_sound p1153To1280Rep1248 (by decide) p1153To1280FillCert1280 m k hlo hhi hk hcut
#print axioms p1153To1280FillSource1280
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
