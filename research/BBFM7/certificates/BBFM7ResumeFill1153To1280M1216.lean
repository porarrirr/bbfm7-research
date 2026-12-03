import BBFM7Resume1153To1280M1152
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def p1153To1280FillState1184 : State := next 5119 4817 32 1152 p1153To1280State1152
theorem p1153To1280FillRep1184 : p1153To1280FillState1184.Rep 5119 4817 1184 11 :=
  next_rep p1153To1280Rep1152 (by decide)

theorem p1153To1280FillCert1216 : replayBelow finiteCut 5119 4817 32 1184
      p1153To1280FillState1184.mass p1153To1280FillState1184.value = true := by
  decide +kernel
theorem p1153To1280FillSource1216 (m k : ℕ) (hlo : 1184 < m) (hhi : m ≤ 1216)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  block_sound p1153To1280FillRep1184 (by decide) p1153To1280FillCert1216 m k hlo hhi hk hcut
#print axioms p1153To1280FillSource1216
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
