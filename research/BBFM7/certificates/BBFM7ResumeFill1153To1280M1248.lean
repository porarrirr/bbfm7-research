import BBFM7Resume1153To1280M1152
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def p1153To1280FillState1216 : State := next 5119 4817 64 1152 p1153To1280State1152
theorem p1153To1280FillRep1216 : p1153To1280FillState1216.Rep 5119 4817 1216 11 :=
  next_rep p1153To1280Rep1152 (by decide)

theorem p1153To1280FillCert1248 : replayBelow finiteCut 5119 4817 32 1216
      p1153To1280FillState1216.mass p1153To1280FillState1216.value = true := by
  decide +kernel
theorem p1153To1280FillSource1248 (m k : ℕ) (hlo : 1216 < m) (hhi : m ≤ 1248)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  block_sound p1153To1280FillRep1216 (by decide) p1153To1280FillCert1248 m k hlo hhi hk hcut
#print axioms p1153To1280FillSource1248
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
