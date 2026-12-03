import BBFM7Resume1152To1152M1008
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def p1024To1024FillState1023 : State := next 4607 4167 15 1008 p1152To1152State1008
theorem p1024To1024FillRep1023 : p1024To1024FillState1023.Rep 4607 4167 1023 11 :=
  next_rep p1152To1152Rep1008 (by decide)

theorem p1024To1024FillCert1024 : replayBelow finiteCut 4607 4167 1 1023
      p1024To1024FillState1023.mass p1024To1024FillState1023.value = true := by
  decide +kernel
theorem p1024To1024FillSource1024 (m k : ℕ) (hlo : 1023 < m) (hhi : m ≤ 1024)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  block_sound p1024To1024FillRep1023 (by decide) p1024To1024FillCert1024 m k hlo hhi hk hcut
#print axioms p1024To1024FillSource1024
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
