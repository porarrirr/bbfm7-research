import BBFM7Resume1152To1152M864
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def p948To1023FillState979 : State := next 4607 4167 115 864 p1152To1152State864
theorem p948To1023FillRep979 : p948To1023FillState979.Rep 4607 4167 979 11 :=
  next_rep p1152To1152Rep864 (by decide)

theorem p948To1023FillCert1008 : replayBelow finiteCut 4607 4167 29 979
      p948To1023FillState979.mass p948To1023FillState979.value = true := by
  decide +kernel
theorem p948To1023FillSource1008 (m k : ℕ) (hlo : 979 < m) (hhi : m ≤ 1008)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  block_sound p948To1023FillRep979 (by decide) p948To1023FillCert1008 m k hlo hhi hk hcut
#print axioms p948To1023FillSource1008
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
