import BBFM7Resume1152To1152M1008
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def p1025To1151FillState1120 : State := next 4607 4167 112 1008 p1152To1152State1008
theorem p1025To1151FillRep1120 : p1025To1151FillState1120.Rep 4607 4167 1120 11 :=
  next_rep p1152To1152Rep1008 (by decide)

theorem p1025To1151FillCert1151 : replayBelow finiteCut 4607 4167 31 1120
      p1025To1151FillState1120.mass p1025To1151FillState1120.value = true := by
  decide +kernel
theorem p1025To1151FillSource1151 (m k : ℕ) (hlo : 1120 < m) (hhi : m ≤ 1151)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  block_sound p1025To1151FillRep1120 (by decide) p1025To1151FillCert1151 m k hlo hhi hk hcut
#print axioms p1025To1151FillSource1151
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
