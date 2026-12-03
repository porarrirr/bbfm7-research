import BBFM7Resume1152To1152M1008
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def p1025To1151FillState1024 : State := next 4607 4167 16 1008 p1152To1152State1008
theorem p1025To1151FillRep1024 : p1025To1151FillState1024.Rep 4607 4167 1024 11 :=
  next_rep p1152To1152Rep1008 (by decide)

theorem p1025To1151FillCert1072 : replayBelow finiteCut 4607 4167 48 1024
      p1025To1151FillState1024.mass p1025To1151FillState1024.value = true := by
  decide +kernel
theorem p1025To1151FillSource1072 (m k : ℕ) (hlo : 1024 < m) (hhi : m ≤ 1072)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  block_sound p1025To1151FillRep1024 (by decide) p1025To1151FillCert1072 m k hlo hhi hk hcut
#print axioms p1025To1151FillSource1072
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
