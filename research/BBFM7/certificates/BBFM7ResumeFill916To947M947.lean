import BBFM7Resume1152To1152M864
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def p916To947FillState915 : State := next 4607 4167 51 864 p1152To1152State864
theorem p916To947FillRep915 : p916To947FillState915.Rep 4607 4167 915 11 :=
  next_rep p1152To1152Rep864 (by decide)

theorem p916To947FillCert947 : replayBelow finiteCut 4607 4167 32 915
      p916To947FillState915.mass p916To947FillState915.value = true := by
  decide +kernel
theorem p916To947FillSource947 (m k : ℕ) (hlo : 915 < m) (hhi : m ≤ 947)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  block_sound p916To947FillRep915 (by decide) p916To947FillCert947 m k hlo hhi hk hcut
#print axioms p916To947FillSource947
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
