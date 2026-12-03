import BBFM7ResumeFill916To947M947
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p916To947FillSource (m k : ℕ) (hlo : 916 ≤ m) (hhi : m ≤ 947)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  exact p916To947FillSource947 m k (by omega) hhi hk hcut
#print axioms p916To947FillSource
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
