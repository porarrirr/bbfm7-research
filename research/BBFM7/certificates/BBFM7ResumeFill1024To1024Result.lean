import BBFM7ResumeFill1024To1024M1024
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1024To1024FillSource (m k : ℕ) (hlo : 1024 ≤ m) (hhi : m ≤ 1024)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  exact p1024To1024FillSource1024 m k (by omega) hhi hk hcut
#print axioms p1024To1024FillSource
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
