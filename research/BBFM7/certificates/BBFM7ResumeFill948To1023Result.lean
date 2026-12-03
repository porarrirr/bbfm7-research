import BBFM7ResumeFill948To1023M979
import BBFM7ResumeFill948To1023M1008
import BBFM7ResumeFill948To1023M1023
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p948To1023FillSource (m k : ℕ) (hlo : 948 ≤ m) (hhi : m ≤ 1023)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  by_cases h979 : m ≤ 979
  · exact p948To1023FillSource979 m k (by omega) h979 hk hcut
  by_cases h1008 : m ≤ 1008
  · exact p948To1023FillSource1008 m k (by omega) h1008 hk hcut
  exact p948To1023FillSource1023 m k (by omega) hhi hk hcut
#print axioms p948To1023FillSource
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
