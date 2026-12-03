import BBFM7ResumeFill1025To1151M1072
import BBFM7ResumeFill1025To1151M1120
import BBFM7ResumeFill1025To1151M1151
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1025To1151FillSource (m k : ℕ) (hlo : 1025 ≤ m) (hhi : m ≤ 1151)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  by_cases h1072 : m ≤ 1072
  · exact p1025To1151FillSource1072 m k (by omega) h1072 hk hcut
  by_cases h1120 : m ≤ 1120
  · exact p1025To1151FillSource1120 m k (by omega) h1120 hk hcut
  exact p1025To1151FillSource1151 m k (by omega) hhi hk hcut
#print axioms p1025To1151FillSource
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
