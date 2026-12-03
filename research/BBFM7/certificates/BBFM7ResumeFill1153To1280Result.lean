import BBFM7ResumeFill1153To1280M1184
import BBFM7ResumeFill1153To1280M1216
import BBFM7ResumeFill1153To1280M1248
import BBFM7ResumeFill1153To1280M1280
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1153To1280FillSource (m k : ℕ) (hlo : 1153 ≤ m) (hhi : m ≤ 1280)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  by_cases h1184 : m ≤ 1184
  · exact p1153To1280FillSource1184 m k (by omega) h1184 hk hcut
  by_cases h1216 : m ≤ 1216
  · exact p1153To1280FillSource1216 m k (by omega) h1216 hk hcut
  by_cases h1248 : m ≤ 1248
  · exact p1153To1280FillSource1248 m k (by omega) h1248 hk hcut
  exact p1153To1280FillSource1280 m k (by omega) hhi hk hcut
#print axioms p1153To1280FillSource
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
