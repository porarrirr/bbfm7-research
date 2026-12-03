import BBFM7Resume1281To1344Compare1296
import BBFM7Resume1281To1344Compare1312
import BBFM7Resume1281To1344Compare1328
import BBFM7Resume1281To1344Compare1344
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem source1281To1344 (han : p2047To2047State1248.Rep 8174 9014 1248 11) (m k : ℕ) (hlo : 1281 ≤ m) (hhi : m ≤ 1344)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  by_cases h1296 : m ≤ 1296
  · exact p1281To1344Source1296 han m k (by omega) h1296 hk hcut
  by_cases h1312 : m ≤ 1312
  · exact p1281To1344Source1312 han m k (by omega) h1312 hk hcut
  by_cases h1328 : m ≤ 1328
  · exact p1281To1344Source1328 han m k (by omega) h1328 hk hcut
  exact p1281To1344Source1344 han m k (by omega) hhi hk hcut

#print axioms source1281To1344
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
