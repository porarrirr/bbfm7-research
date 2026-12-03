import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot908_915_certificate : rangeBelow finiteCut 907 915 3654 3014 10 = true := by
  decide +kernel
theorem Pilot908_915_source (m k : ℕ) (hlo : 908 ≤ m) (hhi : m ≤ 915)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot908_915_certificate m k (by omega) hhi hk hcut
#print axioms Pilot908_915_source
end Swarm.BBFM7.LazyCarry.BitReplay
