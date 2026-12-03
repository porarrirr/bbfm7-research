import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot804_811_certificate : rangeBelow finiteCut 803 811 3238 2536 10 = true := by
  decide +kernel
theorem Pilot804_811_source (m k : ℕ) (hlo : 804 ≤ m) (hhi : m ≤ 811)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot804_811_certificate m k (by omega) hhi hk hcut
#print axioms Pilot804_811_source
end Swarm.BBFM7.LazyCarry.BitReplay
