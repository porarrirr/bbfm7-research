import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot884_891_certificate : rangeBelow finiteCut 883 891 3555 2901 10 = true := by
  decide +kernel
theorem Pilot884_891_source (m k : ℕ) (hlo : 884 ≤ m) (hhi : m ≤ 891)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot884_891_certificate m k (by omega) hhi hk hcut
#print axioms Pilot884_891_source
end Swarm.BBFM7.LazyCarry.BitReplay
