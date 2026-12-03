import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot892_899_certificate : rangeBelow finiteCut 891 899 3591 2941 10 = true := by
  decide +kernel
theorem Pilot892_899_source (m k : ℕ) (hlo : 892 ≤ m) (hhi : m ≤ 899)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot892_899_certificate m k (by omega) hhi hk hcut
#print axioms Pilot892_899_source
end Swarm.BBFM7.LazyCarry.BitReplay
