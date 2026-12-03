import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot788_795_certificate : rangeBelow finiteCut 787 795 3174 2464 10 = true := by
  decide +kernel
theorem Pilot788_795_source (m k : ℕ) (hlo : 788 ≤ m) (hhi : m ≤ 795)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot788_795_certificate m k (by omega) hhi hk hcut
#print axioms Pilot788_795_source
end Swarm.BBFM7.LazyCarry.BitReplay
