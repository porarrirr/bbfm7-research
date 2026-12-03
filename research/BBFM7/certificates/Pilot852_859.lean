import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot852_859_certificate : rangeBelow finiteCut 851 859 3428 2754 10 = true := by
  decide +kernel
theorem Pilot852_859_source (m k : ℕ) (hlo : 852 ≤ m) (hhi : m ≤ 859)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot852_859_certificate m k (by omega) hhi hk hcut
#print axioms Pilot852_859_source
end Swarm.BBFM7.LazyCarry.BitReplay
