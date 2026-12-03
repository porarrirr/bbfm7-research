import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot836_843_certificate : rangeBelow finiteCut 835 843 3366 2683 10 = true := by
  decide +kernel
theorem Pilot836_843_source (m k : ℕ) (hlo : 836 ≤ m) (hhi : m ≤ 843)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot836_843_certificate m k (by omega) hhi hk hcut
#print axioms Pilot836_843_source
end Swarm.BBFM7.LazyCarry.BitReplay
