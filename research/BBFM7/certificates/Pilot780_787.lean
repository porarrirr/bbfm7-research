import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot780_787_certificate : rangeBelow finiteCut 779 787 3143 2432 10 = true := by
  decide +kernel
theorem Pilot780_787_source (m k : ℕ) (hlo : 780 ≤ m) (hhi : m ≤ 787)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot780_787_certificate m k (by omega) hhi hk hcut
#print axioms Pilot780_787_source
end Swarm.BBFM7.LazyCarry.BitReplay
