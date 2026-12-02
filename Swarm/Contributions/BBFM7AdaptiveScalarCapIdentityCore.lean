import Swarm.Contributions.BBFM7AdaptiveDeterministicSource
import Swarm.Contributions.BBFM7AdaptiveScalarSoundness
import Swarm.Contributions.BBFM7AdaptiveTwoLayerReserve
import Swarm.Contributions.BBFM7AdaptiveBellmanRounding

/-! Same-cell identities, not a comparison between different partitions.
Each original directed row calculation is checked independently. -/
namespace Swarm.BBFM7.AdaptiveScalarCapIdentity
open Finset AdaptiveScalarSoundness AdaptiveDeterministicBudget
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false

structure CapMatch (i : Fin 10) : Prop where
  count : (BellmanExactBreakpoints.baseNum i.val:ℝ)/288=(caps i).n
  vl : (varianceLo i.val:ℝ)=(caps i).vl
  vu : (varianceHi i.val:ℝ)=(caps i).vu
  J : (cubicHi i.val:ℝ)=(caps i).J
  Q : (quarticHi i.val:ℝ)=(caps i).Q
  D : AdaptiveBellmanRounding.D i.val=AdaptiveScalarSoundness.D i
  root : AdaptiveTwoLayerReserve.rootLower i.val=(caps i).root
  child : AdaptiveTwoLayerReserve.childLower i.val=(caps i).child


end
end Swarm.BBFM7.AdaptiveScalarCapIdentity
