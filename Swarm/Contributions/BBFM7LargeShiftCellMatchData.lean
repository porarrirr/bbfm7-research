import Swarm.Contributions.BBFM7AdaptiveDeterministicSource
import Swarm.Contributions.BBFM7AdaptivePolarScalarData

/-! Compatibility of the actual #524 formula and the #529 scalar ledger.
The same index is chosen by the literal Bellman source theorem. -/
namespace Swarm.BBFM7.LargeShiftCellMatch
open AdaptiveDeterministicBudget AdaptivePolarScalar

structure Matches (i : Fin 10) : Prop where
  lo_eq : (AdaptivePolarScalar.data i).lo = BellmanExactBreakpoints.left i.val
  hi_eq : (AdaptivePolarScalar.data i).hi = BellmanExactBreakpoints.right i.val
  witness_eq : (AdaptivePolarScalar.data i).witness = BellmanExactBreakpoints.witness i.val
  vl : (AdaptivePolarScalar.data i).vl ≤ varianceLo i.val
  vu : varianceHi i.val ≤ (AdaptivePolarScalar.data i).vu
  cubic : cubicHi i.val ≤ (AdaptivePolarScalar.data i).j3
  quartic : quarticHi i.val ≤ (AdaptivePolarScalar.data i).q4
  root : (AdaptivePolarScalar.data i).root ≤ rlo i.val (W 0)
  reserve : (AdaptivePolarScalar.data i).r ≤
    2*((191/192:ℚ)*rlo i.val (W 0)+(11/3:ℚ)*(1-2/2048)*rlo i.val (W 2))

end Swarm.BBFM7.LargeShiftCellMatch
