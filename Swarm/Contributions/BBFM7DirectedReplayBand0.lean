import Swarm.Contributions.BBFM7AdaptiveLiteralCover

namespace Swarm.BBFM7.DirectedScalarReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option cbv.maxSteps 2000000

/-- Replay the identical rational evaluator on the coarsened closed boxes. -/
theorem adaptive_band0_accepted (i : Fin 105) :
    adaptiveAccepted 0 i.val = true := by
  fin_cases i <;> first
    | decide_cbv
    | decide +kernel

#print axioms adaptive_band0_accepted

end Swarm.BBFM7.DirectedScalarReplay
