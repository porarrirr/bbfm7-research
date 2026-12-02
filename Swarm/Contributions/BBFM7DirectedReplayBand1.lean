import Swarm.Contributions.BBFM7DirectedScalarReplay

namespace Swarm.BBFM7.DirectedScalarReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Closed exact rational decisions, one per pivot cell. -/
theorem band1_accepted (i : Fin 128) : cellAccepted 1 i.val = true := by
  fin_cases i <;> decide +kernel

end Swarm.BBFM7.DirectedScalarReplay
