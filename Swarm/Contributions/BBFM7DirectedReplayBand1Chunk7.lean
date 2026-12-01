import Swarm.Contributions.BBFM7DirectedScalarReplay

namespace Swarm.BBFM7.DirectedScalarReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem band1_chunk7_accepted (i : Fin 16) : cellAccepted 1 (112+i.val) = true := by
  fin_cases i <;> decide +kernel

end Swarm.BBFM7.DirectedScalarReplay
