import Swarm.Contributions.BBFM7DirectedReplayBand0
import Swarm.Contributions.BBFM7DirectedReplayBand1
import Swarm.Contributions.BBFM7DirectedReplayBand2
import Swarm.Contributions.BBFM7DirectedReplayBand3

namespace Swarm.BBFM7.DirectedScalarReplay

/-- All 512 closed rational margin decisions, not the analytic soundness theorem. -/
theorem all_cells_accepted (b : Fin 4) (i : Fin 128) :
    cellAccepted b.val i.val = true := by
  fin_cases b
  · exact band0_accepted i
  · exact band1_accepted i
  · exact band2_accepted i
  · exact band3_accepted i

#print axioms all_cells_accepted

end Swarm.BBFM7.DirectedScalarReplay
