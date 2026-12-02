import Swarm.Contributions.BBFM7DirectedReplayBand0
import Swarm.Contributions.BBFM7DirectedReplayBand1
import Swarm.Contributions.BBFM7DirectedReplayBand2
import Swarm.Contributions.BBFM7DirectedReplayBand3

namespace Swarm.BBFM7.DirectedScalarReplay

/-- Every selected box is checked, not an externally supplied margin. -/
theorem all_adaptive_cells_accepted (b : ℕ) (hb : b<4)
    (i : Fin (adaptiveSize b)) : adaptiveAccepted b i.val = true := by
  interval_cases b
  · exact adaptive_band0_accepted i
  · exact adaptive_band1_accepted i
  · exact adaptive_band2_accepted i
  · exact adaptive_band3_accepted i

#print axioms all_adaptive_cells_accepted

end Swarm.BBFM7.DirectedScalarReplay
