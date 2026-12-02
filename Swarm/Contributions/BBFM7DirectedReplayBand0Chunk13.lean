import Swarm.Contributions.BBFM7AdaptiveReplayRows0
import Swarm.Contributions.BBFM7AdaptiveReplayRows1
import Swarm.Contributions.BBFM7AdaptiveReplayRows2
import Swarm.Contributions.BBFM7AdaptiveReplayRows3
import Swarm.Contributions.BBFM7AdaptiveReplayRows4
import Swarm.Contributions.BBFM7AdaptiveReplayRows5
import Swarm.Contributions.BBFM7AdaptiveReplayRows6
import Swarm.Contributions.BBFM7AdaptiveReplayRows7
import Swarm.Contributions.BBFM7AdaptiveReplayRows8
import Swarm.Contributions.BBFM7AdaptiveReplayRows9

namespace Swarm.BBFM7.DirectedScalarReplay
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem adaptive_cell_0_104 : adaptiveAccepted 0 104 = true := by
  apply adaptive_accepted_staged 0 104 adaptiveRows_254_256
    ⟨(135392897956102663511/100000000000000000000), (145401714212257115917/100000000000000000000), (16267064796354039437/25000000000000000000), (211722817148888301069/100000000000000000000), (15527993181842088843/2500000000000000000), (243242398980620513/390625000000000000), (70764750865911530811/12500000000000000000), (831679367640959991239/200000000000000000000), (473148540525282236929/100000000000000000000)⟩
  · exact adaptiveRows_254_256_eq
  · decide +kernel
  · decide +kernel

end Swarm.BBFM7.DirectedScalarReplay
