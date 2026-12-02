import Swarm.Contributions.BBFM7DirectedReplayBand3Chunk0
import Swarm.Contributions.BBFM7DirectedReplayBand3Chunk1
import Swarm.Contributions.BBFM7DirectedReplayBand3Chunk2
import Swarm.Contributions.BBFM7DirectedReplayBand3Chunk3
import Swarm.Contributions.BBFM7DirectedReplayBand3Chunk4
import Swarm.Contributions.BBFM7DirectedReplayBand3Chunk5
import Swarm.Contributions.BBFM7DirectedReplayBand3Chunk6
import Swarm.Contributions.BBFM7DirectedReplayBand3Chunk7
import Swarm.Contributions.BBFM7DirectedReplayBand3Chunk8
import Swarm.Contributions.BBFM7DirectedReplayBand3Chunk9
import Swarm.Contributions.BBFM7DirectedReplayBand3Chunk10

namespace Swarm.BBFM7.DirectedScalarReplay
theorem adaptive_band3_accepted (i : Fin 55) :
    adaptiveAccepted 3 i.val = true := by
  fin_cases i
  · exact adaptive_cell_3_0
  · exact adaptive_cell_3_1
  · exact adaptive_cell_3_2
  · exact adaptive_cell_3_3
  · exact adaptive_cell_3_4
  · exact adaptive_cell_3_5
  · exact adaptive_cell_3_6
  · exact adaptive_cell_3_7
  · exact adaptive_cell_3_8
  · exact adaptive_cell_3_9
  · exact adaptive_cell_3_10
  · exact adaptive_cell_3_11
  · exact adaptive_cell_3_12
  · exact adaptive_cell_3_13
  · exact adaptive_cell_3_14
  · exact adaptive_cell_3_15
  · exact adaptive_cell_3_16
  · exact adaptive_cell_3_17
  · exact adaptive_cell_3_18
  · exact adaptive_cell_3_19
  · exact adaptive_cell_3_20
  · exact adaptive_cell_3_21
  · exact adaptive_cell_3_22
  · exact adaptive_cell_3_23
  · exact adaptive_cell_3_24
  · exact adaptive_cell_3_25
  · exact adaptive_cell_3_26
  · exact adaptive_cell_3_27
  · exact adaptive_cell_3_28
  · exact adaptive_cell_3_29
  · exact adaptive_cell_3_30
  · exact adaptive_cell_3_31
  · exact adaptive_cell_3_32
  · exact adaptive_cell_3_33
  · exact adaptive_cell_3_34
  · exact adaptive_cell_3_35
  · exact adaptive_cell_3_36
  · exact adaptive_cell_3_37
  · exact adaptive_cell_3_38
  · exact adaptive_cell_3_39
  · exact adaptive_cell_3_40
  · exact adaptive_cell_3_41
  · exact adaptive_cell_3_42
  · exact adaptive_cell_3_43
  · exact adaptive_cell_3_44
  · exact adaptive_cell_3_45
  · exact adaptive_cell_3_46
  · exact adaptive_cell_3_47
  · exact adaptive_cell_3_48
  · exact adaptive_cell_3_49
  · exact adaptive_cell_3_50
  · exact adaptive_cell_3_51
  · exact adaptive_cell_3_52
  · exact adaptive_cell_3_53
  · exact adaptive_cell_3_54

#print axioms adaptive_band3_accepted
end Swarm.BBFM7.DirectedScalarReplay
