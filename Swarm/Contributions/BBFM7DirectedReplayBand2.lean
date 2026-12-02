import Swarm.Contributions.BBFM7DirectedReplayBand2Chunk0
import Swarm.Contributions.BBFM7DirectedReplayBand2Chunk1
import Swarm.Contributions.BBFM7DirectedReplayBand2Chunk2
import Swarm.Contributions.BBFM7DirectedReplayBand2Chunk3
import Swarm.Contributions.BBFM7DirectedReplayBand2Chunk4
import Swarm.Contributions.BBFM7DirectedReplayBand2Chunk5
import Swarm.Contributions.BBFM7DirectedReplayBand2Chunk6
import Swarm.Contributions.BBFM7DirectedReplayBand2Chunk7
import Swarm.Contributions.BBFM7DirectedReplayBand2Chunk8
import Swarm.Contributions.BBFM7DirectedReplayBand2Chunk9
import Swarm.Contributions.BBFM7DirectedReplayBand2Chunk10
import Swarm.Contributions.BBFM7DirectedReplayBand2Chunk11
import Swarm.Contributions.BBFM7DirectedReplayBand2Chunk12

namespace Swarm.BBFM7.DirectedScalarReplay
theorem adaptive_band2_accepted (i : Fin 61) :
    adaptiveAccepted 2 i.val = true := by
  fin_cases i
  · exact adaptive_cell_2_0
  · exact adaptive_cell_2_1
  · exact adaptive_cell_2_2
  · exact adaptive_cell_2_3
  · exact adaptive_cell_2_4
  · exact adaptive_cell_2_5
  · exact adaptive_cell_2_6
  · exact adaptive_cell_2_7
  · exact adaptive_cell_2_8
  · exact adaptive_cell_2_9
  · exact adaptive_cell_2_10
  · exact adaptive_cell_2_11
  · exact adaptive_cell_2_12
  · exact adaptive_cell_2_13
  · exact adaptive_cell_2_14
  · exact adaptive_cell_2_15
  · exact adaptive_cell_2_16
  · exact adaptive_cell_2_17
  · exact adaptive_cell_2_18
  · exact adaptive_cell_2_19
  · exact adaptive_cell_2_20
  · exact adaptive_cell_2_21
  · exact adaptive_cell_2_22
  · exact adaptive_cell_2_23
  · exact adaptive_cell_2_24
  · exact adaptive_cell_2_25
  · exact adaptive_cell_2_26
  · exact adaptive_cell_2_27
  · exact adaptive_cell_2_28
  · exact adaptive_cell_2_29
  · exact adaptive_cell_2_30
  · exact adaptive_cell_2_31
  · exact adaptive_cell_2_32
  · exact adaptive_cell_2_33
  · exact adaptive_cell_2_34
  · exact adaptive_cell_2_35
  · exact adaptive_cell_2_36
  · exact adaptive_cell_2_37
  · exact adaptive_cell_2_38
  · exact adaptive_cell_2_39
  · exact adaptive_cell_2_40
  · exact adaptive_cell_2_41
  · exact adaptive_cell_2_42
  · exact adaptive_cell_2_43
  · exact adaptive_cell_2_44
  · exact adaptive_cell_2_45
  · exact adaptive_cell_2_46
  · exact adaptive_cell_2_47
  · exact adaptive_cell_2_48
  · exact adaptive_cell_2_49
  · exact adaptive_cell_2_50
  · exact adaptive_cell_2_51
  · exact adaptive_cell_2_52
  · exact adaptive_cell_2_53
  · exact adaptive_cell_2_54
  · exact adaptive_cell_2_55
  · exact adaptive_cell_2_56
  · exact adaptive_cell_2_57
  · exact adaptive_cell_2_58
  · exact adaptive_cell_2_59
  · exact adaptive_cell_2_60

#print axioms adaptive_band2_accepted
end Swarm.BBFM7.DirectedScalarReplay
