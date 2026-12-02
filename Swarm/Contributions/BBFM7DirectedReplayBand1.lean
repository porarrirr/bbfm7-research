import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk0
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk1
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk2
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk3
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk4
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk5
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk6
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk7
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk8
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk9
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk10
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk11
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk12
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk13
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk14
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk15
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk16

namespace Swarm.BBFM7.DirectedScalarReplay
theorem adaptive_band1_accepted (i : Fin 84) :
    adaptiveAccepted 1 i.val = true := by
  fin_cases i
  · exact adaptive_cell_1_0
  · exact adaptive_cell_1_1
  · exact adaptive_cell_1_2
  · exact adaptive_cell_1_3
  · exact adaptive_cell_1_4
  · exact adaptive_cell_1_5
  · exact adaptive_cell_1_6
  · exact adaptive_cell_1_7
  · exact adaptive_cell_1_8
  · exact adaptive_cell_1_9
  · exact adaptive_cell_1_10
  · exact adaptive_cell_1_11
  · exact adaptive_cell_1_12
  · exact adaptive_cell_1_13
  · exact adaptive_cell_1_14
  · exact adaptive_cell_1_15
  · exact adaptive_cell_1_16
  · exact adaptive_cell_1_17
  · exact adaptive_cell_1_18
  · exact adaptive_cell_1_19
  · exact adaptive_cell_1_20
  · exact adaptive_cell_1_21
  · exact adaptive_cell_1_22
  · exact adaptive_cell_1_23
  · exact adaptive_cell_1_24
  · exact adaptive_cell_1_25
  · exact adaptive_cell_1_26
  · exact adaptive_cell_1_27
  · exact adaptive_cell_1_28
  · exact adaptive_cell_1_29
  · exact adaptive_cell_1_30
  · exact adaptive_cell_1_31
  · exact adaptive_cell_1_32
  · exact adaptive_cell_1_33
  · exact adaptive_cell_1_34
  · exact adaptive_cell_1_35
  · exact adaptive_cell_1_36
  · exact adaptive_cell_1_37
  · exact adaptive_cell_1_38
  · exact adaptive_cell_1_39
  · exact adaptive_cell_1_40
  · exact adaptive_cell_1_41
  · exact adaptive_cell_1_42
  · exact adaptive_cell_1_43
  · exact adaptive_cell_1_44
  · exact adaptive_cell_1_45
  · exact adaptive_cell_1_46
  · exact adaptive_cell_1_47
  · exact adaptive_cell_1_48
  · exact adaptive_cell_1_49
  · exact adaptive_cell_1_50
  · exact adaptive_cell_1_51
  · exact adaptive_cell_1_52
  · exact adaptive_cell_1_53
  · exact adaptive_cell_1_54
  · exact adaptive_cell_1_55
  · exact adaptive_cell_1_56
  · exact adaptive_cell_1_57
  · exact adaptive_cell_1_58
  · exact adaptive_cell_1_59
  · exact adaptive_cell_1_60
  · exact adaptive_cell_1_61
  · exact adaptive_cell_1_62
  · exact adaptive_cell_1_63
  · exact adaptive_cell_1_64
  · exact adaptive_cell_1_65
  · exact adaptive_cell_1_66
  · exact adaptive_cell_1_67
  · exact adaptive_cell_1_68
  · exact adaptive_cell_1_69
  · exact adaptive_cell_1_70
  · exact adaptive_cell_1_71
  · exact adaptive_cell_1_72
  · exact adaptive_cell_1_73
  · exact adaptive_cell_1_74
  · exact adaptive_cell_1_75
  · exact adaptive_cell_1_76
  · exact adaptive_cell_1_77
  · exact adaptive_cell_1_78
  · exact adaptive_cell_1_79
  · exact adaptive_cell_1_80
  · exact adaptive_cell_1_81
  · exact adaptive_cell_1_82
  · exact adaptive_cell_1_83

#print axioms adaptive_band1_accepted
end Swarm.BBFM7.DirectedScalarReplay
