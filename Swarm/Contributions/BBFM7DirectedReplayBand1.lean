import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk0
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk1
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk2
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk3
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk4
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk5
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk6
import Swarm.Contributions.BBFM7DirectedReplayBand1Chunk7

namespace Swarm.BBFM7.DirectedScalarReplay

theorem band1_accepted (i : Fin 128) : cellAccepted 1 i.val = true := by
  fin_cases i
  · exact band1_chunk0_accepted ⟨0, by omega⟩
  · exact band1_chunk0_accepted ⟨1, by omega⟩
  · exact band1_chunk0_accepted ⟨2, by omega⟩
  · exact band1_chunk0_accepted ⟨3, by omega⟩
  · exact band1_chunk0_accepted ⟨4, by omega⟩
  · exact band1_chunk0_accepted ⟨5, by omega⟩
  · exact band1_chunk0_accepted ⟨6, by omega⟩
  · exact band1_chunk0_accepted ⟨7, by omega⟩
  · exact band1_chunk0_accepted ⟨8, by omega⟩
  · exact band1_chunk0_accepted ⟨9, by omega⟩
  · exact band1_chunk0_accepted ⟨10, by omega⟩
  · exact band1_chunk0_accepted ⟨11, by omega⟩
  · exact band1_chunk0_accepted ⟨12, by omega⟩
  · exact band1_chunk0_accepted ⟨13, by omega⟩
  · exact band1_chunk0_accepted ⟨14, by omega⟩
  · exact band1_chunk0_accepted ⟨15, by omega⟩
  · exact band1_chunk1_accepted ⟨0, by omega⟩
  · exact band1_chunk1_accepted ⟨1, by omega⟩
  · exact band1_chunk1_accepted ⟨2, by omega⟩
  · exact band1_chunk1_accepted ⟨3, by omega⟩
  · exact band1_chunk1_accepted ⟨4, by omega⟩
  · exact band1_chunk1_accepted ⟨5, by omega⟩
  · exact band1_chunk1_accepted ⟨6, by omega⟩
  · exact band1_chunk1_accepted ⟨7, by omega⟩
  · exact band1_chunk1_accepted ⟨8, by omega⟩
  · exact band1_chunk1_accepted ⟨9, by omega⟩
  · exact band1_chunk1_accepted ⟨10, by omega⟩
  · exact band1_chunk1_accepted ⟨11, by omega⟩
  · exact band1_chunk1_accepted ⟨12, by omega⟩
  · exact band1_chunk1_accepted ⟨13, by omega⟩
  · exact band1_chunk1_accepted ⟨14, by omega⟩
  · exact band1_chunk1_accepted ⟨15, by omega⟩
  · exact band1_chunk2_accepted ⟨0, by omega⟩
  · exact band1_chunk2_accepted ⟨1, by omega⟩
  · exact band1_chunk2_accepted ⟨2, by omega⟩
  · exact band1_chunk2_accepted ⟨3, by omega⟩
  · exact band1_chunk2_accepted ⟨4, by omega⟩
  · exact band1_chunk2_accepted ⟨5, by omega⟩
  · exact band1_chunk2_accepted ⟨6, by omega⟩
  · exact band1_chunk2_accepted ⟨7, by omega⟩
  · exact band1_chunk2_accepted ⟨8, by omega⟩
  · exact band1_chunk2_accepted ⟨9, by omega⟩
  · exact band1_chunk2_accepted ⟨10, by omega⟩
  · exact band1_chunk2_accepted ⟨11, by omega⟩
  · exact band1_chunk2_accepted ⟨12, by omega⟩
  · exact band1_chunk2_accepted ⟨13, by omega⟩
  · exact band1_chunk2_accepted ⟨14, by omega⟩
  · exact band1_chunk2_accepted ⟨15, by omega⟩
  · exact band1_chunk3_accepted ⟨0, by omega⟩
  · exact band1_chunk3_accepted ⟨1, by omega⟩
  · exact band1_chunk3_accepted ⟨2, by omega⟩
  · exact band1_chunk3_accepted ⟨3, by omega⟩
  · exact band1_chunk3_accepted ⟨4, by omega⟩
  · exact band1_chunk3_accepted ⟨5, by omega⟩
  · exact band1_chunk3_accepted ⟨6, by omega⟩
  · exact band1_chunk3_accepted ⟨7, by omega⟩
  · exact band1_chunk3_accepted ⟨8, by omega⟩
  · exact band1_chunk3_accepted ⟨9, by omega⟩
  · exact band1_chunk3_accepted ⟨10, by omega⟩
  · exact band1_chunk3_accepted ⟨11, by omega⟩
  · exact band1_chunk3_accepted ⟨12, by omega⟩
  · exact band1_chunk3_accepted ⟨13, by omega⟩
  · exact band1_chunk3_accepted ⟨14, by omega⟩
  · exact band1_chunk3_accepted ⟨15, by omega⟩
  · exact band1_chunk4_accepted ⟨0, by omega⟩
  · exact band1_chunk4_accepted ⟨1, by omega⟩
  · exact band1_chunk4_accepted ⟨2, by omega⟩
  · exact band1_chunk4_accepted ⟨3, by omega⟩
  · exact band1_chunk4_accepted ⟨4, by omega⟩
  · exact band1_chunk4_accepted ⟨5, by omega⟩
  · exact band1_chunk4_accepted ⟨6, by omega⟩
  · exact band1_chunk4_accepted ⟨7, by omega⟩
  · exact band1_chunk4_accepted ⟨8, by omega⟩
  · exact band1_chunk4_accepted ⟨9, by omega⟩
  · exact band1_chunk4_accepted ⟨10, by omega⟩
  · exact band1_chunk4_accepted ⟨11, by omega⟩
  · exact band1_chunk4_accepted ⟨12, by omega⟩
  · exact band1_chunk4_accepted ⟨13, by omega⟩
  · exact band1_chunk4_accepted ⟨14, by omega⟩
  · exact band1_chunk4_accepted ⟨15, by omega⟩
  · exact band1_chunk5_accepted ⟨0, by omega⟩
  · exact band1_chunk5_accepted ⟨1, by omega⟩
  · exact band1_chunk5_accepted ⟨2, by omega⟩
  · exact band1_chunk5_accepted ⟨3, by omega⟩
  · exact band1_chunk5_accepted ⟨4, by omega⟩
  · exact band1_chunk5_accepted ⟨5, by omega⟩
  · exact band1_chunk5_accepted ⟨6, by omega⟩
  · exact band1_chunk5_accepted ⟨7, by omega⟩
  · exact band1_chunk5_accepted ⟨8, by omega⟩
  · exact band1_chunk5_accepted ⟨9, by omega⟩
  · exact band1_chunk5_accepted ⟨10, by omega⟩
  · exact band1_chunk5_accepted ⟨11, by omega⟩
  · exact band1_chunk5_accepted ⟨12, by omega⟩
  · exact band1_chunk5_accepted ⟨13, by omega⟩
  · exact band1_chunk5_accepted ⟨14, by omega⟩
  · exact band1_chunk5_accepted ⟨15, by omega⟩
  · exact band1_chunk6_accepted ⟨0, by omega⟩
  · exact band1_chunk6_accepted ⟨1, by omega⟩
  · exact band1_chunk6_accepted ⟨2, by omega⟩
  · exact band1_chunk6_accepted ⟨3, by omega⟩
  · exact band1_chunk6_accepted ⟨4, by omega⟩
  · exact band1_chunk6_accepted ⟨5, by omega⟩
  · exact band1_chunk6_accepted ⟨6, by omega⟩
  · exact band1_chunk6_accepted ⟨7, by omega⟩
  · exact band1_chunk6_accepted ⟨8, by omega⟩
  · exact band1_chunk6_accepted ⟨9, by omega⟩
  · exact band1_chunk6_accepted ⟨10, by omega⟩
  · exact band1_chunk6_accepted ⟨11, by omega⟩
  · exact band1_chunk6_accepted ⟨12, by omega⟩
  · exact band1_chunk6_accepted ⟨13, by omega⟩
  · exact band1_chunk6_accepted ⟨14, by omega⟩
  · exact band1_chunk6_accepted ⟨15, by omega⟩
  · exact band1_chunk7_accepted ⟨0, by omega⟩
  · exact band1_chunk7_accepted ⟨1, by omega⟩
  · exact band1_chunk7_accepted ⟨2, by omega⟩
  · exact band1_chunk7_accepted ⟨3, by omega⟩
  · exact band1_chunk7_accepted ⟨4, by omega⟩
  · exact band1_chunk7_accepted ⟨5, by omega⟩
  · exact band1_chunk7_accepted ⟨6, by omega⟩
  · exact band1_chunk7_accepted ⟨7, by omega⟩
  · exact band1_chunk7_accepted ⟨8, by omega⟩
  · exact band1_chunk7_accepted ⟨9, by omega⟩
  · exact band1_chunk7_accepted ⟨10, by omega⟩
  · exact band1_chunk7_accepted ⟨11, by omega⟩
  · exact band1_chunk7_accepted ⟨12, by omega⟩
  · exact band1_chunk7_accepted ⟨13, by omega⟩
  · exact band1_chunk7_accepted ⟨14, by omega⟩
  · exact band1_chunk7_accepted ⟨15, by omega⟩

end Swarm.BBFM7.DirectedScalarReplay
