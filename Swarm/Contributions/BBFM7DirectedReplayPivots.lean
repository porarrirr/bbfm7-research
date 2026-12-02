import Swarm.Contributions.BBFM7DirectedReplayPivot0
import Swarm.Contributions.BBFM7DirectedReplayPivot1
import Swarm.Contributions.BBFM7DirectedReplayPivot2
import Swarm.Contributions.BBFM7DirectedReplayPivot3
import Swarm.Contributions.BBFM7DirectedReplayPivot4
import Swarm.Contributions.BBFM7DirectedReplayPivot5
import Swarm.Contributions.BBFM7DirectedReplayPivot6
import Swarm.Contributions.BBFM7DirectedReplayPivot7

namespace Swarm.BBFM7.DirectedScalarReplay

/-- Partition the original 128 pivot indices without changing their cells. -/
theorem pivot_accepted (i : Fin 128) (b : Fin 4) : cellAccepted b.val i.val = true := by
  have hi := i.isLt
  by_cases h0 : i.val < 16
  · exact pivotChunk0_accepted ⟨i.val,h0⟩ b
  by_cases h1 : i.val < 32
  · let j : Fin 16 := ⟨i.val-16, by omega⟩
    have he : 16+j.val = i.val := by
      dsimp [j]
      omega
    simpa only [he] using pivotChunk1_accepted j b
  by_cases h2 : i.val < 48
  · let j : Fin 16 := ⟨i.val-32, by omega⟩
    have he : 32+j.val = i.val := by
      dsimp [j]
      omega
    simpa only [he] using pivotChunk2_accepted j b
  by_cases h3 : i.val < 64
  · let j : Fin 16 := ⟨i.val-48, by omega⟩
    have he : 48+j.val = i.val := by
      dsimp [j]
      omega
    simpa only [he] using pivotChunk3_accepted j b
  by_cases h4 : i.val < 80
  · let j : Fin 16 := ⟨i.val-64, by omega⟩
    have he : 64+j.val = i.val := by
      dsimp [j]
      omega
    simpa only [he] using pivotChunk4_accepted j b
  by_cases h5 : i.val < 96
  · let j : Fin 16 := ⟨i.val-80, by omega⟩
    have he : 80+j.val = i.val := by
      dsimp [j]
      omega
    simpa only [he] using pivotChunk5_accepted j b
  by_cases h6 : i.val < 112
  · let j : Fin 16 := ⟨i.val-96, by omega⟩
    have he : 96+j.val = i.val := by
      dsimp [j]
      omega
    simpa only [he] using pivotChunk6_accepted j b
  · let j : Fin 16 := ⟨i.val-112, by omega⟩
    have he : 112+j.val = i.val := by
      dsimp [j]
      omega
    simpa only [he] using pivotChunk7_accepted j b

#print axioms pivot_accepted

end Swarm.BBFM7.DirectedScalarReplay
