import Swarm.Contributions.BBFM7CentralWitnessData

namespace Swarm.BBFM7.CentralSharedReplay

open CentralWitnessData

/-- The arrays used by replay are the ordered concatenation of the witness
chunks. Geometry uses a checked index to read only the relevant chunk. -/
def joinWitnessChunks : List (ℕ × Array Witness) → Array Witness
  | [] => #[]
  | (_, part) :: rest => part ++ joinWitnessChunks rest

def lookupWitnessChunks : List (ℕ × Array Witness) → ℕ → Option Witness
  | [], _ => none
  | (size, part) :: rest, i =>
    if i < size then part[i]? else lookupWitnessChunks rest (i - size)

theorem lookupWitnessChunks_eq (chunks : List (ℕ × Array Witness))
    (checked : chunks.all (fun chunk => decide (chunk.2.size = chunk.1)) = true)
    (i : ℕ) : lookupWitnessChunks chunks i = (joinWitnessChunks chunks)[i]? := by
  induction chunks generalizing i with
  | nil => simp [lookupWitnessChunks, joinWitnessChunks]
  | cons chunk rest ih =>
    rcases chunk with ⟨size, part⟩
    obtain ⟨hsize, hrest⟩ := Bool.and_eq_true_iff.mp checked
    have hs : part.size = size := of_decide_eq_true hsize
    rw [lookupWitnessChunks, joinWitnessChunks, Array.getElem?_append, hs]
    by_cases h : i < size
    · simp only [h, ↓reduceIte]
    · simpa only [h, ↓reduceIte] using ih hrest (i - size)

#print axioms lookupWitnessChunks_eq

end Swarm.BBFM7.CentralSharedReplay
