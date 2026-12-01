import Swarm.Contributions.BBFM7DirectedScalarReplay

/-! Adjacent-cell coarsening of the original literal checker. Every endpoint
is on the original 1/256 grid. This module only changes the cover; neither
the directed scalar evaluator nor its strict acceptance threshold changes. -/

namespace Swarm.BBFM7.DirectedScalarReplay

def adaptiveSize (b : ℕ) : ℕ :=
  match b with
  | 0 => 105
  | 1 => 84
  | 2 => 61
  | _ => 55

def adaptiveEdges (b : ℕ) : List ℕ :=
  match b with
  | 0 => [128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 152, 154, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256]
  | 1 => [128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 152, 154, 156, 158, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 174, 176, 178, 180, 182, 184, 186, 188, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 222, 224, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256]
  | 2 => [128, 132, 136, 140, 144, 148, 152, 154, 156, 158, 160, 162, 164, 166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 212, 214, 216, 218, 220, 222, 224, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 252, 256]
  | _ => [128, 132, 136, 140, 144, 148, 152, 156, 158, 160, 162, 164, 166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 252, 256]

def adaptiveLeft (b i : ℕ) : ℕ := ((adaptiveEdges b)[i]?).getD 256
def adaptiveRight (b i : ℕ) : ℕ := adaptiveLeft b (i+1)

def adaptiveAccepted (b i : ℕ) : Bool :=
  decide ((9/500:ℚ) <
    margin ((adaptiveLeft b i:ℚ)/256) ((adaptiveRight b i:ℚ)/256)
      (band b).1 (band b).2)

/-- A deterministic proposed index; the three inequalities below check the
witness directly rather than searching through the finite existential. -/
def adaptiveIndex (b j : ℕ) : ℕ :=
  ((adaptiveEdges b).takeWhile (fun e => decide (e ≤ 128+j))).length - 1

set_option maxRecDepth 10000

/-- Every original elementary closed interval is contained in one of
the proposed coarsened intervals. This is a finite integer cover check,
independent of any analytic estimate or scalar margin decision. -/
theorem adaptive_cover (b : ℕ) (hb : b<4) (j : Fin 128) :
    ∃ i : Fin (adaptiveSize b), adaptiveLeft b i.val ≤ 128+j.val ∧
      129+j.val ≤ adaptiveRight b i.val := by
  have hc : adaptiveIndex b j.val < adaptiveSize b ∧
      adaptiveLeft b (adaptiveIndex b j.val) ≤ 128+j.val ∧
      129+j.val ≤ adaptiveRight b (adaptiveIndex b j.val) := by
    interval_cases b <;> fin_cases j <;> decide
  exact ⟨⟨adaptiveIndex b j.val, hc.1⟩, hc.2⟩

theorem adaptive_bounds (b : ℕ) (hb : b<4) (i : Fin (adaptiveSize b)) :
    128≤adaptiveLeft b i.val ∧ adaptiveRight b i.val≤256 := by
  interval_cases b <;> fin_cases i <;> decide

#print axioms adaptive_cover
#print axioms adaptive_bounds

end Swarm.BBFM7.DirectedScalarReplay
