import Swarm.Contributions.BBFM7LargeTiltIntegerData

/-! One physical cell; each closed decision is independently kernel-reduced. -/
namespace Swarm.BBFM7.BellmanExactBreakpoints

private theorem row_8_0 : RowOK (right 8) 1 ⟨1354839,2709678,2000000,195313⟩ := by
  unfold RowOK
  decide

private theorem row_8_1 : RowOK (right 8) 2 ⟨2195313,4390625,625000,38147⟩ := by
  unfold RowOK
  decide

private theorem row_8_2 : RowOK (right 8) 4 ⟨4038147,8076294,61036,728⟩ := by
  unfold RowOK
  decide

private theorem row_8_3 : RowOK (right 8) 8 ⟨8000728,16001456,583,1⟩ := by
  unfold RowOK
  decide

private theorem row_8_4 : RowOK (right 8) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  decide

private theorem row_8_5 : RowOK (right 8) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  decide

theorem rowGuards8 : List.Forall₂ (RowOK (right 8)) [1,2,4,8,16,32] (rows 8) :=
  (.cons row_8_0 (.cons row_8_1 (.cons row_8_2 (.cons row_8_3 (.cons row_8_4 (.cons row_8_5 .nil))))))

private theorem point_8_0 :
    0 < (288 : ℕ) ∧ ((baseNum 8)*288 < baseNum 8*288 ∨
      totalNum (rows 8) (baseNum 8) 288 ≤ slope 8*(baseNum 8)*288) := by
  decide

private theorem point_8_1 :
    0 < (2000000 : ℕ) ∧ (1354839*288 < baseNum 8*2000000 ∨
      totalNum (rows 8) 1354839 2000000 ≤ slope 8*1354839*2000000) := by
  decide

private theorem point_8_2 :
    0 < (2000000 : ℕ) ∧ (2709678*288 < baseNum 8*2000000 ∨
      totalNum (rows 8) 2709678 2000000 ≤ slope 8*2709678*2000000) := by
  decide

private theorem point_8_3 :
    0 < (625000 : ℕ) ∧ (2195313*288 < baseNum 8*625000 ∨
      totalNum (rows 8) 2195313 625000 ≤ slope 8*2195313*625000) := by
  decide

private theorem point_8_4 :
    0 < (625000 : ℕ) ∧ (4390625*288 < baseNum 8*625000 ∨
      totalNum (rows 8) 4390625 625000 ≤ slope 8*4390625*625000) := by
  decide

private theorem point_8_5 :
    0 < (61036 : ℕ) ∧ (4038147*288 < baseNum 8*61036 ∨
      totalNum (rows 8) 4038147 61036 ≤ slope 8*4038147*61036) := by
  decide

private theorem point_8_6 :
    0 < (61036 : ℕ) ∧ (8076294*288 < baseNum 8*61036 ∨
      totalNum (rows 8) 8076294 61036 ≤ slope 8*8076294*61036) := by
  decide

private theorem point_8_7 :
    0 < (583 : ℕ) ∧ (8000728*288 < baseNum 8*583 ∨
      totalNum (rows 8) 8000728 583 ≤ slope 8*8000728*583) := by
  decide

private theorem point_8_8 :
    0 < (583 : ℕ) ∧ (16001456*288 < baseNum 8*583 ∨
      totalNum (rows 8) 16001456 583 ≤ slope 8*16001456*583) := by
  decide

private theorem point_8_9 :
    0 < (1 : ℕ) ∧ (16000001*288 < baseNum 8*1 ∨
      totalNum (rows 8) 16000001 1 ≤ slope 8*16000001*1) := by
  decide

private theorem point_8_10 :
    0 < (1 : ℕ) ∧ (32000001*288 < baseNum 8*1 ∨
      totalNum (rows 8) 32000001 1 ≤ slope 8*32000001*1) := by
  decide

private theorem point_8_11 :
    0 < (1 : ℕ) ∧ (32000001*288 < baseNum 8*1 ∨
      totalNum (rows 8) 32000001 1 ≤ slope 8*32000001*1) := by
  decide

private theorem point_8_12 :
    0 < (1 : ℕ) ∧ (64000001*288 < baseNum 8*1 ∨
      totalNum (rows 8) 64000001 1 ≤ slope 8*64000001*1) := by
  decide

theorem points8 (x : ℕ × ℕ) (hx : x ∈ endpoints 8) :
    0 < x.2 ∧ (x.1*288 < baseNum 8*x.2 ∨
      totalNum (rows 8) x.1 x.2 ≤ slope 8*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point_8_0
  · exact point_8_1
  · exact point_8_2
  · exact point_8_3
  · exact point_8_4
  · exact point_8_5
  · exact point_8_6
  · exact point_8_7
  · exact point_8_8
  · exact point_8_9
  · exact point_8_10
  · exact point_8_11
  · exact point_8_12

end Swarm.BBFM7.BellmanExactBreakpoints
