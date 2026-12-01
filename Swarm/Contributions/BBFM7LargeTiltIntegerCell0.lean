import Swarm.Contributions.BBFM7LargeTiltIntegerData

/-! One physical cell; each closed decision is independently kernel-reduced. -/
namespace Swarm.BBFM7.BellmanExactBreakpoints

private theorem row_0_0 : RowOK (right 0) 1 ⟨1046595,2093190,2000000,386⟩ := by
  unfold RowOK
  decide

private theorem row_0_1 : RowOK (right 0) 2 ⟨2000386,4000772,27778,1⟩ := by
  unfold RowOK
  decide

private theorem row_0_2 : RowOK (right 0) 4 ⟨4000001,8000001,6,1⟩ := by
  unfold RowOK
  decide

private theorem row_0_3 : RowOK (right 0) 8 ⟨8000001,16000001,1,1⟩ := by
  unfold RowOK
  decide

private theorem row_0_4 : RowOK (right 0) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  decide

private theorem row_0_5 : RowOK (right 0) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  decide

theorem rowGuards0 : List.Forall₂ (RowOK (right 0)) [1,2,4,8,16,32] (rows 0) :=
  (.cons row_0_0 (.cons row_0_1 (.cons row_0_2 (.cons row_0_3 (.cons row_0_4 (.cons row_0_5 .nil))))))

private theorem point_0_0 :
    0 < (288 : ℕ) ∧ ((baseNum 0)*288 < baseNum 0*288 ∨
      totalNum (rows 0) (baseNum 0) 288 ≤ slope 0*(baseNum 0)*288) := by
  decide

private theorem point_0_1 :
    0 < (2000000 : ℕ) ∧ (1046595*288 < baseNum 0*2000000 ∨
      totalNum (rows 0) 1046595 2000000 ≤ slope 0*1046595*2000000) := by
  decide

private theorem point_0_2 :
    0 < (2000000 : ℕ) ∧ (2093190*288 < baseNum 0*2000000 ∨
      totalNum (rows 0) 2093190 2000000 ≤ slope 0*2093190*2000000) := by
  decide

private theorem point_0_3 :
    0 < (27778 : ℕ) ∧ (2000386*288 < baseNum 0*27778 ∨
      totalNum (rows 0) 2000386 27778 ≤ slope 0*2000386*27778) := by
  decide

private theorem point_0_4 :
    0 < (27778 : ℕ) ∧ (4000772*288 < baseNum 0*27778 ∨
      totalNum (rows 0) 4000772 27778 ≤ slope 0*4000772*27778) := by
  decide

private theorem point_0_5 :
    0 < (6 : ℕ) ∧ (4000001*288 < baseNum 0*6 ∨
      totalNum (rows 0) 4000001 6 ≤ slope 0*4000001*6) := by
  decide

private theorem point_0_6 :
    0 < (6 : ℕ) ∧ (8000001*288 < baseNum 0*6 ∨
      totalNum (rows 0) 8000001 6 ≤ slope 0*8000001*6) := by
  decide

private theorem point_0_7 :
    0 < (1 : ℕ) ∧ (8000001*288 < baseNum 0*1 ∨
      totalNum (rows 0) 8000001 1 ≤ slope 0*8000001*1) := by
  decide

private theorem point_0_8 :
    0 < (1 : ℕ) ∧ (16000001*288 < baseNum 0*1 ∨
      totalNum (rows 0) 16000001 1 ≤ slope 0*16000001*1) := by
  decide

private theorem point_0_9 :
    0 < (1 : ℕ) ∧ (16000001*288 < baseNum 0*1 ∨
      totalNum (rows 0) 16000001 1 ≤ slope 0*16000001*1) := by
  decide

private theorem point_0_10 :
    0 < (1 : ℕ) ∧ (32000001*288 < baseNum 0*1 ∨
      totalNum (rows 0) 32000001 1 ≤ slope 0*32000001*1) := by
  decide

private theorem point_0_11 :
    0 < (1 : ℕ) ∧ (32000001*288 < baseNum 0*1 ∨
      totalNum (rows 0) 32000001 1 ≤ slope 0*32000001*1) := by
  decide

private theorem point_0_12 :
    0 < (1 : ℕ) ∧ (64000001*288 < baseNum 0*1 ∨
      totalNum (rows 0) 64000001 1 ≤ slope 0*64000001*1) := by
  decide

theorem points0 (x : ℕ × ℕ) (hx : x ∈ endpoints 0) :
    0 < x.2 ∧ (x.1*288 < baseNum 0*x.2 ∨
      totalNum (rows 0) x.1 x.2 ≤ slope 0*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point_0_0
  · exact point_0_1
  · exact point_0_2
  · exact point_0_3
  · exact point_0_4
  · exact point_0_5
  · exact point_0_6
  · exact point_0_7
  · exact point_0_8
  · exact point_0_9
  · exact point_0_10
  · exact point_0_11
  · exact point_0_12

end Swarm.BBFM7.BellmanExactBreakpoints
