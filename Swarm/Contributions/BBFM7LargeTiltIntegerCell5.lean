import Swarm.Contributions.BBFM7LargeTiltIntegerData

/-! One physical cell; each closed decision is independently kernel-reduced. -/
namespace Swarm.BBFM7.BellmanExactBreakpoints

private theorem row_5_0 : RowOK (right 5) 1 ⟨1268818,2537635,2000000,105035⟩ := by
  unfold RowOK
  decide

private theorem row_5_1 : RowOK (right 5) 2 ⟨2105035,4210070,458334,11033⟩ := by
  unfold RowOK
  decide

private theorem row_5_2 : RowOK (right 5) 4 ⟨4011033,8022065,24071,61⟩ := by
  unfold RowOK
  decide

private theorem row_5_3 : RowOK (right 5) 8 ⟨8000061,16000122,67,1⟩ := by
  unfold RowOK
  decide

private theorem row_5_4 : RowOK (right 5) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  decide

private theorem row_5_5 : RowOK (right 5) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  decide

theorem rowGuards5 : List.Forall₂ (RowOK (right 5)) [1,2,4,8,16,32] (rows 5) :=
  (.cons row_5_0 (.cons row_5_1 (.cons row_5_2 (.cons row_5_3 (.cons row_5_4 (.cons row_5_5 .nil))))))

private theorem point_5_0 :
    0 < (288 : ℕ) ∧ ((baseNum 5)*288 < baseNum 5*288 ∨
      totalNum (rows 5) (baseNum 5) 288 ≤ slope 5*(baseNum 5)*288) := by
  decide

private theorem point_5_1 :
    0 < (2000000 : ℕ) ∧ (1268818*288 < baseNum 5*2000000 ∨
      totalNum (rows 5) 1268818 2000000 ≤ slope 5*1268818*2000000) := by
  decide

private theorem point_5_2 :
    0 < (2000000 : ℕ) ∧ (2537635*288 < baseNum 5*2000000 ∨
      totalNum (rows 5) 2537635 2000000 ≤ slope 5*2537635*2000000) := by
  decide

private theorem point_5_3 :
    0 < (458334 : ℕ) ∧ (2105035*288 < baseNum 5*458334 ∨
      totalNum (rows 5) 2105035 458334 ≤ slope 5*2105035*458334) := by
  decide

private theorem point_5_4 :
    0 < (458334 : ℕ) ∧ (4210070*288 < baseNum 5*458334 ∨
      totalNum (rows 5) 4210070 458334 ≤ slope 5*4210070*458334) := by
  decide

private theorem point_5_5 :
    0 < (24071 : ℕ) ∧ (4011033*288 < baseNum 5*24071 ∨
      totalNum (rows 5) 4011033 24071 ≤ slope 5*4011033*24071) := by
  decide

private theorem point_5_6 :
    0 < (24071 : ℕ) ∧ (8022065*288 < baseNum 5*24071 ∨
      totalNum (rows 5) 8022065 24071 ≤ slope 5*8022065*24071) := by
  decide

private theorem point_5_7 :
    0 < (67 : ℕ) ∧ (8000061*288 < baseNum 5*67 ∨
      totalNum (rows 5) 8000061 67 ≤ slope 5*8000061*67) := by
  decide

private theorem point_5_8 :
    0 < (67 : ℕ) ∧ (16000122*288 < baseNum 5*67 ∨
      totalNum (rows 5) 16000122 67 ≤ slope 5*16000122*67) := by
  decide

private theorem point_5_9 :
    0 < (1 : ℕ) ∧ (16000001*288 < baseNum 5*1 ∨
      totalNum (rows 5) 16000001 1 ≤ slope 5*16000001*1) := by
  decide

private theorem point_5_10 :
    0 < (1 : ℕ) ∧ (32000001*288 < baseNum 5*1 ∨
      totalNum (rows 5) 32000001 1 ≤ slope 5*32000001*1) := by
  decide

private theorem point_5_11 :
    0 < (1 : ℕ) ∧ (32000001*288 < baseNum 5*1 ∨
      totalNum (rows 5) 32000001 1 ≤ slope 5*32000001*1) := by
  decide

private theorem point_5_12 :
    0 < (1 : ℕ) ∧ (64000001*288 < baseNum 5*1 ∨
      totalNum (rows 5) 64000001 1 ≤ slope 5*64000001*1) := by
  decide

theorem points5 (x : ℕ × ℕ) (hx : x ∈ endpoints 5) :
    0 < x.2 ∧ (x.1*288 < baseNum 5*x.2 ∨
      totalNum (rows 5) x.1 x.2 ≤ slope 5*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point_5_0
  · exact point_5_1
  · exact point_5_2
  · exact point_5_3
  · exact point_5_4
  · exact point_5_5
  · exact point_5_6
  · exact point_5_7
  · exact point_5_8
  · exact point_5_9
  · exact point_5_10
  · exact point_5_11
  · exact point_5_12

end Swarm.BBFM7.BellmanExactBreakpoints
