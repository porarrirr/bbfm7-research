import Swarm.Contributions.BBFM7LargeTiltIntegerData

/-! One physical cell; each closed decision is independently kernel-reduced. -/
namespace Swarm.BBFM7.BellmanExactBreakpoints

private theorem row_4_0 : RowOK (right 4) 1 ⟨1232975,2465950,2000000,75618⟩ := by
  unfold RowOK
  decide

private theorem row_4_1 : RowOK (right 4) 2 ⟨2075618,4151235,388889,5718⟩ := by
  unfold RowOK
  decide

private theorem row_4_2 : RowOK (right 4) 4 ⟨4005718,8011436,14704,17⟩ := by
  unfold RowOK
  decide

private theorem row_4_3 : RowOK (right 4) 8 ⟨8000017,16000033,22,1⟩ := by
  unfold RowOK
  decide

private theorem row_4_4 : RowOK (right 4) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  decide

private theorem row_4_5 : RowOK (right 4) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  decide

theorem rowGuards4 : List.Forall₂ (RowOK (right 4)) [1,2,4,8,16,32] (rows 4) :=
  (.cons row_4_0 (.cons row_4_1 (.cons row_4_2 (.cons row_4_3 (.cons row_4_4 (.cons row_4_5 .nil))))))

private theorem point_4_0 :
    0 < (288 : ℕ) ∧ ((baseNum 4)*288 < baseNum 4*288 ∨
      totalNum (rows 4) (baseNum 4) 288 ≤ slope 4*(baseNum 4)*288) := by
  decide

private theorem point_4_1 :
    0 < (2000000 : ℕ) ∧ (1232975*288 < baseNum 4*2000000 ∨
      totalNum (rows 4) 1232975 2000000 ≤ slope 4*1232975*2000000) := by
  decide

private theorem point_4_2 :
    0 < (2000000 : ℕ) ∧ (2465950*288 < baseNum 4*2000000 ∨
      totalNum (rows 4) 2465950 2000000 ≤ slope 4*2465950*2000000) := by
  decide

private theorem point_4_3 :
    0 < (388889 : ℕ) ∧ (2075618*288 < baseNum 4*388889 ∨
      totalNum (rows 4) 2075618 388889 ≤ slope 4*2075618*388889) := by
  decide

private theorem point_4_4 :
    0 < (388889 : ℕ) ∧ (4151235*288 < baseNum 4*388889 ∨
      totalNum (rows 4) 4151235 388889 ≤ slope 4*4151235*388889) := by
  decide

private theorem point_4_5 :
    0 < (14704 : ℕ) ∧ (4005718*288 < baseNum 4*14704 ∨
      totalNum (rows 4) 4005718 14704 ≤ slope 4*4005718*14704) := by
  decide

private theorem point_4_6 :
    0 < (14704 : ℕ) ∧ (8011436*288 < baseNum 4*14704 ∨
      totalNum (rows 4) 8011436 14704 ≤ slope 4*8011436*14704) := by
  decide

private theorem point_4_7 :
    0 < (22 : ℕ) ∧ (8000017*288 < baseNum 4*22 ∨
      totalNum (rows 4) 8000017 22 ≤ slope 4*8000017*22) := by
  decide

private theorem point_4_8 :
    0 < (22 : ℕ) ∧ (16000033*288 < baseNum 4*22 ∨
      totalNum (rows 4) 16000033 22 ≤ slope 4*16000033*22) := by
  decide

private theorem point_4_9 :
    0 < (1 : ℕ) ∧ (16000001*288 < baseNum 4*1 ∨
      totalNum (rows 4) 16000001 1 ≤ slope 4*16000001*1) := by
  decide

private theorem point_4_10 :
    0 < (1 : ℕ) ∧ (32000001*288 < baseNum 4*1 ∨
      totalNum (rows 4) 32000001 1 ≤ slope 4*32000001*1) := by
  decide

private theorem point_4_11 :
    0 < (1 : ℕ) ∧ (32000001*288 < baseNum 4*1 ∨
      totalNum (rows 4) 32000001 1 ≤ slope 4*32000001*1) := by
  decide

private theorem point_4_12 :
    0 < (1 : ℕ) ∧ (64000001*288 < baseNum 4*1 ∨
      totalNum (rows 4) 64000001 1 ≤ slope 4*64000001*1) := by
  decide

theorem points4 (x : ℕ × ℕ) (hx : x ∈ endpoints 4) :
    0 < x.2 ∧ (x.1*288 < baseNum 4*x.2 ∨
      totalNum (rows 4) x.1 x.2 ≤ slope 4*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point_4_0
  · exact point_4_1
  · exact point_4_2
  · exact point_4_3
  · exact point_4_4
  · exact point_4_5
  · exact point_4_6
  · exact point_4_7
  · exact point_4_8
  · exact point_4_9
  · exact point_4_10
  · exact point_4_11
  · exact point_4_12

end Swarm.BBFM7.BellmanExactBreakpoints
