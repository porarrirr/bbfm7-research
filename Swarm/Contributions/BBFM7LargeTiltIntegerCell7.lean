import Swarm.Contributions.BBFM7LargeTiltIntegerData

/-! One physical cell; each closed decision is independently kernel-reduced. -/
namespace Swarm.BBFM7.BellmanExactBreakpoints

private theorem row_7_0 : RowOK (right 7) 1 ⟨1329750,2659499,2000000,166113⟩ := by
  unfold RowOK
  decide

private theorem row_7_1 : RowOK (right 7) 2 ⟨2166113,4332225,576389,27594⟩ := by
  unfold RowOK
  decide

private theorem row_7_2 : RowOK (right 7) 4 ⟨4027594,8055187,47873,381⟩ := by
  unfold RowOK
  decide

private theorem row_7_3 : RowOK (right 7) 8 ⟨8000381,16000762,331,1⟩ := by
  unfold RowOK
  decide

private theorem row_7_4 : RowOK (right 7) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  decide

private theorem row_7_5 : RowOK (right 7) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  decide

theorem rowGuards7 : List.Forall₂ (RowOK (right 7)) [1,2,4,8,16,32] (rows 7) :=
  (.cons row_7_0 (.cons row_7_1 (.cons row_7_2 (.cons row_7_3 (.cons row_7_4 (.cons row_7_5 .nil))))))

private theorem point_7_0 :
    0 < (288 : ℕ) ∧ ((baseNum 7)*288 < baseNum 7*288 ∨
      totalNum (rows 7) (baseNum 7) 288 ≤ slope 7*(baseNum 7)*288) := by
  decide

private theorem point_7_1 :
    0 < (2000000 : ℕ) ∧ (1329750*288 < baseNum 7*2000000 ∨
      totalNum (rows 7) 1329750 2000000 ≤ slope 7*1329750*2000000) := by
  decide

private theorem point_7_2 :
    0 < (2000000 : ℕ) ∧ (2659499*288 < baseNum 7*2000000 ∨
      totalNum (rows 7) 2659499 2000000 ≤ slope 7*2659499*2000000) := by
  decide

private theorem point_7_3 :
    0 < (576389 : ℕ) ∧ (2166113*288 < baseNum 7*576389 ∨
      totalNum (rows 7) 2166113 576389 ≤ slope 7*2166113*576389) := by
  decide

private theorem point_7_4 :
    0 < (576389 : ℕ) ∧ (4332225*288 < baseNum 7*576389 ∨
      totalNum (rows 7) 4332225 576389 ≤ slope 7*4332225*576389) := by
  decide

private theorem point_7_5 :
    0 < (47873 : ℕ) ∧ (4027594*288 < baseNum 7*47873 ∨
      totalNum (rows 7) 4027594 47873 ≤ slope 7*4027594*47873) := by
  decide

private theorem point_7_6 :
    0 < (47873 : ℕ) ∧ (8055187*288 < baseNum 7*47873 ∨
      totalNum (rows 7) 8055187 47873 ≤ slope 7*8055187*47873) := by
  decide

private theorem point_7_7 :
    0 < (331 : ℕ) ∧ (8000381*288 < baseNum 7*331 ∨
      totalNum (rows 7) 8000381 331 ≤ slope 7*8000381*331) := by
  decide

private theorem point_7_8 :
    0 < (331 : ℕ) ∧ (16000762*288 < baseNum 7*331 ∨
      totalNum (rows 7) 16000762 331 ≤ slope 7*16000762*331) := by
  decide

private theorem point_7_9 :
    0 < (1 : ℕ) ∧ (16000001*288 < baseNum 7*1 ∨
      totalNum (rows 7) 16000001 1 ≤ slope 7*16000001*1) := by
  decide

private theorem point_7_10 :
    0 < (1 : ℕ) ∧ (32000001*288 < baseNum 7*1 ∨
      totalNum (rows 7) 32000001 1 ≤ slope 7*32000001*1) := by
  decide

private theorem point_7_11 :
    0 < (1 : ℕ) ∧ (32000001*288 < baseNum 7*1 ∨
      totalNum (rows 7) 32000001 1 ≤ slope 7*32000001*1) := by
  decide

private theorem point_7_12 :
    0 < (1 : ℕ) ∧ (64000001*288 < baseNum 7*1 ∨
      totalNum (rows 7) 64000001 1 ≤ slope 7*64000001*1) := by
  decide

theorem points7 (x : ℕ × ℕ) (hx : x ∈ endpoints 7) :
    0 < x.2 ∧ (x.1*288 < baseNum 7*x.2 ∨
      totalNum (rows 7) x.1 x.2 ≤ slope 7*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point_7_0
  · exact point_7_1
  · exact point_7_2
  · exact point_7_3
  · exact point_7_4
  · exact point_7_5
  · exact point_7_6
  · exact point_7_7
  · exact point_7_8
  · exact point_7_9
  · exact point_7_10
  · exact point_7_11
  · exact point_7_12

end Swarm.BBFM7.BellmanExactBreakpoints
