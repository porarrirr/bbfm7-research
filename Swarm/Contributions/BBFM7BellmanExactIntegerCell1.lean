import Swarm.Contributions.BBFM7BellmanExactIntegerData

namespace Swarm.BBFM7.BellmanExactBreakpoints.Cell1

/-! Each of these decisions checks one closed integer proposition in the kernel.
No new witness, cell, or rounding constant is introduced. -/
set_option maxRecDepth 10000

private theorem row_0 : RowOK (right 1) 1 ⟨1064517,2129033,2000000,1954⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_1 : RowOK (right 1) 2 ⟨2001954,4003907,62500,4⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_2 : RowOK (right 1) 4 ⟨4000004,8000008,62,1⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_3 : RowOK (right 1) 8 ⟨8000001,16000001,1,1⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_4 : RowOK (right 1) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_5 : RowOK (right 1) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  decide +kernel

theorem row_guards : List.Forall₂ (RowOK (right 1)) [1,2,4,8,16,32] (rows 1) :=
  .cons row_0 (.cons row_1 (.cons row_2 (.cons row_3 (.cons row_4 (.cons row_5 (.nil))))))

private theorem point_0 :
    0 < (288:ℕ) ∧ ((14112:ℕ)*288 < baseNum 1*288 ∨
      totalNum (rows 1) 14112 288 ≤ slope 1*14112*288) := by
  decide +kernel

private theorem point_1 :
    0 < (2000000:ℕ) ∧ ((1064517:ℕ)*288 < baseNum 1*2000000 ∨
      totalNum (rows 1) 1064517 2000000 ≤ slope 1*1064517*2000000) := by
  decide +kernel

private theorem point_2 :
    0 < (2000000:ℕ) ∧ ((2129033:ℕ)*288 < baseNum 1*2000000 ∨
      totalNum (rows 1) 2129033 2000000 ≤ slope 1*2129033*2000000) := by
  decide +kernel

private theorem point_3 :
    0 < (62500:ℕ) ∧ ((2001954:ℕ)*288 < baseNum 1*62500 ∨
      totalNum (rows 1) 2001954 62500 ≤ slope 1*2001954*62500) := by
  decide +kernel

private theorem point_4 :
    0 < (62500:ℕ) ∧ ((4003907:ℕ)*288 < baseNum 1*62500 ∨
      totalNum (rows 1) 4003907 62500 ≤ slope 1*4003907*62500) := by
  decide +kernel

private theorem point_5 :
    0 < (62:ℕ) ∧ ((4000004:ℕ)*288 < baseNum 1*62 ∨
      totalNum (rows 1) 4000004 62 ≤ slope 1*4000004*62) := by
  decide +kernel

private theorem point_6 :
    0 < (62:ℕ) ∧ ((8000008:ℕ)*288 < baseNum 1*62 ∨
      totalNum (rows 1) 8000008 62 ≤ slope 1*8000008*62) := by
  decide +kernel

private theorem point_7 :
    0 < (1:ℕ) ∧ ((8000001:ℕ)*288 < baseNum 1*1 ∨
      totalNum (rows 1) 8000001 1 ≤ slope 1*8000001*1) := by
  decide +kernel

private theorem point_8 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 1*1 ∨
      totalNum (rows 1) 16000001 1 ≤ slope 1*16000001*1) := by
  decide +kernel

private theorem point_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 1*1 ∨
      totalNum (rows 1) 16000001 1 ≤ slope 1*16000001*1) := by
  decide +kernel

private theorem point_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 1*1 ∨
      totalNum (rows 1) 32000001 1 ≤ slope 1*32000001*1) := by
  decide +kernel

private theorem point_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 1*1 ∨
      totalNum (rows 1) 32000001 1 ≤ slope 1*32000001*1) := by
  decide +kernel

private theorem point_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 1*1 ∨
      totalNum (rows 1) 64000001 1 ≤ slope 1*64000001*1) := by
  decide +kernel

theorem points (x : ℕ × ℕ) (hx : x∈endpoints 1) :
    0<x.2 ∧ (x.1*288<baseNum 1*x.2 ∨
      totalNum (rows 1) x.1 x.2≤slope 1*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point_0
  · exact point_1
  · exact point_2
  · exact point_3
  · exact point_4
  · exact point_5
  · exact point_6
  · exact point_7
  · exact point_8
  · exact point_9
  · exact point_10
  · exact point_11
  · exact point_12

end Swarm.BBFM7.BellmanExactBreakpoints.Cell1
