import Swarm.Contributions.BBFM7BellmanExactIntegerData

namespace Swarm.BBFM7.BellmanExactBreakpoints.Cell2

/-! Each of these decisions checks one closed integer proposition in the kernel.
No new witness, cell, or rounding constant is introduced. -/
set_option maxRecDepth 10000

private theorem row_0 : RowOK (right 2) 1 ⟨1100359,2200717,2000000,8705⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_1 : RowOK (right 2) 2 ⟨2008705,4017410,131945,76⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_2 : RowOK (right 2) 4 ⟨4000076,8000152,575,1⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_3 : RowOK (right 2) 8 ⟨8000001,16000001,1,1⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_4 : RowOK (right 2) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_5 : RowOK (right 2) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  decide +kernel

theorem row_guards : List.Forall₂ (RowOK (right 2)) [1,2,4,8,16,32] (rows 2) :=
  .cons row_0 (.cons row_1 (.cons row_2 (.cons row_3 (.cons row_4 (.cons row_5 (.nil))))))

private theorem point_0 :
    0 < (288:ℕ) ∧ ((18432:ℕ)*288 < baseNum 2*288 ∨
      totalNum (rows 2) 18432 288 ≤ slope 2*18432*288) := by
  decide +kernel

private theorem point_1 :
    0 < (2000000:ℕ) ∧ ((1100359:ℕ)*288 < baseNum 2*2000000 ∨
      totalNum (rows 2) 1100359 2000000 ≤ slope 2*1100359*2000000) := by
  decide +kernel

private theorem point_2 :
    0 < (2000000:ℕ) ∧ ((2200717:ℕ)*288 < baseNum 2*2000000 ∨
      totalNum (rows 2) 2200717 2000000 ≤ slope 2*2200717*2000000) := by
  decide +kernel

private theorem point_3 :
    0 < (131945:ℕ) ∧ ((2008705:ℕ)*288 < baseNum 2*131945 ∨
      totalNum (rows 2) 2008705 131945 ≤ slope 2*2008705*131945) := by
  decide +kernel

private theorem point_4 :
    0 < (131945:ℕ) ∧ ((4017410:ℕ)*288 < baseNum 2*131945 ∨
      totalNum (rows 2) 4017410 131945 ≤ slope 2*4017410*131945) := by
  decide +kernel

private theorem point_5 :
    0 < (575:ℕ) ∧ ((4000076:ℕ)*288 < baseNum 2*575 ∨
      totalNum (rows 2) 4000076 575 ≤ slope 2*4000076*575) := by
  decide +kernel

private theorem point_6 :
    0 < (575:ℕ) ∧ ((8000152:ℕ)*288 < baseNum 2*575 ∨
      totalNum (rows 2) 8000152 575 ≤ slope 2*8000152*575) := by
  decide +kernel

private theorem point_7 :
    0 < (1:ℕ) ∧ ((8000001:ℕ)*288 < baseNum 2*1 ∨
      totalNum (rows 2) 8000001 1 ≤ slope 2*8000001*1) := by
  decide +kernel

private theorem point_8 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 2*1 ∨
      totalNum (rows 2) 16000001 1 ≤ slope 2*16000001*1) := by
  decide +kernel

private theorem point_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 2*1 ∨
      totalNum (rows 2) 16000001 1 ≤ slope 2*16000001*1) := by
  decide +kernel

private theorem point_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 2*1 ∨
      totalNum (rows 2) 32000001 1 ≤ slope 2*32000001*1) := by
  decide +kernel

private theorem point_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 2*1 ∨
      totalNum (rows 2) 32000001 1 ≤ slope 2*32000001*1) := by
  decide +kernel

private theorem point_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 2*1 ∨
      totalNum (rows 2) 64000001 1 ≤ slope 2*64000001*1) := by
  decide +kernel

theorem points (x : ℕ × ℕ) (hx : x∈endpoints 2) :
    0<x.2 ∧ (x.1*288<baseNum 2*x.2 ∨
      totalNum (rows 2) x.1 x.2≤slope 2*x.1*x.2) := by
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

end Swarm.BBFM7.BellmanExactBreakpoints.Cell2
