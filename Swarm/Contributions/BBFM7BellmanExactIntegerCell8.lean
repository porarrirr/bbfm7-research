import Swarm.Contributions.BBFM7BellmanExactIntegerData

namespace Swarm.BBFM7.BellmanExactBreakpoints.Cell8

/-! Each of these decisions checks one closed integer proposition in the kernel.
No new witness, cell, or rounding constant is introduced. -/
set_option maxRecDepth 10000

private theorem row_0 : RowOK (right 8) 1 ⟨1354839,2709678,2000000,195313⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_1 : RowOK (right 8) 2 ⟨2195313,4390625,625000,38147⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_2 : RowOK (right 8) 4 ⟨4038147,8076294,61036,728⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_3 : RowOK (right 8) 8 ⟨8000728,16001456,583,1⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_4 : RowOK (right 8) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_5 : RowOK (right 8) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  decide +kernel

theorem row_guards : List.Forall₂ (RowOK (right 8)) [1,2,4,8,16,32] (rows 8) :=
  .cons row_0 (.cons row_1 (.cons row_2 (.cons row_3 (.cons row_4 (.cons row_5 (.nil))))))

private theorem point_0 :
    0 < (288:ℕ) ∧ ((169984:ℕ)*288 < baseNum 8*288 ∨
      totalNum (rows 8) 169984 288 ≤ slope 8*169984*288) := by
  decide +kernel

private theorem point_1 :
    0 < (2000000:ℕ) ∧ ((1354839:ℕ)*288 < baseNum 8*2000000 ∨
      totalNum (rows 8) 1354839 2000000 ≤ slope 8*1354839*2000000) := by
  decide +kernel

private theorem point_2 :
    0 < (2000000:ℕ) ∧ ((2709678:ℕ)*288 < baseNum 8*2000000 ∨
      totalNum (rows 8) 2709678 2000000 ≤ slope 8*2709678*2000000) := by
  decide +kernel

private theorem point_3 :
    0 < (625000:ℕ) ∧ ((2195313:ℕ)*288 < baseNum 8*625000 ∨
      totalNum (rows 8) 2195313 625000 ≤ slope 8*2195313*625000) := by
  decide +kernel

private theorem point_4 :
    0 < (625000:ℕ) ∧ ((4390625:ℕ)*288 < baseNum 8*625000 ∨
      totalNum (rows 8) 4390625 625000 ≤ slope 8*4390625*625000) := by
  decide +kernel

private theorem point_5 :
    0 < (61036:ℕ) ∧ ((4038147:ℕ)*288 < baseNum 8*61036 ∨
      totalNum (rows 8) 4038147 61036 ≤ slope 8*4038147*61036) := by
  decide +kernel

private theorem point_6 :
    0 < (61036:ℕ) ∧ ((8076294:ℕ)*288 < baseNum 8*61036 ∨
      totalNum (rows 8) 8076294 61036 ≤ slope 8*8076294*61036) := by
  decide +kernel

private theorem point_7 :
    0 < (583:ℕ) ∧ ((8000728:ℕ)*288 < baseNum 8*583 ∨
      totalNum (rows 8) 8000728 583 ≤ slope 8*8000728*583) := by
  decide +kernel

private theorem point_8 :
    0 < (583:ℕ) ∧ ((16001456:ℕ)*288 < baseNum 8*583 ∨
      totalNum (rows 8) 16001456 583 ≤ slope 8*16001456*583) := by
  decide +kernel

private theorem point_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 8*1 ∨
      totalNum (rows 8) 16000001 1 ≤ slope 8*16000001*1) := by
  decide +kernel

private theorem point_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 8*1 ∨
      totalNum (rows 8) 32000001 1 ≤ slope 8*32000001*1) := by
  decide +kernel

private theorem point_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 8*1 ∨
      totalNum (rows 8) 32000001 1 ≤ slope 8*32000001*1) := by
  decide +kernel

private theorem point_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 8*1 ∨
      totalNum (rows 8) 64000001 1 ≤ slope 8*64000001*1) := by
  decide +kernel

theorem points (x : ℕ × ℕ) (hx : x∈endpoints 8) :
    0<x.2 ∧ (x.1*288<baseNum 8*x.2 ∨
      totalNum (rows 8) x.1 x.2≤slope 8*x.1*x.2) := by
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

end Swarm.BBFM7.BellmanExactBreakpoints.Cell8
