import Swarm.Contributions.BBFM7BellmanExactIntegerData

namespace Swarm.BBFM7.BellmanExactBreakpoints.Cell3

/-! Each of these decisions checks one closed integer proposition in the kernel.
No new witness, cell, or rounding constant is introduced. -/
set_option maxRecDepth 10000

private theorem row_0 : RowOK (right 3) 1 ⟨1179212,2358423,2000000,40534⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_1 : RowOK (right 3) 2 ⟨2040534,4081067,284723,1643⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_2 : RowOK (right 3) 4 ⟨4001643,8003286,5771,2⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_3 : RowOK (right 3) 8 ⟨8000002,16000003,3,1⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_4 : RowOK (right 3) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_5 : RowOK (right 3) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  decide +kernel

theorem row_guards : List.Forall₂ (RowOK (right 3)) [1,2,4,8,16,32] (rows 3) :=
  .cons row_0 (.cons row_1 (.cons row_2 (.cons row_3 (.cons row_4 (.cons row_5 (.nil))))))

private theorem point_0 :
    0 < (288:ℕ) ∧ ((38912:ℕ)*288 < baseNum 3*288 ∨
      totalNum (rows 3) 38912 288 ≤ slope 3*38912*288) := by
  decide +kernel

private theorem point_1 :
    0 < (2000000:ℕ) ∧ ((1179212:ℕ)*288 < baseNum 3*2000000 ∨
      totalNum (rows 3) 1179212 2000000 ≤ slope 3*1179212*2000000) := by
  decide +kernel

private theorem point_2 :
    0 < (2000000:ℕ) ∧ ((2358423:ℕ)*288 < baseNum 3*2000000 ∨
      totalNum (rows 3) 2358423 2000000 ≤ slope 3*2358423*2000000) := by
  decide +kernel

private theorem point_3 :
    0 < (284723:ℕ) ∧ ((2040534:ℕ)*288 < baseNum 3*284723 ∨
      totalNum (rows 3) 2040534 284723 ≤ slope 3*2040534*284723) := by
  decide +kernel

private theorem point_4 :
    0 < (284723:ℕ) ∧ ((4081067:ℕ)*288 < baseNum 3*284723 ∨
      totalNum (rows 3) 4081067 284723 ≤ slope 3*4081067*284723) := by
  decide +kernel

private theorem point_5 :
    0 < (5771:ℕ) ∧ ((4001643:ℕ)*288 < baseNum 3*5771 ∨
      totalNum (rows 3) 4001643 5771 ≤ slope 3*4001643*5771) := by
  decide +kernel

private theorem point_6 :
    0 < (5771:ℕ) ∧ ((8003286:ℕ)*288 < baseNum 3*5771 ∨
      totalNum (rows 3) 8003286 5771 ≤ slope 3*8003286*5771) := by
  decide +kernel

private theorem point_7 :
    0 < (3:ℕ) ∧ ((8000002:ℕ)*288 < baseNum 3*3 ∨
      totalNum (rows 3) 8000002 3 ≤ slope 3*8000002*3) := by
  decide +kernel

private theorem point_8 :
    0 < (3:ℕ) ∧ ((16000003:ℕ)*288 < baseNum 3*3 ∨
      totalNum (rows 3) 16000003 3 ≤ slope 3*16000003*3) := by
  decide +kernel

private theorem point_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 3*1 ∨
      totalNum (rows 3) 16000001 1 ≤ slope 3*16000001*1) := by
  decide +kernel

private theorem point_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 3*1 ∨
      totalNum (rows 3) 32000001 1 ≤ slope 3*32000001*1) := by
  decide +kernel

private theorem point_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 3*1 ∨
      totalNum (rows 3) 32000001 1 ≤ slope 3*32000001*1) := by
  decide +kernel

private theorem point_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 3*1 ∨
      totalNum (rows 3) 64000001 1 ≤ slope 3*64000001*1) := by
  decide +kernel

theorem points (x : ℕ × ℕ) (hx : x∈endpoints 3) :
    0<x.2 ∧ (x.1*288<baseNum 3*x.2 ∨
      totalNum (rows 3) x.1 x.2≤slope 3*x.1*x.2) := by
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

end Swarm.BBFM7.BellmanExactBreakpoints.Cell3
