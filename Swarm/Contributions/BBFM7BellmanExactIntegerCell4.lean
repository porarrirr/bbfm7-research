import Swarm.Contributions.BBFM7BellmanExactIntegerData

namespace Swarm.BBFM7.BellmanExactBreakpoints.Cell4

/-! Each of these decisions checks one closed integer proposition in the kernel.
No new witness, cell, or rounding constant is introduced. -/
set_option maxRecDepth 10000

private theorem row_0 : RowOK (right 4) 1 ⟨1232975,2465950,2000000,75618⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_1 : RowOK (right 4) 2 ⟨2075618,4151235,388889,5718⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_2 : RowOK (right 4) 4 ⟨4005718,8011436,14704,17⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_3 : RowOK (right 4) 8 ⟨8000017,16000033,22,1⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_4 : RowOK (right 4) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_5 : RowOK (right 4) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  decide +kernel

theorem row_guards : List.Forall₂ (RowOK (right 4)) [1,2,4,8,16,32] (rows 4) :=
  .cons row_0 (.cons row_1 (.cons row_2 (.cons row_3 (.cons row_4 (.cons row_5 (.nil))))))

private theorem point_0 :
    0 < (288:ℕ) ∧ ((83968:ℕ)*288 < baseNum 4*288 ∨
      totalNum (rows 4) 83968 288 ≤ slope 4*83968*288) := by
  decide +kernel

private theorem point_1 :
    0 < (2000000:ℕ) ∧ ((1232975:ℕ)*288 < baseNum 4*2000000 ∨
      totalNum (rows 4) 1232975 2000000 ≤ slope 4*1232975*2000000) := by
  decide +kernel

private theorem point_2 :
    0 < (2000000:ℕ) ∧ ((2465950:ℕ)*288 < baseNum 4*2000000 ∨
      totalNum (rows 4) 2465950 2000000 ≤ slope 4*2465950*2000000) := by
  decide +kernel

private theorem point_3 :
    0 < (388889:ℕ) ∧ ((2075618:ℕ)*288 < baseNum 4*388889 ∨
      totalNum (rows 4) 2075618 388889 ≤ slope 4*2075618*388889) := by
  decide +kernel

private theorem point_4 :
    0 < (388889:ℕ) ∧ ((4151235:ℕ)*288 < baseNum 4*388889 ∨
      totalNum (rows 4) 4151235 388889 ≤ slope 4*4151235*388889) := by
  decide +kernel

private theorem point_5 :
    0 < (14704:ℕ) ∧ ((4005718:ℕ)*288 < baseNum 4*14704 ∨
      totalNum (rows 4) 4005718 14704 ≤ slope 4*4005718*14704) := by
  decide +kernel

private theorem point_6 :
    0 < (14704:ℕ) ∧ ((8011436:ℕ)*288 < baseNum 4*14704 ∨
      totalNum (rows 4) 8011436 14704 ≤ slope 4*8011436*14704) := by
  decide +kernel

private theorem point_7 :
    0 < (22:ℕ) ∧ ((8000017:ℕ)*288 < baseNum 4*22 ∨
      totalNum (rows 4) 8000017 22 ≤ slope 4*8000017*22) := by
  decide +kernel

private theorem point_8 :
    0 < (22:ℕ) ∧ ((16000033:ℕ)*288 < baseNum 4*22 ∨
      totalNum (rows 4) 16000033 22 ≤ slope 4*16000033*22) := by
  decide +kernel

private theorem point_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 4*1 ∨
      totalNum (rows 4) 16000001 1 ≤ slope 4*16000001*1) := by
  decide +kernel

private theorem point_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 4*1 ∨
      totalNum (rows 4) 32000001 1 ≤ slope 4*32000001*1) := by
  decide +kernel

private theorem point_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 4*1 ∨
      totalNum (rows 4) 32000001 1 ≤ slope 4*32000001*1) := by
  decide +kernel

private theorem point_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 4*1 ∨
      totalNum (rows 4) 64000001 1 ≤ slope 4*64000001*1) := by
  decide +kernel

theorem points (x : ℕ × ℕ) (hx : x∈endpoints 4) :
    0<x.2 ∧ (x.1*288<baseNum 4*x.2 ∨
      totalNum (rows 4) x.1 x.2≤slope 4*x.1*x.2) := by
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

end Swarm.BBFM7.BellmanExactBreakpoints.Cell4
