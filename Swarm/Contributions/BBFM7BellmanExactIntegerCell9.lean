import Swarm.Contributions.BBFM7BellmanExactIntegerData

namespace Swarm.BBFM7.BellmanExactBreakpoints.Cell9

/-! Each of these decisions checks one closed integer proposition in the kernel.
No new witness, cell, or rounding constant is introduced. -/
set_option maxRecDepth 10000

private theorem row_0 : RowOK (right 9) 1 ⟨1376345,2752689,2000000,222223⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_1 : RowOK (right 9) 2 ⟨2222223,4444445,666667,49383⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_2 : RowOK (right 9) 4 ⟨4049383,8098766,74075,1220⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_3 : RowOK (right 9) 8 ⟨8001220,16002439,915,1⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_4 : RowOK (right 9) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  decide +kernel

private theorem row_5 : RowOK (right 9) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  decide +kernel

theorem row_guards : List.Forall₂ (RowOK (right 9)) [1,2,4,8,16,32] (rows 9) :=
  .cons row_0 (.cons row_1 (.cons row_2 (.cons row_3 (.cons row_4 (.cons row_5 (.nil))))))

private theorem point_0 :
    0 < (288:ℕ) ∧ ((184320:ℕ)*288 < baseNum 9*288 ∨
      totalNum (rows 9) 184320 288 ≤ slope 9*184320*288) := by
  decide +kernel

private theorem point_1 :
    0 < (2000000:ℕ) ∧ ((1376345:ℕ)*288 < baseNum 9*2000000 ∨
      totalNum (rows 9) 1376345 2000000 ≤ slope 9*1376345*2000000) := by
  decide +kernel

private theorem point_2 :
    0 < (2000000:ℕ) ∧ ((2752689:ℕ)*288 < baseNum 9*2000000 ∨
      totalNum (rows 9) 2752689 2000000 ≤ slope 9*2752689*2000000) := by
  decide +kernel

private theorem point_3 :
    0 < (666667:ℕ) ∧ ((2222223:ℕ)*288 < baseNum 9*666667 ∨
      totalNum (rows 9) 2222223 666667 ≤ slope 9*2222223*666667) := by
  decide +kernel

private theorem point_4 :
    0 < (666667:ℕ) ∧ ((4444445:ℕ)*288 < baseNum 9*666667 ∨
      totalNum (rows 9) 4444445 666667 ≤ slope 9*4444445*666667) := by
  decide +kernel

private theorem point_5 :
    0 < (74075:ℕ) ∧ ((4049383:ℕ)*288 < baseNum 9*74075 ∨
      totalNum (rows 9) 4049383 74075 ≤ slope 9*4049383*74075) := by
  decide +kernel

private theorem point_6 :
    0 < (74075:ℕ) ∧ ((8098766:ℕ)*288 < baseNum 9*74075 ∨
      totalNum (rows 9) 8098766 74075 ≤ slope 9*8098766*74075) := by
  decide +kernel

private theorem point_7 :
    0 < (915:ℕ) ∧ ((8001220:ℕ)*288 < baseNum 9*915 ∨
      totalNum (rows 9) 8001220 915 ≤ slope 9*8001220*915) := by
  decide +kernel

private theorem point_8 :
    0 < (915:ℕ) ∧ ((16002439:ℕ)*288 < baseNum 9*915 ∨
      totalNum (rows 9) 16002439 915 ≤ slope 9*16002439*915) := by
  decide +kernel

private theorem point_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 9*1 ∨
      totalNum (rows 9) 16000001 1 ≤ slope 9*16000001*1) := by
  decide +kernel

private theorem point_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 9*1 ∨
      totalNum (rows 9) 32000001 1 ≤ slope 9*32000001*1) := by
  decide +kernel

private theorem point_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 9*1 ∨
      totalNum (rows 9) 32000001 1 ≤ slope 9*32000001*1) := by
  decide +kernel

private theorem point_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 9*1 ∨
      totalNum (rows 9) 64000001 1 ≤ slope 9*64000001*1) := by
  decide +kernel

theorem points (x : ℕ × ℕ) (hx : x∈endpoints 9) :
    0<x.2 ∧ (x.1*288<baseNum 9*x.2 ∨
      totalNum (rows 9) x.1 x.2≤slope 9*x.1*x.2) := by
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

end Swarm.BBFM7.BellmanExactBreakpoints.Cell9
