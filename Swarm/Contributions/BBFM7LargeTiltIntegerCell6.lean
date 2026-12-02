import Swarm.Contributions.BBFM7LargeTiltIntegerData

/-! One physical cell; each closed decision is independently kernel-reduced. -/
namespace Swarm.BBFM7.BellmanExactBreakpoints

private theorem row_6_0 : RowOK (right 6) 1 ⟨1301076,2602151,2000000,135634⟩ := by
  unfold RowOK
  decide

private theorem row_6_1 : RowOK (right 6) 2 ⟨2135634,4271268,520834,18397⟩ := by
  unfold RowOK
  decide

private theorem row_6_2 : RowOK (right 6) 4 ⟨4018397,8036793,35322,170⟩ := by
  unfold RowOK
  decide

private theorem row_6_3 : RowOK (right 6) 8 ⟨8000170,16000339,163,1⟩ := by
  unfold RowOK
  decide

private theorem row_6_4 : RowOK (right 6) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  decide

private theorem row_6_5 : RowOK (right 6) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  decide

theorem rowGuards6 : List.Forall₂ (RowOK (right 6)) [1,2,4,8,16,32] (rows 6) :=
  (.cons row_6_0 (.cons row_6_1 (.cons row_6_2 (.cons row_6_3 (.cons row_6_4 (.cons row_6_5 .nil))))))

private theorem point_6_0 :
    0 < (288 : ℕ) ∧ ((baseNum 6)*288 < baseNum 6*288 ∨
      totalNum (rows 6) (baseNum 6) 288 ≤ slope 6*(baseNum 6)*288) := by
  decide

private theorem point_6_1 :
    0 < (2000000 : ℕ) ∧ (1301076*288 < baseNum 6*2000000 ∨
      totalNum (rows 6) 1301076 2000000 ≤ slope 6*1301076*2000000) := by
  decide

private theorem point_6_2 :
    0 < (2000000 : ℕ) ∧ (2602151*288 < baseNum 6*2000000 ∨
      totalNum (rows 6) 2602151 2000000 ≤ slope 6*2602151*2000000) := by
  decide

private theorem point_6_3 :
    0 < (520834 : ℕ) ∧ (2135634*288 < baseNum 6*520834 ∨
      totalNum (rows 6) 2135634 520834 ≤ slope 6*2135634*520834) := by
  decide

private theorem point_6_4 :
    0 < (520834 : ℕ) ∧ (4271268*288 < baseNum 6*520834 ∨
      totalNum (rows 6) 4271268 520834 ≤ slope 6*4271268*520834) := by
  decide

private theorem point_6_5 :
    0 < (35322 : ℕ) ∧ (4018397*288 < baseNum 6*35322 ∨
      totalNum (rows 6) 4018397 35322 ≤ slope 6*4018397*35322) := by
  decide

private theorem point_6_6 :
    0 < (35322 : ℕ) ∧ (8036793*288 < baseNum 6*35322 ∨
      totalNum (rows 6) 8036793 35322 ≤ slope 6*8036793*35322) := by
  decide

private theorem point_6_7 :
    0 < (163 : ℕ) ∧ (8000170*288 < baseNum 6*163 ∨
      totalNum (rows 6) 8000170 163 ≤ slope 6*8000170*163) := by
  decide

private theorem point_6_8 :
    0 < (163 : ℕ) ∧ (16000339*288 < baseNum 6*163 ∨
      totalNum (rows 6) 16000339 163 ≤ slope 6*16000339*163) := by
  decide

private theorem point_6_9 :
    0 < (1 : ℕ) ∧ (16000001*288 < baseNum 6*1 ∨
      totalNum (rows 6) 16000001 1 ≤ slope 6*16000001*1) := by
  decide

private theorem point_6_10 :
    0 < (1 : ℕ) ∧ (32000001*288 < baseNum 6*1 ∨
      totalNum (rows 6) 32000001 1 ≤ slope 6*32000001*1) := by
  decide

private theorem point_6_11 :
    0 < (1 : ℕ) ∧ (32000001*288 < baseNum 6*1 ∨
      totalNum (rows 6) 32000001 1 ≤ slope 6*32000001*1) := by
  decide

private theorem point_6_12 :
    0 < (1 : ℕ) ∧ (64000001*288 < baseNum 6*1 ∨
      totalNum (rows 6) 64000001 1 ≤ slope 6*64000001*1) := by
  decide

theorem points6 (x : ℕ × ℕ) (hx : x ∈ endpoints 6) :
    0 < x.2 ∧ (x.1*288 < baseNum 6*x.2 ∨
      totalNum (rows 6) x.1 x.2 ≤ slope 6*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point_6_0
  · exact point_6_1
  · exact point_6_2
  · exact point_6_3
  · exact point_6_4
  · exact point_6_5
  · exact point_6_6
  · exact point_6_7
  · exact point_6_8
  · exact point_6_9
  · exact point_6_10
  · exact point_6_11
  · exact point_6_12

end Swarm.BBFM7.BellmanExactBreakpoints
