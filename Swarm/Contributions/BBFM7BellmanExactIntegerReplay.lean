import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Exact saturation endpoints for the signed carry Bellman budget.
The finite integer checks use a shared scale, verified row guards, and no rational gcd.
No upper bound on the physical count appears in the endpoint theorem. -/
namespace Swarm.BBFM7.BellmanExactBreakpoints

structure Row where
  s : ℕ
  v : ℕ
  c : ℕ
  b : ℕ

def scale : ℕ := 1000000

def uNum (r : Row) (p q : ℕ) : ℕ :=
  min (r.s*q) (r.c*p)+r.b*q
def vNum (r : Row) (p q : ℕ) : ℕ :=
  min (r.v*q) (r.c*p)+2*r.b*q
def sumUNum (rs : List Row) (p q : ℕ) : ℕ :=
  match rs with
  | [] => 0
  | r::rs => uNum r p q+sumUNum rs p q
def scoreNum (rs : List Row) (p q : ℕ) : ℕ :=
  match rs with
  | [] => 0
  | r::rs => uNum r p q*(vNum r p q+2*sumUNum rs p q-2*scale*q)+scoreNum rs p q
def baseScaled (rs : List Row) : ℕ := scale+(rs.map Row.b).sum+1
def totalNum (rs : List Row) (p q : ℕ) : ℕ :=
  (baseScaled rs*q)^2+scoreNum rs p q

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b
def capRow (Z w : ℕ) : Row :=
  let f := if w=1 then 32 else 1
  let g := if w=1 then 31 else 1
  let s := scale*w*f*(288^w+Z^w)
  let t := g*288^w
  ⟨ceilDiv s t,ceilDiv (2*s) t,
    ceilDiv (2*scale*Z^(w-1)) (288^(w-1)),
    ceilDiv (2*scale*w*Z^(2*w)) (288^(2*w))⟩
def boundaries : List ℕ := [0,4,9,19,41,56,66,75,83,90,96]
def witnesses : List ℕ := [284,393,396,344,408,406,381,367,360,358]
def left (j : ℕ) : ℕ := boundaries.getD j 0
def right (j : ℕ) : ℕ := boundaries.getD (j+1) 0
def witness (j : ℕ) : ℕ := witnesses.getD j 0
/-- Proposed rounded rows. They are justified by RowOK below; their
entries are never accepted just because an external program chose them. -/
def rows : ℕ → List Row
  | 0 => [⟨1046595,2093190,2000000,386⟩,
      ⟨2000386,4000772,27778,1⟩,
      ⟨4000001,8000001,6,1⟩,
      ⟨8000001,16000001,1,1⟩,
      ⟨16000001,32000001,1,1⟩,
      ⟨32000001,64000001,1,1⟩]
  | 1 => [⟨1064517,2129033,2000000,1954⟩,
      ⟨2001954,4003907,62500,4⟩,
      ⟨4000004,8000008,62,1⟩,
      ⟨8000001,16000001,1,1⟩,
      ⟨16000001,32000001,1,1⟩,
      ⟨32000001,64000001,1,1⟩]
  | 2 => [⟨1100359,2200717,2000000,8705⟩,
      ⟨2008705,4017410,131945,76⟩,
      ⟨4000076,8000152,575,1⟩,
      ⟨8000001,16000001,1,1⟩,
      ⟨16000001,32000001,1,1⟩,
      ⟨32000001,64000001,1,1⟩]
  | 3 => [⟨1179212,2358423,2000000,40534⟩,
      ⟨2040534,4081067,284723,1643⟩,
      ⟨4001643,8003286,5771,2⟩,
      ⟨8000002,16000003,3,1⟩,
      ⟨16000001,32000001,1,1⟩,
      ⟨32000001,64000001,1,1⟩]
  | 4 => [⟨1232975,2465950,2000000,75618⟩,
      ⟨2075618,4151235,388889,5718⟩,
      ⟨4005718,8011436,14704,17⟩,
      ⟨8000017,16000033,22,1⟩,
      ⟨16000001,32000001,1,1⟩,
      ⟨32000001,64000001,1,1⟩]
  | 5 => [⟨1268818,2537635,2000000,105035⟩,
      ⟨2105035,4210070,458334,11033⟩,
      ⟨4011033,8022065,24071,61⟩,
      ⟨8000061,16000122,67,1⟩,
      ⟨16000001,32000001,1,1⟩,
      ⟨32000001,64000001,1,1⟩]
  | 6 => [⟨1301076,2602151,2000000,135634⟩,
      ⟨2135634,4271268,520834,18397⟩,
      ⟨4018397,8036793,35322,170⟩,
      ⟨8000170,16000339,163,1⟩,
      ⟨16000001,32000001,1,1⟩,
      ⟨32000001,64000001,1,1⟩]
  | 7 => [⟨1329750,2659499,2000000,166113⟩,
      ⟨2166113,4332225,576389,27594⟩,
      ⟨4027594,8055187,47873,381⟩,
      ⟨8000381,16000762,331,1⟩,
      ⟨16000001,32000001,1,1⟩,
      ⟨32000001,64000001,1,1⟩]
  | 8 => [⟨1354839,2709678,2000000,195313⟩,
      ⟨2195313,4390625,625000,38147⟩,
      ⟨4038147,8076294,61036,728⟩,
      ⟨8000728,16001456,583,1⟩,
      ⟨16000001,32000001,1,1⟩,
      ⟨32000001,64000001,1,1⟩]
  | 9 => [⟨1376345,2752689,2000000,222223⟩,
      ⟨2222223,4444445,666667,49383⟩,
      ⟨4049383,8098766,74075,1220⟩,
      ⟨8001220,16002439,915,1⟩,
      ⟨16000001,32000001,1,1⟩,
      ⟨32000001,64000001,1,1⟩]
  | _ => []

/-- Denominator-cleared directed row guards, all multiplication only. -/
def RowOK (Z w : ℕ) (r : Row) : Prop :=
  let f := if w=1 then 32 else 1
  let g := if w=1 then 31 else 1
  let a := scale*w*f*(288^w+Z^w)
  let b := g*288^w
  a≤r.s*b ∧ 2*a≤r.v*b ∧
  2*scale*Z^(w-1)≤r.c*288^(w-1) ∧
  2*scale*w*Z^(2*w)≤r.b*288^(2*w)
def baseNum (j : ℕ) : ℕ := max (49*288) (2048*left j)
def slope (j : ℕ) : ℕ := 1000*(1000*(witness j)^2-1)
def endpoints (j : ℕ) : List (ℕ × ℕ) :=
  (baseNum j,288)::(rows j).flatMap (fun r => [(r.s,r.c),(r.v,r.c)])
def pointCheck (j : ℕ) (x : ℕ × ℕ) : Bool :=
  decide (0<x.2 ∧ (x.1*288<baseNum j*x.2 ∨
    totalNum (rows j) x.1 x.2≤ slope j*x.1*x.2))
def check (j : ℕ) : Bool := (endpoints j).all (pointCheck j)


/- Each certificate is a separate closed kernel computation on natural
numbers, not a single expanded arithmetic tactic over a full cell. -/

private theorem guard0_0 : RowOK (right 0) 1 ⟨1046595,2093190,2000000,386⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard0_1 : RowOK (right 0) 2 ⟨2000386,4000772,27778,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard0_2 : RowOK (right 0) 4 ⟨4000001,8000001,6,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard0_3 : RowOK (right 0) 8 ⟨8000001,16000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard0_4 : RowOK (right 0) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard0_5 : RowOK (right 0) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guards0 : List.Forall₂ (RowOK (right 0)) [1,2,4,8,16,32] (rows 0) :=
  .cons guard0_0 (.cons guard0_1 (.cons guard0_2 (.cons guard0_3 (.cons guard0_4 (.cons guard0_5 (.nil))))))

private theorem endpoint0_0 : pointCheck 0 (14112,288) = true := by
  decide +kernel

private theorem endpoint0_1 : pointCheck 0 (1046595,2000000) = true := by
  decide +kernel

private theorem endpoint0_2 : pointCheck 0 (2093190,2000000) = true := by
  decide +kernel

private theorem endpoint0_3 : pointCheck 0 (2000386,27778) = true := by
  decide +kernel

private theorem endpoint0_4 : pointCheck 0 (4000772,27778) = true := by
  decide +kernel

private theorem endpoint0_5 : pointCheck 0 (4000001,6) = true := by
  decide +kernel

private theorem endpoint0_6 : pointCheck 0 (8000001,6) = true := by
  decide +kernel

private theorem endpoint0_7 : pointCheck 0 (8000001,1) = true := by
  decide +kernel

private theorem endpoint0_8 : pointCheck 0 (16000001,1) = true := by
  decide +kernel

private theorem endpoint0_9 : pointCheck 0 (16000001,1) = true := by
  decide +kernel

private theorem endpoint0_10 : pointCheck 0 (32000001,1) = true := by
  decide +kernel

private theorem endpoint0_11 : pointCheck 0 (32000001,1) = true := by
  decide +kernel

private theorem endpoint0_12 : pointCheck 0 (64000001,1) = true := by
  decide +kernel

private theorem points0 (x : ℕ × ℕ) (hx : x∈endpoints 0) :
    0<x.2 ∧ (x.1*288<baseNum 0*x.2 ∨
      totalNum (rows 0) x.1 x.2≤ slope 0*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true endpoint0_0
  · exact of_decide_eq_true endpoint0_1
  · exact of_decide_eq_true endpoint0_2
  · exact of_decide_eq_true endpoint0_3
  · exact of_decide_eq_true endpoint0_4
  · exact of_decide_eq_true endpoint0_5
  · exact of_decide_eq_true endpoint0_6
  · exact of_decide_eq_true endpoint0_7
  · exact of_decide_eq_true endpoint0_8
  · exact of_decide_eq_true endpoint0_9
  · exact of_decide_eq_true endpoint0_10
  · exact of_decide_eq_true endpoint0_11
  · exact of_decide_eq_true endpoint0_12

private theorem guard1_0 : RowOK (right 1) 1 ⟨1064517,2129033,2000000,1954⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard1_1 : RowOK (right 1) 2 ⟨2001954,4003907,62500,4⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard1_2 : RowOK (right 1) 4 ⟨4000004,8000008,62,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard1_3 : RowOK (right 1) 8 ⟨8000001,16000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard1_4 : RowOK (right 1) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard1_5 : RowOK (right 1) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guards1 : List.Forall₂ (RowOK (right 1)) [1,2,4,8,16,32] (rows 1) :=
  .cons guard1_0 (.cons guard1_1 (.cons guard1_2 (.cons guard1_3 (.cons guard1_4 (.cons guard1_5 (.nil))))))

private theorem endpoint1_0 : pointCheck 1 (14112,288) = true := by
  decide +kernel

private theorem endpoint1_1 : pointCheck 1 (1064517,2000000) = true := by
  decide +kernel

private theorem endpoint1_2 : pointCheck 1 (2129033,2000000) = true := by
  decide +kernel

private theorem endpoint1_3 : pointCheck 1 (2001954,62500) = true := by
  decide +kernel

private theorem endpoint1_4 : pointCheck 1 (4003907,62500) = true := by
  decide +kernel

private theorem endpoint1_5 : pointCheck 1 (4000004,62) = true := by
  decide +kernel

private theorem endpoint1_6 : pointCheck 1 (8000008,62) = true := by
  decide +kernel

private theorem endpoint1_7 : pointCheck 1 (8000001,1) = true := by
  decide +kernel

private theorem endpoint1_8 : pointCheck 1 (16000001,1) = true := by
  decide +kernel

private theorem endpoint1_9 : pointCheck 1 (16000001,1) = true := by
  decide +kernel

private theorem endpoint1_10 : pointCheck 1 (32000001,1) = true := by
  decide +kernel

private theorem endpoint1_11 : pointCheck 1 (32000001,1) = true := by
  decide +kernel

private theorem endpoint1_12 : pointCheck 1 (64000001,1) = true := by
  decide +kernel

private theorem points1 (x : ℕ × ℕ) (hx : x∈endpoints 1) :
    0<x.2 ∧ (x.1*288<baseNum 1*x.2 ∨
      totalNum (rows 1) x.1 x.2≤ slope 1*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true endpoint1_0
  · exact of_decide_eq_true endpoint1_1
  · exact of_decide_eq_true endpoint1_2
  · exact of_decide_eq_true endpoint1_3
  · exact of_decide_eq_true endpoint1_4
  · exact of_decide_eq_true endpoint1_5
  · exact of_decide_eq_true endpoint1_6
  · exact of_decide_eq_true endpoint1_7
  · exact of_decide_eq_true endpoint1_8
  · exact of_decide_eq_true endpoint1_9
  · exact of_decide_eq_true endpoint1_10
  · exact of_decide_eq_true endpoint1_11
  · exact of_decide_eq_true endpoint1_12

private theorem guard2_0 : RowOK (right 2) 1 ⟨1100359,2200717,2000000,8705⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard2_1 : RowOK (right 2) 2 ⟨2008705,4017410,131945,76⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard2_2 : RowOK (right 2) 4 ⟨4000076,8000152,575,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard2_3 : RowOK (right 2) 8 ⟨8000001,16000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard2_4 : RowOK (right 2) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard2_5 : RowOK (right 2) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guards2 : List.Forall₂ (RowOK (right 2)) [1,2,4,8,16,32] (rows 2) :=
  .cons guard2_0 (.cons guard2_1 (.cons guard2_2 (.cons guard2_3 (.cons guard2_4 (.cons guard2_5 (.nil))))))

private theorem endpoint2_0 : pointCheck 2 (18432,288) = true := by
  decide +kernel

private theorem endpoint2_1 : pointCheck 2 (1100359,2000000) = true := by
  decide +kernel

private theorem endpoint2_2 : pointCheck 2 (2200717,2000000) = true := by
  decide +kernel

private theorem endpoint2_3 : pointCheck 2 (2008705,131945) = true := by
  decide +kernel

private theorem endpoint2_4 : pointCheck 2 (4017410,131945) = true := by
  decide +kernel

private theorem endpoint2_5 : pointCheck 2 (4000076,575) = true := by
  decide +kernel

private theorem endpoint2_6 : pointCheck 2 (8000152,575) = true := by
  decide +kernel

private theorem endpoint2_7 : pointCheck 2 (8000001,1) = true := by
  decide +kernel

private theorem endpoint2_8 : pointCheck 2 (16000001,1) = true := by
  decide +kernel

private theorem endpoint2_9 : pointCheck 2 (16000001,1) = true := by
  decide +kernel

private theorem endpoint2_10 : pointCheck 2 (32000001,1) = true := by
  decide +kernel

private theorem endpoint2_11 : pointCheck 2 (32000001,1) = true := by
  decide +kernel

private theorem endpoint2_12 : pointCheck 2 (64000001,1) = true := by
  decide +kernel

private theorem points2 (x : ℕ × ℕ) (hx : x∈endpoints 2) :
    0<x.2 ∧ (x.1*288<baseNum 2*x.2 ∨
      totalNum (rows 2) x.1 x.2≤ slope 2*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true endpoint2_0
  · exact of_decide_eq_true endpoint2_1
  · exact of_decide_eq_true endpoint2_2
  · exact of_decide_eq_true endpoint2_3
  · exact of_decide_eq_true endpoint2_4
  · exact of_decide_eq_true endpoint2_5
  · exact of_decide_eq_true endpoint2_6
  · exact of_decide_eq_true endpoint2_7
  · exact of_decide_eq_true endpoint2_8
  · exact of_decide_eq_true endpoint2_9
  · exact of_decide_eq_true endpoint2_10
  · exact of_decide_eq_true endpoint2_11
  · exact of_decide_eq_true endpoint2_12

private theorem guard3_0 : RowOK (right 3) 1 ⟨1179212,2358423,2000000,40534⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard3_1 : RowOK (right 3) 2 ⟨2040534,4081067,284723,1643⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard3_2 : RowOK (right 3) 4 ⟨4001643,8003286,5771,2⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard3_3 : RowOK (right 3) 8 ⟨8000002,16000003,3,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard3_4 : RowOK (right 3) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard3_5 : RowOK (right 3) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guards3 : List.Forall₂ (RowOK (right 3)) [1,2,4,8,16,32] (rows 3) :=
  .cons guard3_0 (.cons guard3_1 (.cons guard3_2 (.cons guard3_3 (.cons guard3_4 (.cons guard3_5 (.nil))))))

private theorem endpoint3_0 : pointCheck 3 (38912,288) = true := by
  decide +kernel

private theorem endpoint3_1 : pointCheck 3 (1179212,2000000) = true := by
  decide +kernel

private theorem endpoint3_2 : pointCheck 3 (2358423,2000000) = true := by
  decide +kernel

private theorem endpoint3_3 : pointCheck 3 (2040534,284723) = true := by
  decide +kernel

private theorem endpoint3_4 : pointCheck 3 (4081067,284723) = true := by
  decide +kernel

private theorem endpoint3_5 : pointCheck 3 (4001643,5771) = true := by
  decide +kernel

private theorem endpoint3_6 : pointCheck 3 (8003286,5771) = true := by
  decide +kernel

private theorem endpoint3_7 : pointCheck 3 (8000002,3) = true := by
  decide +kernel

private theorem endpoint3_8 : pointCheck 3 (16000003,3) = true := by
  decide +kernel

private theorem endpoint3_9 : pointCheck 3 (16000001,1) = true := by
  decide +kernel

private theorem endpoint3_10 : pointCheck 3 (32000001,1) = true := by
  decide +kernel

private theorem endpoint3_11 : pointCheck 3 (32000001,1) = true := by
  decide +kernel

private theorem endpoint3_12 : pointCheck 3 (64000001,1) = true := by
  decide +kernel

private theorem points3 (x : ℕ × ℕ) (hx : x∈endpoints 3) :
    0<x.2 ∧ (x.1*288<baseNum 3*x.2 ∨
      totalNum (rows 3) x.1 x.2≤ slope 3*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true endpoint3_0
  · exact of_decide_eq_true endpoint3_1
  · exact of_decide_eq_true endpoint3_2
  · exact of_decide_eq_true endpoint3_3
  · exact of_decide_eq_true endpoint3_4
  · exact of_decide_eq_true endpoint3_5
  · exact of_decide_eq_true endpoint3_6
  · exact of_decide_eq_true endpoint3_7
  · exact of_decide_eq_true endpoint3_8
  · exact of_decide_eq_true endpoint3_9
  · exact of_decide_eq_true endpoint3_10
  · exact of_decide_eq_true endpoint3_11
  · exact of_decide_eq_true endpoint3_12

private theorem guard4_0 : RowOK (right 4) 1 ⟨1232975,2465950,2000000,75618⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard4_1 : RowOK (right 4) 2 ⟨2075618,4151235,388889,5718⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard4_2 : RowOK (right 4) 4 ⟨4005718,8011436,14704,17⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard4_3 : RowOK (right 4) 8 ⟨8000017,16000033,22,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard4_4 : RowOK (right 4) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard4_5 : RowOK (right 4) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guards4 : List.Forall₂ (RowOK (right 4)) [1,2,4,8,16,32] (rows 4) :=
  .cons guard4_0 (.cons guard4_1 (.cons guard4_2 (.cons guard4_3 (.cons guard4_4 (.cons guard4_5 (.nil))))))

private theorem endpoint4_0 : pointCheck 4 (83968,288) = true := by
  decide +kernel

private theorem endpoint4_1 : pointCheck 4 (1232975,2000000) = true := by
  decide +kernel

private theorem endpoint4_2 : pointCheck 4 (2465950,2000000) = true := by
  decide +kernel

private theorem endpoint4_3 : pointCheck 4 (2075618,388889) = true := by
  decide +kernel

private theorem endpoint4_4 : pointCheck 4 (4151235,388889) = true := by
  decide +kernel

private theorem endpoint4_5 : pointCheck 4 (4005718,14704) = true := by
  decide +kernel

private theorem endpoint4_6 : pointCheck 4 (8011436,14704) = true := by
  decide +kernel

private theorem endpoint4_7 : pointCheck 4 (8000017,22) = true := by
  decide +kernel

private theorem endpoint4_8 : pointCheck 4 (16000033,22) = true := by
  decide +kernel

private theorem endpoint4_9 : pointCheck 4 (16000001,1) = true := by
  decide +kernel

private theorem endpoint4_10 : pointCheck 4 (32000001,1) = true := by
  decide +kernel

private theorem endpoint4_11 : pointCheck 4 (32000001,1) = true := by
  decide +kernel

private theorem endpoint4_12 : pointCheck 4 (64000001,1) = true := by
  decide +kernel

private theorem points4 (x : ℕ × ℕ) (hx : x∈endpoints 4) :
    0<x.2 ∧ (x.1*288<baseNum 4*x.2 ∨
      totalNum (rows 4) x.1 x.2≤ slope 4*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true endpoint4_0
  · exact of_decide_eq_true endpoint4_1
  · exact of_decide_eq_true endpoint4_2
  · exact of_decide_eq_true endpoint4_3
  · exact of_decide_eq_true endpoint4_4
  · exact of_decide_eq_true endpoint4_5
  · exact of_decide_eq_true endpoint4_6
  · exact of_decide_eq_true endpoint4_7
  · exact of_decide_eq_true endpoint4_8
  · exact of_decide_eq_true endpoint4_9
  · exact of_decide_eq_true endpoint4_10
  · exact of_decide_eq_true endpoint4_11
  · exact of_decide_eq_true endpoint4_12

private theorem guard5_0 : RowOK (right 5) 1 ⟨1268818,2537635,2000000,105035⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard5_1 : RowOK (right 5) 2 ⟨2105035,4210070,458334,11033⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard5_2 : RowOK (right 5) 4 ⟨4011033,8022065,24071,61⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard5_3 : RowOK (right 5) 8 ⟨8000061,16000122,67,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard5_4 : RowOK (right 5) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard5_5 : RowOK (right 5) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guards5 : List.Forall₂ (RowOK (right 5)) [1,2,4,8,16,32] (rows 5) :=
  .cons guard5_0 (.cons guard5_1 (.cons guard5_2 (.cons guard5_3 (.cons guard5_4 (.cons guard5_5 (.nil))))))

private theorem endpoint5_0 : pointCheck 5 (114688,288) = true := by
  decide +kernel

private theorem endpoint5_1 : pointCheck 5 (1268818,2000000) = true := by
  decide +kernel

private theorem endpoint5_2 : pointCheck 5 (2537635,2000000) = true := by
  decide +kernel

private theorem endpoint5_3 : pointCheck 5 (2105035,458334) = true := by
  decide +kernel

private theorem endpoint5_4 : pointCheck 5 (4210070,458334) = true := by
  decide +kernel

private theorem endpoint5_5 : pointCheck 5 (4011033,24071) = true := by
  decide +kernel

private theorem endpoint5_6 : pointCheck 5 (8022065,24071) = true := by
  decide +kernel

private theorem endpoint5_7 : pointCheck 5 (8000061,67) = true := by
  decide +kernel

private theorem endpoint5_8 : pointCheck 5 (16000122,67) = true := by
  decide +kernel

private theorem endpoint5_9 : pointCheck 5 (16000001,1) = true := by
  decide +kernel

private theorem endpoint5_10 : pointCheck 5 (32000001,1) = true := by
  decide +kernel

private theorem endpoint5_11 : pointCheck 5 (32000001,1) = true := by
  decide +kernel

private theorem endpoint5_12 : pointCheck 5 (64000001,1) = true := by
  decide +kernel

private theorem points5 (x : ℕ × ℕ) (hx : x∈endpoints 5) :
    0<x.2 ∧ (x.1*288<baseNum 5*x.2 ∨
      totalNum (rows 5) x.1 x.2≤ slope 5*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true endpoint5_0
  · exact of_decide_eq_true endpoint5_1
  · exact of_decide_eq_true endpoint5_2
  · exact of_decide_eq_true endpoint5_3
  · exact of_decide_eq_true endpoint5_4
  · exact of_decide_eq_true endpoint5_5
  · exact of_decide_eq_true endpoint5_6
  · exact of_decide_eq_true endpoint5_7
  · exact of_decide_eq_true endpoint5_8
  · exact of_decide_eq_true endpoint5_9
  · exact of_decide_eq_true endpoint5_10
  · exact of_decide_eq_true endpoint5_11
  · exact of_decide_eq_true endpoint5_12

private theorem guard6_0 : RowOK (right 6) 1 ⟨1301076,2602151,2000000,135634⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard6_1 : RowOK (right 6) 2 ⟨2135634,4271268,520834,18397⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard6_2 : RowOK (right 6) 4 ⟨4018397,8036793,35322,170⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard6_3 : RowOK (right 6) 8 ⟨8000170,16000339,163,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard6_4 : RowOK (right 6) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard6_5 : RowOK (right 6) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guards6 : List.Forall₂ (RowOK (right 6)) [1,2,4,8,16,32] (rows 6) :=
  .cons guard6_0 (.cons guard6_1 (.cons guard6_2 (.cons guard6_3 (.cons guard6_4 (.cons guard6_5 (.nil))))))

private theorem endpoint6_0 : pointCheck 6 (135168,288) = true := by
  decide +kernel

private theorem endpoint6_1 : pointCheck 6 (1301076,2000000) = true := by
  decide +kernel

private theorem endpoint6_2 : pointCheck 6 (2602151,2000000) = true := by
  decide +kernel

private theorem endpoint6_3 : pointCheck 6 (2135634,520834) = true := by
  decide +kernel

private theorem endpoint6_4 : pointCheck 6 (4271268,520834) = true := by
  decide +kernel

private theorem endpoint6_5 : pointCheck 6 (4018397,35322) = true := by
  decide +kernel

private theorem endpoint6_6 : pointCheck 6 (8036793,35322) = true := by
  decide +kernel

private theorem endpoint6_7 : pointCheck 6 (8000170,163) = true := by
  decide +kernel

private theorem endpoint6_8 : pointCheck 6 (16000339,163) = true := by
  decide +kernel

private theorem endpoint6_9 : pointCheck 6 (16000001,1) = true := by
  decide +kernel

private theorem endpoint6_10 : pointCheck 6 (32000001,1) = true := by
  decide +kernel

private theorem endpoint6_11 : pointCheck 6 (32000001,1) = true := by
  decide +kernel

private theorem endpoint6_12 : pointCheck 6 (64000001,1) = true := by
  decide +kernel

private theorem points6 (x : ℕ × ℕ) (hx : x∈endpoints 6) :
    0<x.2 ∧ (x.1*288<baseNum 6*x.2 ∨
      totalNum (rows 6) x.1 x.2≤ slope 6*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true endpoint6_0
  · exact of_decide_eq_true endpoint6_1
  · exact of_decide_eq_true endpoint6_2
  · exact of_decide_eq_true endpoint6_3
  · exact of_decide_eq_true endpoint6_4
  · exact of_decide_eq_true endpoint6_5
  · exact of_decide_eq_true endpoint6_6
  · exact of_decide_eq_true endpoint6_7
  · exact of_decide_eq_true endpoint6_8
  · exact of_decide_eq_true endpoint6_9
  · exact of_decide_eq_true endpoint6_10
  · exact of_decide_eq_true endpoint6_11
  · exact of_decide_eq_true endpoint6_12

private theorem guard7_0 : RowOK (right 7) 1 ⟨1329750,2659499,2000000,166113⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard7_1 : RowOK (right 7) 2 ⟨2166113,4332225,576389,27594⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard7_2 : RowOK (right 7) 4 ⟨4027594,8055187,47873,381⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard7_3 : RowOK (right 7) 8 ⟨8000381,16000762,331,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard7_4 : RowOK (right 7) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard7_5 : RowOK (right 7) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guards7 : List.Forall₂ (RowOK (right 7)) [1,2,4,8,16,32] (rows 7) :=
  .cons guard7_0 (.cons guard7_1 (.cons guard7_2 (.cons guard7_3 (.cons guard7_4 (.cons guard7_5 (.nil))))))

private theorem endpoint7_0 : pointCheck 7 (153600,288) = true := by
  decide +kernel

private theorem endpoint7_1 : pointCheck 7 (1329750,2000000) = true := by
  decide +kernel

private theorem endpoint7_2 : pointCheck 7 (2659499,2000000) = true := by
  decide +kernel

private theorem endpoint7_3 : pointCheck 7 (2166113,576389) = true := by
  decide +kernel

private theorem endpoint7_4 : pointCheck 7 (4332225,576389) = true := by
  decide +kernel

private theorem endpoint7_5 : pointCheck 7 (4027594,47873) = true := by
  decide +kernel

private theorem endpoint7_6 : pointCheck 7 (8055187,47873) = true := by
  decide +kernel

private theorem endpoint7_7 : pointCheck 7 (8000381,331) = true := by
  decide +kernel

private theorem endpoint7_8 : pointCheck 7 (16000762,331) = true := by
  decide +kernel

private theorem endpoint7_9 : pointCheck 7 (16000001,1) = true := by
  decide +kernel

private theorem endpoint7_10 : pointCheck 7 (32000001,1) = true := by
  decide +kernel

private theorem endpoint7_11 : pointCheck 7 (32000001,1) = true := by
  decide +kernel

private theorem endpoint7_12 : pointCheck 7 (64000001,1) = true := by
  decide +kernel

private theorem points7 (x : ℕ × ℕ) (hx : x∈endpoints 7) :
    0<x.2 ∧ (x.1*288<baseNum 7*x.2 ∨
      totalNum (rows 7) x.1 x.2≤ slope 7*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true endpoint7_0
  · exact of_decide_eq_true endpoint7_1
  · exact of_decide_eq_true endpoint7_2
  · exact of_decide_eq_true endpoint7_3
  · exact of_decide_eq_true endpoint7_4
  · exact of_decide_eq_true endpoint7_5
  · exact of_decide_eq_true endpoint7_6
  · exact of_decide_eq_true endpoint7_7
  · exact of_decide_eq_true endpoint7_8
  · exact of_decide_eq_true endpoint7_9
  · exact of_decide_eq_true endpoint7_10
  · exact of_decide_eq_true endpoint7_11
  · exact of_decide_eq_true endpoint7_12

private theorem guard8_0 : RowOK (right 8) 1 ⟨1354839,2709678,2000000,195313⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard8_1 : RowOK (right 8) 2 ⟨2195313,4390625,625000,38147⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard8_2 : RowOK (right 8) 4 ⟨4038147,8076294,61036,728⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard8_3 : RowOK (right 8) 8 ⟨8000728,16001456,583,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard8_4 : RowOK (right 8) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard8_5 : RowOK (right 8) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guards8 : List.Forall₂ (RowOK (right 8)) [1,2,4,8,16,32] (rows 8) :=
  .cons guard8_0 (.cons guard8_1 (.cons guard8_2 (.cons guard8_3 (.cons guard8_4 (.cons guard8_5 (.nil))))))

private theorem endpoint8_0 : pointCheck 8 (169984,288) = true := by
  decide +kernel

private theorem endpoint8_1 : pointCheck 8 (1354839,2000000) = true := by
  decide +kernel

private theorem endpoint8_2 : pointCheck 8 (2709678,2000000) = true := by
  decide +kernel

private theorem endpoint8_3 : pointCheck 8 (2195313,625000) = true := by
  decide +kernel

private theorem endpoint8_4 : pointCheck 8 (4390625,625000) = true := by
  decide +kernel

private theorem endpoint8_5 : pointCheck 8 (4038147,61036) = true := by
  decide +kernel

private theorem endpoint8_6 : pointCheck 8 (8076294,61036) = true := by
  decide +kernel

private theorem endpoint8_7 : pointCheck 8 (8000728,583) = true := by
  decide +kernel

private theorem endpoint8_8 : pointCheck 8 (16001456,583) = true := by
  decide +kernel

private theorem endpoint8_9 : pointCheck 8 (16000001,1) = true := by
  decide +kernel

private theorem endpoint8_10 : pointCheck 8 (32000001,1) = true := by
  decide +kernel

private theorem endpoint8_11 : pointCheck 8 (32000001,1) = true := by
  decide +kernel

private theorem endpoint8_12 : pointCheck 8 (64000001,1) = true := by
  decide +kernel

private theorem points8 (x : ℕ × ℕ) (hx : x∈endpoints 8) :
    0<x.2 ∧ (x.1*288<baseNum 8*x.2 ∨
      totalNum (rows 8) x.1 x.2≤ slope 8*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true endpoint8_0
  · exact of_decide_eq_true endpoint8_1
  · exact of_decide_eq_true endpoint8_2
  · exact of_decide_eq_true endpoint8_3
  · exact of_decide_eq_true endpoint8_4
  · exact of_decide_eq_true endpoint8_5
  · exact of_decide_eq_true endpoint8_6
  · exact of_decide_eq_true endpoint8_7
  · exact of_decide_eq_true endpoint8_8
  · exact of_decide_eq_true endpoint8_9
  · exact of_decide_eq_true endpoint8_10
  · exact of_decide_eq_true endpoint8_11
  · exact of_decide_eq_true endpoint8_12

private theorem guard9_0 : RowOK (right 9) 1 ⟨1376345,2752689,2000000,222223⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard9_1 : RowOK (right 9) 2 ⟨2222223,4444445,666667,49383⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard9_2 : RowOK (right 9) 4 ⟨4049383,8098766,74075,1220⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard9_3 : RowOK (right 9) 8 ⟨8001220,16002439,915,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard9_4 : RowOK (right 9) 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guard9_5 : RowOK (right 9) 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem guards9 : List.Forall₂ (RowOK (right 9)) [1,2,4,8,16,32] (rows 9) :=
  .cons guard9_0 (.cons guard9_1 (.cons guard9_2 (.cons guard9_3 (.cons guard9_4 (.cons guard9_5 (.nil))))))

private theorem endpoint9_0 : pointCheck 9 (184320,288) = true := by
  decide +kernel

private theorem endpoint9_1 : pointCheck 9 (1376345,2000000) = true := by
  decide +kernel

private theorem endpoint9_2 : pointCheck 9 (2752689,2000000) = true := by
  decide +kernel

private theorem endpoint9_3 : pointCheck 9 (2222223,666667) = true := by
  decide +kernel

private theorem endpoint9_4 : pointCheck 9 (4444445,666667) = true := by
  decide +kernel

private theorem endpoint9_5 : pointCheck 9 (4049383,74075) = true := by
  decide +kernel

private theorem endpoint9_6 : pointCheck 9 (8098766,74075) = true := by
  decide +kernel

private theorem endpoint9_7 : pointCheck 9 (8001220,915) = true := by
  decide +kernel

private theorem endpoint9_8 : pointCheck 9 (16002439,915) = true := by
  decide +kernel

private theorem endpoint9_9 : pointCheck 9 (16000001,1) = true := by
  decide +kernel

private theorem endpoint9_10 : pointCheck 9 (32000001,1) = true := by
  decide +kernel

private theorem endpoint9_11 : pointCheck 9 (32000001,1) = true := by
  decide +kernel

private theorem endpoint9_12 : pointCheck 9 (64000001,1) = true := by
  decide +kernel

private theorem points9 (x : ℕ × ℕ) (hx : x∈endpoints 9) :
    0<x.2 ∧ (x.1*288<baseNum 9*x.2 ∨
      totalNum (rows 9) x.1 x.2≤ slope 9*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true endpoint9_0
  · exact of_decide_eq_true endpoint9_1
  · exact of_decide_eq_true endpoint9_2
  · exact of_decide_eq_true endpoint9_3
  · exact of_decide_eq_true endpoint9_4
  · exact of_decide_eq_true endpoint9_5
  · exact of_decide_eq_true endpoint9_6
  · exact of_decide_eq_true endpoint9_7
  · exact of_decide_eq_true endpoint9_8
  · exact of_decide_eq_true endpoint9_9
  · exact of_decide_eq_true endpoint9_10
  · exact of_decide_eq_true endpoint9_11
  · exact of_decide_eq_true endpoint9_12

theorem row_guards (j : ℕ) (hj : j < 10) :
    List.Forall₂ (RowOK (right j)) [1,2,4,8,16,32] (rows j) := by
  interval_cases j <;> first
    | exact guards0
    | exact guards1
    | exact guards2
    | exact guards3
    | exact guards4
    | exact guards5
    | exact guards6
    | exact guards7
    | exact guards8
    | exact guards9

theorem points_checked (j : ℕ) (hj : j < 10) (x : ℕ × ℕ) (hx : x∈endpoints j) :
    0<x.2 ∧ (x.1*288<baseNum j*x.2 ∨
      totalNum (rows j) x.1 x.2≤ slope j*x.1*x.2) := by
  interval_cases j <;> first
    | exact points0 x hx
    | exact points1 x hx
    | exact points2 x hx
    | exact points3 x hx
    | exact points4 x hx
    | exact points5 x hx
    | exact points6 x hx
    | exact points7 x hx
    | exact points8 x hx
    | exact points9 x hx

theorem checked (j : ℕ) (hj : j < 10) : check j = true := by
  unfold check
  apply List.all_eq_true.mpr
  intro x hx
  unfold pointCheck
  exact decide_eq_true (points_checked j hj x hx)

end Swarm.BBFM7.BellmanExactBreakpoints

#print axioms Swarm.BBFM7.BellmanExactBreakpoints.checked
