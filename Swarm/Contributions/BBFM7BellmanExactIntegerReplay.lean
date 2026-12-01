import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic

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
    totalNum (rows j) x.1 x.2≤slope j*x.1*x.2))
def check (j : ℕ) : Bool := (endpoints j).all (pointCheck j)


private theorem row_guard_0_0 : RowOK 4 1 ⟨1046595,2093190,2000000,386⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_0_1 : RowOK 4 2 ⟨2000386,4000772,27778,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_0_2 : RowOK 4 4 ⟨4000001,8000001,6,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_0_3 : RowOK 4 8 ⟨8000001,16000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_0_4 : RowOK 4 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_0_5 : RowOK 4 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guards_0 : List.Forall₂ (RowOK (right 0)) [1,2,4,8,16,32] (rows 0) :=
  (.cons row_guard_0_0 (.cons row_guard_0_1 (.cons row_guard_0_2 (.cons row_guard_0_3 (.cons row_guard_0_4 (.cons row_guard_0_5 .nil))))))

set_option maxRecDepth 10000 in
private theorem point_0_0 :
    0 < (288:ℕ) ∧ ((14112:ℕ)*288 < baseNum 0*288 ∨
      totalNum (rows 0) 14112 288 ≤ slope 0*14112*288) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 0) 14112 288 = 327648062483417088 := by rfl
    _ ≤ slope 0*14112*288 := by
      change (327648062483417088:ℕ) ≤ 327806627871744000
      norm_num

private theorem point_0_1 :
    0 < (2000000:ℕ) ∧ ((1046595:ℕ)*288 < baseNum 0*2000000 ∨
      totalNum (rows 0) 1046595 2000000 ≤ slope 0*1046595*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (301419360:ℕ) < 28224000000
  norm_num

private theorem point_0_2 :
    0 < (2000000:ℕ) ∧ ((2093190:ℕ)*288 < baseNum 0*2000000 ∨
      totalNum (rows 0) 2093190 2000000 ≤ slope 0*2093190*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (602838720:ℕ) < 28224000000
  norm_num

set_option maxRecDepth 10000 in
private theorem point_0_3 :
    0 < (27778:ℕ) ∧ ((2000386:ℕ)*288 < baseNum 0*27778 ∨
      totalNum (rows 0) 2000386 27778 ≤ slope 0*2000386*27778) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 0) 2000386 27778 = 4083896818678507233712 := by rfl
    _ ≤ slope 0*2000386*27778 := by
      change (4083896818678507233712:ℕ) ≤ 4481789498907325692000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_0_4 :
    0 < (27778:ℕ) ∧ ((4000772:ℕ)*288 < baseNum 0*27778 ∨
      totalNum (rows 0) 4000772 27778 ≤ slope 0*4000772*27778) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 0) 4000772 27778 = 7174606970790977488392 := by rfl
    _ ≤ slope 0*4000772*27778 := by
      change (7174606970790977488392:ℕ) ≤ 8963578997814651384000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_0_5 :
    0 < (6:ℕ) ∧ ((4000001:ℕ)*288 < baseNum 0*6 ∨
      totalNum (rows 0) 4000001 6 ≤ slope 0*4000001*6) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 0) 4000001 6 = 2546914203586772 := by rfl
    _ ≤ slope 0*4000001*6 := by
      change (2546914203586772:ℕ) ≤ 1935744459935994000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_0_6 :
    0 < (6:ℕ) ∧ ((8000001:ℕ)*288 < baseNum 0*6 ∨
      totalNum (rows 0) 8000001 6 ≤ slope 0*8000001*6) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 0) 8000001 6 = 4425736267586772 := by rfl
    _ ≤ slope 0*8000001*6 := by
      change (4425736267586772:ℕ) ≤ 3871488435935994000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_0_7 :
    0 < (1:ℕ) ∧ ((8000001:ℕ)*288 < baseNum 0*1 ∨
      totalNum (rows 0) 8000001 1 ≤ slope 0*8000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 0) 8000001 1 = 923943342003178 := by rfl
    _ ≤ slope 0*8000001*1 := by
      change (923943342003178:ℕ) ≤ 645248072655999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_0_8 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 0*1 ∨
      totalNum (rows 0) 16000001 1 ≤ slope 0*16000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 0) 16000001 1 = 2205459406003178 := by rfl
    _ ≤ slope 0*16000001*1 := by
      change (2205459406003178:ℕ) ≤ 1290496064655999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_0_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 0*1 ∨
      totalNum (rows 0) 16000001 1 ≤ slope 0*16000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 0) 16000001 1 = 2205459406003178 := by rfl
    _ ≤ slope 0*16000001*1 := by
      change (2205459406003178:ℕ) ≤ 1290496064655999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_0_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 0*1 ∨
      totalNum (rows 0) 32000001 1 ≤ slope 0*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 0) 32000001 1 = 4190975486003178 := by rfl
    _ ≤ slope 0*32000001*1 := by
      change (4190975486003178:ℕ) ≤ 2580992048655999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_0_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 0*1 ∨
      totalNum (rows 0) 32000001 1 ≤ slope 0*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 0) 32000001 1 = 4190975486003178 := by rfl
    _ ≤ slope 0*32000001*1 := by
      change (4190975486003178:ℕ) ≤ 2580992048655999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_0_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 0*1 ∨
      totalNum (rows 0) 64000001 1 ≤ slope 0*64000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 0) 64000001 1 = 5214975550003178 := by rfl
    _ ≤ slope 0*64000001*1 := by
      change (5214975550003178:ℕ) ≤ 5161984016655999000
      norm_num

private theorem points0 (x : ℕ × ℕ) (hx : x∈endpoints 0) :
    0<x.2 ∧ (x.1*288<baseNum 0*x.2 ∨
      totalNum (rows 0) x.1 x.2≤slope 0*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point_0_0
  · exact point_0_1
  · exact point_0_2
  · exact point_0_3
  · exact point_0_4
  · exact point_0_5
  · exact point_0_6
  · exact point_0_7
  · exact point_0_8
  · exact point_0_9
  · exact point_0_10
  · exact point_0_11
  · exact point_0_12

private theorem row_guard_1_0 : RowOK 9 1 ⟨1064517,2129033,2000000,1954⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_1_1 : RowOK 9 2 ⟨2001954,4003907,62500,4⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_1_2 : RowOK 9 4 ⟨4000004,8000008,62,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_1_3 : RowOK 9 8 ⟨8000001,16000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_1_4 : RowOK 9 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_1_5 : RowOK 9 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guards_1 : List.Forall₂ (RowOK (right 1)) [1,2,4,8,16,32] (rows 1) :=
  (.cons row_guard_1_0 (.cons row_guard_1_1 (.cons row_guard_1_2 (.cons row_guard_1_3 (.cons row_guard_1_4 (.cons row_guard_1_5 .nil))))))

set_option maxRecDepth 10000 in
private theorem point_1_0 :
    0 < (288:ℕ) ∧ ((14112:ℕ)*288 < baseNum 1*288 ∨
      totalNum (rows 1) 14112 288 ≤ slope 1*14112*288) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 1) 14112 288 = 627258584241358848 := by rfl
    _ ≤ slope 1*14112*288 := by
      change (627258584241358848:ℕ) ≤ 627720270879744000
      norm_num

private theorem point_1_1 :
    0 < (2000000:ℕ) ∧ ((1064517:ℕ)*288 < baseNum 1*2000000 ∨
      totalNum (rows 1) 1064517 2000000 ≤ slope 1*1064517*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (306580896:ℕ) < 28224000000
  norm_num

private theorem point_1_2 :
    0 < (2000000:ℕ) ∧ ((2129033:ℕ)*288 < baseNum 1*2000000 ∨
      totalNum (rows 1) 2129033 2000000 ≤ slope 1*2129033*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (613161504:ℕ) < 28224000000
  norm_num

private theorem point_1_3 :
    0 < (62500:ℕ) ∧ ((2001954:ℕ)*288 < baseNum 1*62500 ∨
      totalNum (rows 1) 2001954 62500 ≤ slope 1*2001954*62500) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (576562752:ℕ) < 882000000
  norm_num

set_option maxRecDepth 10000 in
private theorem point_1_4 :
    0 < (62500:ℕ) ∧ ((4003907:ℕ)*288 < baseNum 1*62500 ∨
      totalNum (rows 1) 4003907 62500 ≤ slope 1*4003907*62500) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 1) 4003907 62500 = 36926173254181149375000 := by rfl
    _ ≤ slope 1*4003907*62500 := by
      change (36926173254181149375000:ℕ) ≤ 38649964264943312500000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_1_5 :
    0 < (62:ℕ) ∧ ((4000004:ℕ)*288 < baseNum 1*62 ∨
      totalNum (rows 1) 4000004 62 ≤ slope 1*4000004*62) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 1) 4000004 62 = 171869973392730232 := by rfl
    _ ≤ slope 1*4000004*62 := by
      change (171869973392730232:ℕ) ≤ 38303390055351752000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_1_6 :
    0 < (62:ℕ) ∧ ((8000008:ℕ)*288 < baseNum 1*62 ∨
      totalNum (rows 1) 8000008 62 ≤ slope 1*8000008*62) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 1) 8000008 62 = 243891952086636904 := by rfl
    _ ≤ slope 1*8000008*62 := by
      change (243891952086636904:ℕ) ≤ 76606780110703504000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_1_7 :
    0 < (1:ℕ) ∧ ((8000001:ℕ)*288 < baseNum 1*1 ∨
      totalNum (rows 1) 8000001 1 ≤ slope 1*8000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 1) 8000001 1 = 925260271046176 := by rfl
    _ ≤ slope 1*8000001*1 := by
      change (925260271046176:ℕ) ≤ 1235592146448999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_1_8 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 1*1 ∨
      totalNum (rows 1) 16000001 1 ≤ slope 1*16000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 1) 16000001 1 = 2207450383046176 := by rfl
    _ ≤ slope 1*16000001*1 := by
      change (2207450383046176:ℕ) ≤ 2471184138448999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_1_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 1*1 ∨
      totalNum (rows 1) 16000001 1 ≤ slope 1*16000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 1) 16000001 1 = 2207450383046176 := by rfl
    _ ≤ slope 1*16000001*1 := by
      change (2207450383046176:ℕ) ≤ 2471184138448999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_1_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 1*1 ∨
      totalNum (rows 1) 32000001 1 ≤ slope 1*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 1) 32000001 1 = 4193640511046176 := by rfl
    _ ≤ slope 1*32000001*1 := by
      change (4193640511046176:ℕ) ≤ 4942368122448999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_1_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 1*1 ∨
      totalNum (rows 1) 32000001 1 ≤ slope 1*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 1) 32000001 1 = 4193640511046176 := by rfl
    _ ≤ slope 1*32000001*1 := by
      change (4193640511046176:ℕ) ≤ 4942368122448999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_1_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 1*1 ∨
      totalNum (rows 1) 64000001 1 ≤ slope 1*64000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 1) 64000001 1 = 5217640575046176 := by rfl
    _ ≤ slope 1*64000001*1 := by
      change (5217640575046176:ℕ) ≤ 9884736090448999000
      norm_num

private theorem points1 (x : ℕ × ℕ) (hx : x∈endpoints 1) :
    0<x.2 ∧ (x.1*288<baseNum 1*x.2 ∨
      totalNum (rows 1) x.1 x.2≤slope 1*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point_1_0
  · exact point_1_1
  · exact point_1_2
  · exact point_1_3
  · exact point_1_4
  · exact point_1_5
  · exact point_1_6
  · exact point_1_7
  · exact point_1_8
  · exact point_1_9
  · exact point_1_10
  · exact point_1_11
  · exact point_1_12

private theorem row_guard_2_0 : RowOK 19 1 ⟨1100359,2200717,2000000,8705⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_2_1 : RowOK 19 2 ⟨2008705,4017410,131945,76⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_2_2 : RowOK 19 4 ⟨4000076,8000152,575,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_2_3 : RowOK 19 8 ⟨8000001,16000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_2_4 : RowOK 19 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_2_5 : RowOK 19 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guards_2 : List.Forall₂ (RowOK (right 2)) [1,2,4,8,16,32] (rows 2) :=
  (.cons row_guard_2_0 (.cons row_guard_2_1 (.cons row_guard_2_2 (.cons row_guard_2_3 (.cons row_guard_2_4 (.cons row_guard_2_5 .nil))))))

set_option maxRecDepth 10000 in
private theorem point_2_0 :
    0 < (288:ℕ) ∧ ((18432:ℕ)*288 < baseNum 2*288 ∨
      totalNum (rows 2) 18432 288 ≤ slope 2*18432*288) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 2) 18432 288 = 829343385008510976 := by rfl
    _ ≤ slope 2*18432*288 := by
      change (829343385008510976:ℕ) ≤ 832444558147584000
      norm_num

private theorem point_2_1 :
    0 < (2000000:ℕ) ∧ ((1100359:ℕ)*288 < baseNum 2*2000000 ∨
      totalNum (rows 2) 1100359 2000000 ≤ slope 2*1100359*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (316903392:ℕ) < 36864000000
  norm_num

private theorem point_2_2 :
    0 < (2000000:ℕ) ∧ ((2200717:ℕ)*288 < baseNum 2*2000000 ∨
      totalNum (rows 2) 2200717 2000000 ≤ slope 2*2200717*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (633806496:ℕ) < 36864000000
  norm_num

private theorem point_2_3 :
    0 < (131945:ℕ) ∧ ((2008705:ℕ)*288 < baseNum 2*131945 ∨
      totalNum (rows 2) 2008705 131945 ≤ slope 2*2008705*131945) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (578507040:ℕ) < 2432010240
  norm_num

private theorem point_2_4 :
    0 < (131945:ℕ) ∧ ((4017410:ℕ)*288 < baseNum 2*131945 ∨
      totalNum (rows 2) 4017410 131945 ≤ slope 2*4017410*131945) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (1157014080:ℕ) < 2432010240
  norm_num

set_option maxRecDepth 10000 in
private theorem point_2_5 :
    0 < (575:ℕ) ∧ ((4000076:ℕ)*288 < baseNum 2*575 ∨
      totalNum (rows 2) 4000076 575 ≤ slope 2*4000076*575) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 2) 4000076 575 = 14219847309521009650 := by rfl
    _ ≤ slope 2*4000076*575 := by
      change (14219847309521009650:ℕ) ≤ 360683650559156300000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_2_6 :
    0 < (575:ℕ) ∧ ((8000152:ℕ)*288 < baseNum 2*575 ∨
      totalNum (rows 2) 8000152 575 ≤ slope 2*8000152*575) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 2) 8000152 575 = 19608278843874975550 := by rfl
    _ ≤ slope 2*8000152*575 := by
      change (19608278843874975550:ℕ) ≤ 721367301118312600000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_2_7 :
    0 < (1:ℕ) ∧ ((8000001:ℕ)*288 < baseNum 2*1 ∨
      totalNum (rows 2) 8000001 1 ≤ slope 2*8000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 2) 8000001 1 = 928373099165908 := by rfl
    _ ≤ slope 2*8000001*1 := by
      change (928373099165908:ℕ) ≤ 1254528148815999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_2_8 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 2*1 ∨
      totalNum (rows 2) 16000001 1 ≤ slope 2*16000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 2) 16000001 1 = 2212146827165908 := by rfl
    _ ≤ slope 2*16000001*1 := by
      change (2212146827165908:ℕ) ≤ 2509056140815999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_2_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 2*1 ∨
      totalNum (rows 2) 16000001 1 ≤ slope 2*16000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 2) 16000001 1 = 2212146827165908 := by rfl
    _ ≤ slope 2*16000001*1 := by
      change (2212146827165908:ℕ) ≤ 2509056140815999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_2_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 2*1 ∨
      totalNum (rows 2) 32000001 1 ≤ slope 2*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 2) 32000001 1 = 4199920571165908 := by rfl
    _ ≤ slope 2*32000001*1 := by
      change (4199920571165908:ℕ) ≤ 5018112124815999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_2_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 2*1 ∨
      totalNum (rows 2) 32000001 1 ≤ slope 2*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 2) 32000001 1 = 4199920571165908 := by rfl
    _ ≤ slope 2*32000001*1 := by
      change (4199920571165908:ℕ) ≤ 5018112124815999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_2_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 2*1 ∨
      totalNum (rows 2) 64000001 1 ≤ slope 2*64000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 2) 64000001 1 = 5223920635165908 := by rfl
    _ ≤ slope 2*64000001*1 := by
      change (5223920635165908:ℕ) ≤ 10036224092815999000
      norm_num

private theorem points2 (x : ℕ × ℕ) (hx : x∈endpoints 2) :
    0<x.2 ∧ (x.1*288<baseNum 2*x.2 ∨
      totalNum (rows 2) x.1 x.2≤slope 2*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point_2_0
  · exact point_2_1
  · exact point_2_2
  · exact point_2_3
  · exact point_2_4
  · exact point_2_5
  · exact point_2_6
  · exact point_2_7
  · exact point_2_8
  · exact point_2_9
  · exact point_2_10
  · exact point_2_11
  · exact point_2_12

private theorem row_guard_3_0 : RowOK 41 1 ⟨1179212,2358423,2000000,40534⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_3_1 : RowOK 41 2 ⟨2040534,4081067,284723,1643⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_3_2 : RowOK 41 4 ⟨4001643,8003286,5771,2⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_3_3 : RowOK 41 8 ⟨8000002,16000003,3,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_3_4 : RowOK 41 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_3_5 : RowOK 41 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guards_3 : List.Forall₂ (RowOK (right 3)) [1,2,4,8,16,32] (rows 3) :=
  (.cons row_guard_3_0 (.cons row_guard_3_1 (.cons row_guard_3_2 (.cons row_guard_3_3 (.cons row_guard_3_4 (.cons row_guard_3_5 .nil))))))

set_option maxRecDepth 10000 in
private theorem point_3_0 :
    0 < (288:ℕ) ∧ ((38912:ℕ)*288 < baseNum 3*288 ∨
      totalNum (rows 3) 38912 288 ≤ slope 3*38912*288) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 3) 38912 288 = 1323119257512339456 := by rfl
    _ ≤ slope 3*38912*288 := by
      change (1323119257512339456:ℕ) ≤ 1326150833209344000
      norm_num

private theorem point_3_1 :
    0 < (2000000:ℕ) ∧ ((1179212:ℕ)*288 < baseNum 3*2000000 ∨
      totalNum (rows 3) 1179212 2000000 ≤ slope 3*1179212*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (339613056:ℕ) < 77824000000
  norm_num

private theorem point_3_2 :
    0 < (2000000:ℕ) ∧ ((2358423:ℕ)*288 < baseNum 3*2000000 ∨
      totalNum (rows 3) 2358423 2000000 ≤ slope 3*2358423*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (679225824:ℕ) < 77824000000
  norm_num

private theorem point_3_3 :
    0 < (284723:ℕ) ∧ ((2040534:ℕ)*288 < baseNum 3*284723 ∨
      totalNum (rows 3) 2040534 284723 ≤ slope 3*2040534*284723) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (587673792:ℕ) < 11079141376
  norm_num

private theorem point_3_4 :
    0 < (284723:ℕ) ∧ ((4081067:ℕ)*288 < baseNum 3*284723 ∨
      totalNum (rows 3) 4081067 284723 ≤ slope 3*4081067*284723) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (1175347296:ℕ) < 11079141376
  norm_num

set_option maxRecDepth 10000 in
private theorem point_3_5 :
    0 < (5771:ℕ) ∧ ((4001643:ℕ)*288 < baseNum 3*5771 ∨
      totalNum (rows 3) 4001643 5771 ≤ slope 3*4001643*5771) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 3) 4001643 5771 = 1499602761732351604293 := by rfl
    _ ≤ slope 3*4001643*5771 := by
      change (1499602761732351604293:ℕ) ≤ 2732790233629526247000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_3_6 :
    0 < (5771:ℕ) ∧ ((8003286:ℕ)*288 < baseNum 3*5771 ∨
      totalNum (rows 3) 8003286 5771 ≤ slope 3*8003286*5771) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 3) 8003286 5771 = 2034589338504158697468 := by rfl
    _ ≤ slope 3*8003286*5771 := by
      change (2034589338504158697468:ℕ) ≤ 5465580467259052494000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_3_7 :
    0 < (3:ℕ) ∧ ((8000002:ℕ)*288 < baseNum 3*3 ∨
      totalNum (rows 3) 8000002 3 ≤ slope 3*8000002*3) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 3) 8000002 3 = 3652167379343710 := by rfl
    _ ≤ slope 3*8000002*3 := by
      change (3652167379343710:ℕ) ≤ 2840064686015994000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_3_8 :
    0 < (3:ℕ) ∧ ((16000003:ℕ)*288 < baseNum 3*3 ∨
      totalNum (rows 3) 16000003 3 ≤ slope 3*16000003*3) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 3) 16000003 3 = 6365471150506639 := by rfl
    _ ≤ slope 3*16000003*3 := by
      change (6365471150506639:ℕ) ≤ 5680129017023991000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_3_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 3*1 ∨
      totalNum (rows 3) 16000001 1 ≤ slope 3*16000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 3) 16000001 1 = 2226076015834071 := by rfl
    _ ≤ slope 3*16000001*1 := by
      change (2226076015834071:ℕ) ≤ 1893376102335999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_3_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 3*1 ∨
      totalNum (rows 3) 32000001 1 ≤ slope 3*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 3) 32000001 1 = 4218510463834071 := by rfl
    _ ≤ slope 3*32000001*1 := by
      change (4218510463834071:ℕ) ≤ 3786752086335999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_3_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 3*1 ∨
      totalNum (rows 3) 32000001 1 ≤ slope 3*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 3) 32000001 1 = 4218510463834071 := by rfl
    _ ≤ slope 3*32000001*1 := by
      change (4218510463834071:ℕ) ≤ 3786752086335999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_3_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 3*1 ∨
      totalNum (rows 3) 64000001 1 ≤ slope 3*64000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 3) 64000001 1 = 5242510527834071 := by rfl
    _ ≤ slope 3*64000001*1 := by
      change (5242510527834071:ℕ) ≤ 7573504054335999000
      norm_num

private theorem points3 (x : ℕ × ℕ) (hx : x∈endpoints 3) :
    0<x.2 ∧ (x.1*288<baseNum 3*x.2 ∨
      totalNum (rows 3) x.1 x.2≤slope 3*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point_3_0
  · exact point_3_1
  · exact point_3_2
  · exact point_3_3
  · exact point_3_4
  · exact point_3_5
  · exact point_3_6
  · exact point_3_7
  · exact point_3_8
  · exact point_3_9
  · exact point_3_10
  · exact point_3_11
  · exact point_3_12

private theorem row_guard_4_0 : RowOK 56 1 ⟨1232975,2465950,2000000,75618⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_4_1 : RowOK 56 2 ⟨2075618,4151235,388889,5718⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_4_2 : RowOK 56 4 ⟨4005718,8011436,14704,17⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_4_3 : RowOK 56 8 ⟨8000017,16000033,22,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_4_4 : RowOK 56 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_4_5 : RowOK 56 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guards_4 : List.Forall₂ (RowOK (right 4)) [1,2,4,8,16,32] (rows 4) :=
  (.cons row_guard_4_0 (.cons row_guard_4_1 (.cons row_guard_4_2 (.cons row_guard_4_3 (.cons row_guard_4_4 (.cons row_guard_4_5 .nil))))))

set_option maxRecDepth 10000 in
private theorem point_4_0 :
    0 < (288:ℕ) ∧ ((83968:ℕ)*288 < baseNum 4*288 ∨
      totalNum (rows 4) 83968 288 ≤ slope 4*83968*288) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 4) 83968 288 = 4010235343012592640 := by rfl
    _ ≤ slope 4*83968*288 := by
      change (4010235343012592640:ℕ) ≤ 4025562931593216000
      norm_num

private theorem point_4_1 :
    0 < (2000000:ℕ) ∧ ((1232975:ℕ)*288 < baseNum 4*2000000 ∨
      totalNum (rows 4) 1232975 2000000 ≤ slope 4*1232975*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (355096800:ℕ) < 167936000000
  norm_num

private theorem point_4_2 :
    0 < (2000000:ℕ) ∧ ((2465950:ℕ)*288 < baseNum 4*2000000 ∨
      totalNum (rows 4) 2465950 2000000 ≤ slope 4*2465950*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (710193600:ℕ) < 167936000000
  norm_num

private theorem point_4_3 :
    0 < (388889:ℕ) ∧ ((2075618:ℕ)*288 < baseNum 4*388889 ∨
      totalNum (rows 4) 2075618 388889 ≤ slope 4*2075618*388889) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (597777984:ℕ) < 32654231552
  norm_num

private theorem point_4_4 :
    0 < (388889:ℕ) ∧ ((4151235:ℕ)*288 < baseNum 4*388889 ∨
      totalNum (rows 4) 4151235 388889 ≤ slope 4*4151235*388889) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (1195555680:ℕ) < 32654231552
  norm_num

private theorem point_4_5 :
    0 < (14704:ℕ) ∧ ((4005718:ℕ)*288 < baseNum 4*14704 ∨
      totalNum (rows 4) 4005718 14704 ≤ slope 4*4005718*14704) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (1153646784:ℕ) < 1234665472
  norm_num

set_option maxRecDepth 10000 in
private theorem point_4_6 :
    0 < (14704:ℕ) ∧ ((8011436:ℕ)*288 < baseNum 4*14704 ∨
      totalNum (rows 4) 8011436 14704 ≤ slope 4*8011436*14704) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 4) 8011436 14704 = 13698395159425228690176 := by rfl
    _ ≤ slope 4*8011436*14704 := by
      change (13698395159425228690176:ℕ) ≤ 19609484874797861056000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_4_7 :
    0 < (22:ℕ) ∧ ((8000017:ℕ)*288 < baseNum 4*22 ∨
      totalNum (rows 4) 8000017 22 ≤ slope 4*8000017*22) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 4) 8000017 22 = 121914331970792724 := by rfl
    _ ≤ slope 4*8000017*22 := by
      change (121914331970792724:ℕ) ≤ 29297726081535626000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_4_8 :
    0 < (22:ℕ) ∧ ((16000033:ℕ)*288 < baseNum 4*22 ∨
      totalNum (rows 4) 16000033 22 ≤ slope 4*16000033*22) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 4) 16000033 22 = 163793048636062657 := by rfl
    _ ≤ slope 4*16000033*22 := by
      change (163793048636062657:ℕ) ≤ 58595448500863274000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_4_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 4*1 ∨
      totalNum (rows 4) 16000001 1 ≤ slope 4*16000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 4) 16000001 1 = 2238819610365789 := by rfl
    _ ≤ slope 4*16000001*1 := by
      change (2238819610365789:ℕ) ≤ 2663424150463999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_4_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 4*1 ∨
      totalNum (rows 4) 32000001 1 ≤ slope 4*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 4) 32000001 1 = 4235481610365789 := by rfl
    _ ≤ slope 4*32000001*1 := by
      change (4235481610365789:ℕ) ≤ 5326848134463999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_4_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 4*1 ∨
      totalNum (rows 4) 32000001 1 ≤ slope 4*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 4) 32000001 1 = 4235481610365789 := by rfl
    _ ≤ slope 4*32000001*1 := by
      change (4235481610365789:ℕ) ≤ 5326848134463999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_4_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 4*1 ∨
      totalNum (rows 4) 64000001 1 ≤ slope 4*64000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 4) 64000001 1 = 5259481674365789 := by rfl
    _ ≤ slope 4*64000001*1 := by
      change (5259481674365789:ℕ) ≤ 10653696102463999000
      norm_num

private theorem points4 (x : ℕ × ℕ) (hx : x∈endpoints 4) :
    0<x.2 ∧ (x.1*288<baseNum 4*x.2 ∨
      totalNum (rows 4) x.1 x.2≤slope 4*x.1*x.2) := by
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

private theorem row_guard_5_0 : RowOK 66 1 ⟨1268818,2537635,2000000,105035⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_5_1 : RowOK 66 2 ⟨2105035,4210070,458334,11033⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_5_2 : RowOK 66 4 ⟨4011033,8022065,24071,61⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_5_3 : RowOK 66 8 ⟨8000061,16000122,67,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_5_4 : RowOK 66 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_5_5 : RowOK 66 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guards_5 : List.Forall₂ (RowOK (right 5)) [1,2,4,8,16,32] (rows 5) :=
  (.cons row_guard_5_0 (.cons row_guard_5_1 (.cons row_guard_5_2 (.cons row_guard_5_3 (.cons row_guard_5_4 (.cons row_guard_5_5 .nil))))))

set_option maxRecDepth 10000 in
private theorem point_5_0 :
    0 < (288:ℕ) ∧ ((114688:ℕ)*288 < baseNum 5*288 ∨
      totalNum (rows 5) 114688 288 ≤ slope 5*114688*288) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 5) 114688 288 = 5422488487317633024 := by rfl
    _ ≤ slope 5*114688*288 := by
      change (5422488487317633024:ℕ) ≤ 5444556783353856000
      norm_num

private theorem point_5_1 :
    0 < (2000000:ℕ) ∧ ((1268818:ℕ)*288 < baseNum 5*2000000 ∨
      totalNum (rows 5) 1268818 2000000 ≤ slope 5*1268818*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (365419584:ℕ) < 229376000000
  norm_num

private theorem point_5_2 :
    0 < (2000000:ℕ) ∧ ((2537635:ℕ)*288 < baseNum 5*2000000 ∨
      totalNum (rows 5) 2537635 2000000 ≤ slope 5*2537635*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (730838880:ℕ) < 229376000000
  norm_num

private theorem point_5_3 :
    0 < (458334:ℕ) ∧ ((2105035:ℕ)*288 < baseNum 5*458334 ∨
      totalNum (rows 5) 2105035 458334 ≤ slope 5*2105035*458334) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (606250080:ℕ) < 52565409792
  norm_num

private theorem point_5_4 :
    0 < (458334:ℕ) ∧ ((4210070:ℕ)*288 < baseNum 5*458334 ∨
      totalNum (rows 5) 4210070 458334 ≤ slope 5*4210070*458334) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (1212500160:ℕ) < 52565409792
  norm_num

private theorem point_5_5 :
    0 < (24071:ℕ) ∧ ((4011033:ℕ)*288 < baseNum 5*24071 ∨
      totalNum (rows 5) 4011033 24071 ≤ slope 5*4011033*24071) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (1155177504:ℕ) < 2760654848
  norm_num

private theorem point_5_6 :
    0 < (24071:ℕ) ∧ ((8022065:ℕ)*288 < baseNum 5*24071 ∨
      totalNum (rows 5) 8022065 24071 ≤ slope 5*8022065*24071) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (2310354720:ℕ) < 2760654848
  norm_num

set_option maxRecDepth 10000 in
private theorem point_5_7 :
    0 < (67:ℕ) ∧ ((8000061:ℕ)*288 < baseNum 5*67 ∨
      totalNum (rows 5) 8000061 67 ≤ slope 5*8000061*67) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 5) 8000061 67 = 1079086911523764586 := by rfl
    _ ≤ slope 5*8000061*67 := by
      change (1079086911523764586:ℕ) ≤ 88352769148727913000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_5_8 :
    0 < (67:ℕ) ∧ ((16000122:ℕ)*288 < baseNum 5*67 ∨
      totalNum (rows 5) 16000122 67 ≤ slope 5*16000122*67) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 5) 16000122 67 = 1399621891216348780 := by rfl
    _ ≤ slope 5*16000122*67 := by
      change (1399621891216348780:ℕ) ≤ 176705538297455826000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_5_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 5*1 ∨
      totalNum (rows 5) 16000001 1 ≤ slope 5*16000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 5) 16000001 1 = 2249051396584220 := by rfl
    _ ≤ slope 5*16000001*1 := by
      change (2249051396584220:ℕ) ≤ 2637376148835999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_5_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 5*1 ∨
      totalNum (rows 5) 32000001 1 ≤ slope 5*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 5) 32000001 1 = 4249086036584220 := by rfl
    _ ≤ slope 5*32000001*1 := by
      change (4249086036584220:ℕ) ≤ 5274752132835999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_5_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 5*1 ∨
      totalNum (rows 5) 32000001 1 ≤ slope 5*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 5) 32000001 1 = 4249086036584220 := by rfl
    _ ≤ slope 5*32000001*1 := by
      change (4249086036584220:ℕ) ≤ 5274752132835999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_5_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 5*1 ∨
      totalNum (rows 5) 64000001 1 ≤ slope 5*64000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 5) 64000001 1 = 5273086100584220 := by rfl
    _ ≤ slope 5*64000001*1 := by
      change (5273086100584220:ℕ) ≤ 10549504100835999000
      norm_num

private theorem points5 (x : ℕ × ℕ) (hx : x∈endpoints 5) :
    0<x.2 ∧ (x.1*288<baseNum 5*x.2 ∨
      totalNum (rows 5) x.1 x.2≤slope 5*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point_5_0
  · exact point_5_1
  · exact point_5_2
  · exact point_5_3
  · exact point_5_4
  · exact point_5_5
  · exact point_5_6
  · exact point_5_7
  · exact point_5_8
  · exact point_5_9
  · exact point_5_10
  · exact point_5_11
  · exact point_5_12

private theorem row_guard_6_0 : RowOK 75 1 ⟨1301076,2602151,2000000,135634⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_6_1 : RowOK 75 2 ⟨2135634,4271268,520834,18397⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_6_2 : RowOK 75 4 ⟨4018397,8036793,35322,170⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_6_3 : RowOK 75 8 ⟨8000170,16000339,163,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_6_4 : RowOK 75 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_6_5 : RowOK 75 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guards_6 : List.Forall₂ (RowOK (right 6)) [1,2,4,8,16,32] (rows 6) :=
  (.cons row_guard_6_0 (.cons row_guard_6_1 (.cons row_guard_6_2 (.cons row_guard_6_3 (.cons row_guard_6_4 (.cons row_guard_6_5 .nil))))))

set_option maxRecDepth 10000 in
private theorem point_6_0 :
    0 < (288:ℕ) ∧ ((135168:ℕ)*288 < baseNum 6*288 ∨
      totalNum (rows 6) 135168 288 ≤ slope 6*135168*288) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 6) 135168 288 = 5644055295216691200 := by rfl
    _ ≤ slope 6*135168*288 := by
      change (5644055295216691200:ℕ) ≤ 5650883110895616000
      norm_num

private theorem point_6_1 :
    0 < (2000000:ℕ) ∧ ((1301076:ℕ)*288 < baseNum 6*2000000 ∨
      totalNum (rows 6) 1301076 2000000 ≤ slope 6*1301076*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (374709888:ℕ) < 270336000000
  norm_num

private theorem point_6_2 :
    0 < (2000000:ℕ) ∧ ((2602151:ℕ)*288 < baseNum 6*2000000 ∨
      totalNum (rows 6) 2602151 2000000 ≤ slope 6*2602151*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (749419488:ℕ) < 270336000000
  norm_num

private theorem point_6_3 :
    0 < (520834:ℕ) ∧ ((2135634:ℕ)*288 < baseNum 6*520834 ∨
      totalNum (rows 6) 2135634 520834 ≤ slope 6*2135634*520834) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (615062592:ℕ) < 70400090112
  norm_num

private theorem point_6_4 :
    0 < (520834:ℕ) ∧ ((4271268:ℕ)*288 < baseNum 6*520834 ∨
      totalNum (rows 6) 4271268 520834 ≤ slope 6*4271268*520834) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (1230125184:ℕ) < 70400090112
  norm_num

private theorem point_6_5 :
    0 < (35322:ℕ) ∧ ((4018397:ℕ)*288 < baseNum 6*35322 ∨
      totalNum (rows 6) 4018397 35322 ≤ slope 6*4018397*35322) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (1157298336:ℕ) < 4774404096
  norm_num

private theorem point_6_6 :
    0 < (35322:ℕ) ∧ ((8036793:ℕ)*288 < baseNum 6*35322 ∨
      totalNum (rows 6) 8036793 35322 ≤ slope 6*8036793*35322) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (2314596384:ℕ) < 4774404096
  norm_num

set_option maxRecDepth 10000 in
private theorem point_6_7 :
    0 < (163:ℕ) ∧ ((8000170:ℕ)*288 < baseNum 6*163 ∨
      totalNum (rows 6) 8000170 163 ≤ slope 6*8000170*163) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 6) 8000170 163 = 6368230603547416354 := by rfl
    _ ≤ slope 6*8000170*163 := by
      change (6368230603547416354:ℕ) ≤ 189293965107282290000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_6_8 :
    0 < (163:ℕ) ∧ ((16000339:ℕ)*288 < baseNum 6*163 ∨
      totalNum (rows 6) 16000339 163 ≤ slope 6*16000339*163) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 6) 16000339 163 = 8150139634436505937 := by rfl
    _ ≤ slope 6*16000339*163 := by
      change (8150139634436505937:ℕ) ≤ 378587906553321743000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_6_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 6*1 ∨
      totalNum (rows 6) 16000001 1 ≤ slope 6*16000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 6) 16000001 1 = 2259631715189661 := by rfl
    _ ≤ slope 6*16000001*1 := by
      change (2259631715189661:ℕ) ≤ 2322576129160999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_6_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 6*1 ∨
      totalNum (rows 6) 32000001 1 ≤ slope 6*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 6) 32000001 1 = 4263135219189661 := by rfl
    _ ≤ slope 6*32000001*1 := by
      change (4263135219189661:ℕ) ≤ 4645152113160999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_6_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 6*1 ∨
      totalNum (rows 6) 32000001 1 ≤ slope 6*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 6) 32000001 1 = 4263135219189661 := by rfl
    _ ≤ slope 6*32000001*1 := by
      change (4263135219189661:ℕ) ≤ 4645152113160999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_6_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 6*1 ∨
      totalNum (rows 6) 64000001 1 ≤ slope 6*64000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 6) 64000001 1 = 5287135283189661 := by rfl
    _ ≤ slope 6*64000001*1 := by
      change (5287135283189661:ℕ) ≤ 9290304081160999000
      norm_num

private theorem points6 (x : ℕ × ℕ) (hx : x∈endpoints 6) :
    0<x.2 ∧ (x.1*288<baseNum 6*x.2 ∨
      totalNum (rows 6) x.1 x.2≤slope 6*x.1*x.2) := by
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

private theorem row_guard_7_0 : RowOK 83 1 ⟨1329750,2659499,2000000,166113⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_7_1 : RowOK 83 2 ⟨2166113,4332225,576389,27594⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_7_2 : RowOK 83 4 ⟨4027594,8055187,47873,381⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_7_3 : RowOK 83 8 ⟨8000381,16000762,331,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_7_4 : RowOK 83 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_7_5 : RowOK 83 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guards_7 : List.Forall₂ (RowOK (right 7)) [1,2,4,8,16,32] (rows 7) :=
  (.cons row_guard_7_0 (.cons row_guard_7_1 (.cons row_guard_7_2 (.cons row_guard_7_3 (.cons row_guard_7_4 (.cons row_guard_7_5 .nil))))))

set_option maxRecDepth 10000 in
private theorem point_7_0 :
    0 < (288:ℕ) ∧ ((153600:ℕ)*288 < baseNum 7*288 ∨
      totalNum (rows 7) 153600 288 ≤ slope 7*153600*288) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 7) 153600 288 = 5936062887789585408 := by rfl
    _ ≤ slope 7*153600*288 := by
      change (5936062887789585408:ℕ) ≤ 5958210310963200000
      norm_num

private theorem point_7_1 :
    0 < (2000000:ℕ) ∧ ((1329750:ℕ)*288 < baseNum 7*2000000 ∨
      totalNum (rows 7) 1329750 2000000 ≤ slope 7*1329750*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (382968000:ℕ) < 307200000000
  norm_num

private theorem point_7_2 :
    0 < (2000000:ℕ) ∧ ((2659499:ℕ)*288 < baseNum 7*2000000 ∨
      totalNum (rows 7) 2659499 2000000 ≤ slope 7*2659499*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (765935712:ℕ) < 307200000000
  norm_num

private theorem point_7_3 :
    0 < (576389:ℕ) ∧ ((2166113:ℕ)*288 < baseNum 7*576389 ∨
      totalNum (rows 7) 2166113 576389 ≤ slope 7*2166113*576389) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (623840544:ℕ) < 88533350400
  norm_num

private theorem point_7_4 :
    0 < (576389:ℕ) ∧ ((4332225:ℕ)*288 < baseNum 7*576389 ∨
      totalNum (rows 7) 4332225 576389 ≤ slope 7*4332225*576389) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (1247680800:ℕ) < 88533350400
  norm_num

private theorem point_7_5 :
    0 < (47873:ℕ) ∧ ((4027594:ℕ)*288 < baseNum 7*47873 ∨
      totalNum (rows 7) 4027594 47873 ≤ slope 7*4027594*47873) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (1159947072:ℕ) < 7353292800
  norm_num

private theorem point_7_6 :
    0 < (47873:ℕ) ∧ ((8055187:ℕ)*288 < baseNum 7*47873 ∨
      totalNum (rows 7) 8055187 47873 ≤ slope 7*8055187*47873) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (2319893856:ℕ) < 7353292800
  norm_num

set_option maxRecDepth 10000 in
private theorem point_7_7 :
    0 < (331:ℕ) ∧ ((8000381:ℕ)*288 < baseNum 7*331 ∨
      totalNum (rows 7) 8000381 331 ≤ slope 7*8000381*331) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 7) 8000381 331 = 26495954329737455529 := by rfl
    _ ≤ slope 7*8000381*331 := by
      change (26495954329737455529:ℕ) ≤ 356673455116352889000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_7_8 :
    0 < (331:ℕ) ∧ ((16000762:ℕ)*288 < baseNum 7*331 ∨
      totalNum (rows 7) 16000762 331 ≤ slope 7*16000762*331) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 7) 16000762 331 = 33675019317625150179 := by rfl
    _ ≤ slope 7*16000762*331 := by
      change (33675019317625150179:ℕ) ≤ 713346910232705778000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_7_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 7*1 ∨
      totalNum (rows 7) 16000001 1 ≤ slope 7*16000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 7) 16000001 1 = 2270271608170851 := by rfl
    _ ≤ slope 7*16000001*1 := by
      change (2270271608170851:ℕ) ≤ 2155024118688999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_7_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 7*1 ∨
      totalNum (rows 7) 32000001 1 ≤ slope 7*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 7) 32000001 1 = 4277245448170851 := by rfl
    _ ≤ slope 7*32000001*1 := by
      change (4277245448170851:ℕ) ≤ 4310048102688999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_7_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 7*1 ∨
      totalNum (rows 7) 32000001 1 ≤ slope 7*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 7) 32000001 1 = 4277245448170851 := by rfl
    _ ≤ slope 7*32000001*1 := by
      change (4277245448170851:ℕ) ≤ 4310048102688999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_7_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 7*1 ∨
      totalNum (rows 7) 64000001 1 ≤ slope 7*64000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 7) 64000001 1 = 5301245512170851 := by rfl
    _ ≤ slope 7*64000001*1 := by
      change (5301245512170851:ℕ) ≤ 8620096070688999000
      norm_num

private theorem points7 (x : ℕ × ℕ) (hx : x∈endpoints 7) :
    0<x.2 ∧ (x.1*288<baseNum 7*x.2 ∨
      totalNum (rows 7) x.1 x.2≤slope 7*x.1*x.2) := by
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

private theorem row_guard_8_0 : RowOK 90 1 ⟨1354839,2709678,2000000,195313⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_8_1 : RowOK 90 2 ⟨2195313,4390625,625000,38147⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_8_2 : RowOK 90 4 ⟨4038147,8076294,61036,728⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_8_3 : RowOK 90 8 ⟨8000728,16001456,583,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_8_4 : RowOK 90 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_8_5 : RowOK 90 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guards_8 : List.Forall₂ (RowOK (right 8)) [1,2,4,8,16,32] (rows 8) :=
  (.cons row_guard_8_0 (.cons row_guard_8_1 (.cons row_guard_8_2 (.cons row_guard_8_3 (.cons row_guard_8_4 (.cons row_guard_8_5 .nil))))))

set_option maxRecDepth 10000 in
private theorem point_8_0 :
    0 < (288:ℕ) ∧ ((169984:ℕ)*288 < baseNum 8*288 ∨
      totalNum (rows 8) 169984 288 ≤ slope 8*169984*288) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 8) 169984 288 = 6318286251567169536 := by rfl
    _ ≤ slope 8*169984*288 := by
      change (6318286251567169536:ℕ) ≤ 6344618754244608000
      norm_num

private theorem point_8_1 :
    0 < (2000000:ℕ) ∧ ((1354839:ℕ)*288 < baseNum 8*2000000 ∨
      totalNum (rows 8) 1354839 2000000 ≤ slope 8*1354839*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (390193632:ℕ) < 339968000000
  norm_num

private theorem point_8_2 :
    0 < (2000000:ℕ) ∧ ((2709678:ℕ)*288 < baseNum 8*2000000 ∨
      totalNum (rows 8) 2709678 2000000 ≤ slope 8*2709678*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (780387264:ℕ) < 339968000000
  norm_num

private theorem point_8_3 :
    0 < (625000:ℕ) ∧ ((2195313:ℕ)*288 < baseNum 8*625000 ∨
      totalNum (rows 8) 2195313 625000 ≤ slope 8*2195313*625000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (632250144:ℕ) < 106240000000
  norm_num

private theorem point_8_4 :
    0 < (625000:ℕ) ∧ ((4390625:ℕ)*288 < baseNum 8*625000 ∨
      totalNum (rows 8) 4390625 625000 ≤ slope 8*4390625*625000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (1264500000:ℕ) < 106240000000
  norm_num

private theorem point_8_5 :
    0 < (61036:ℕ) ∧ ((4038147:ℕ)*288 < baseNum 8*61036 ∨
      totalNum (rows 8) 4038147 61036 ≤ slope 8*4038147*61036) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (1162986336:ℕ) < 10375143424
  norm_num

private theorem point_8_6 :
    0 < (61036:ℕ) ∧ ((8076294:ℕ)*288 < baseNum 8*61036 ∨
      totalNum (rows 8) 8076294 61036 ≤ slope 8*8076294*61036) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (2325972672:ℕ) < 10375143424
  norm_num

set_option maxRecDepth 10000 in
private theorem point_8_7 :
    0 < (583:ℕ) ∧ ((8000728:ℕ)*288 < baseNum 8*583 ∨
      totalNum (rows 8) 8000728 583 ≤ slope 8*8000728*583) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 8) 8000728 583 = 83212797374147236334 := by rfl
    _ ≤ slope 8*8000728*583 := by
      change (83212797374147236334:ℕ) ≤ 604509400685975576000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_8_8 :
    0 < (583:ℕ) ∧ ((16001456:ℕ)*288 < baseNum 8*583 ∨
      totalNum (rows 8) 16001456 583 ≤ slope 8*16001456*583) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 8) 16001456 583 = 105264880081420917638 := by rfl
    _ ≤ slope 8*16001456*583 := by
      change (105264880081420917638:ℕ) ≤ 1209018801371951152000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_8_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 8*1 ∨
      totalNum (rows 8) 16000001 1 ≤ slope 8*16000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 8) 16000001 1 = 2280652681419578 := by rfl
    _ ≤ slope 8*16000001*1 := by
      change (2280652681419578:ℕ) ≤ 2073600113599999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_8_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 8*1 ∨
      totalNum (rows 8) 32000001 1 ≤ slope 8*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 8) 32000001 1 = 4290995769419578 := by rfl
    _ ≤ slope 8*32000001*1 := by
      change (4290995769419578:ℕ) ≤ 4147200097599999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_8_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 8*1 ∨
      totalNum (rows 8) 32000001 1 ≤ slope 8*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 8) 32000001 1 = 4290995769419578 := by rfl
    _ ≤ slope 8*32000001*1 := by
      change (4290995769419578:ℕ) ≤ 4147200097599999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_8_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 8*1 ∨
      totalNum (rows 8) 64000001 1 ≤ slope 8*64000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 8) 64000001 1 = 5314995833419578 := by rfl
    _ ≤ slope 8*64000001*1 := by
      change (5314995833419578:ℕ) ≤ 8294400065599999000
      norm_num

private theorem points8 (x : ℕ × ℕ) (hx : x∈endpoints 8) :
    0<x.2 ∧ (x.1*288<baseNum 8*x.2 ∨
      totalNum (rows 8) x.1 x.2≤slope 8*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point_8_0
  · exact point_8_1
  · exact point_8_2
  · exact point_8_3
  · exact point_8_4
  · exact point_8_5
  · exact point_8_6
  · exact point_8_7
  · exact point_8_8
  · exact point_8_9
  · exact point_8_10
  · exact point_8_11
  · exact point_8_12

private theorem row_guard_9_0 : RowOK 96 1 ⟨1376345,2752689,2000000,222223⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_9_1 : RowOK 96 2 ⟨2222223,4444445,666667,49383⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_9_2 : RowOK 96 4 ⟨4049383,8098766,74075,1220⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_9_3 : RowOK 96 8 ⟨8001220,16002439,915,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_9_4 : RowOK 96 16 ⟨16000001,32000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guard_9_5 : RowOK 96 32 ⟨32000001,64000001,1,1⟩ := by
  unfold RowOK
  norm_num [scale]

private theorem row_guards_9 : List.Forall₂ (RowOK (right 9)) [1,2,4,8,16,32] (rows 9) :=
  (.cons row_guard_9_0 (.cons row_guard_9_1 (.cons row_guard_9_2 (.cons row_guard_9_3 (.cons row_guard_9_4 (.cons row_guard_9_5 .nil))))))

set_option maxRecDepth 10000 in
private theorem point_9_0 :
    0 < (288:ℕ) ∧ ((184320:ℕ)*288 < baseNum 9*288 ∨
      totalNum (rows 9) 184320 288 ≤ slope 9*184320*288) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 9) 184320 288 = 6796214336369240064 := by rfl
    _ ≤ slope 9*184320*288 := by
      change (6796214336369240064:ℕ) ≤ 6803478229155840000
      norm_num

private theorem point_9_1 :
    0 < (2000000:ℕ) ∧ ((1376345:ℕ)*288 < baseNum 9*2000000 ∨
      totalNum (rows 9) 1376345 2000000 ≤ slope 9*1376345*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (396387360:ℕ) < 368640000000
  norm_num

private theorem point_9_2 :
    0 < (2000000:ℕ) ∧ ((2752689:ℕ)*288 < baseNum 9*2000000 ∨
      totalNum (rows 9) 2752689 2000000 ≤ slope 9*2752689*2000000) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (792774432:ℕ) < 368640000000
  norm_num

private theorem point_9_3 :
    0 < (666667:ℕ) ∧ ((2222223:ℕ)*288 < baseNum 9*666667 ∨
      totalNum (rows 9) 2222223 666667 ≤ slope 9*2222223*666667) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (640000224:ℕ) < 122880061440
  norm_num

private theorem point_9_4 :
    0 < (666667:ℕ) ∧ ((4444445:ℕ)*288 < baseNum 9*666667 ∨
      totalNum (rows 9) 4444445 666667 ≤ slope 9*4444445*666667) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (1280000160:ℕ) < 122880061440
  norm_num

private theorem point_9_5 :
    0 < (74075:ℕ) ∧ ((4049383:ℕ)*288 < baseNum 9*74075 ∨
      totalNum (rows 9) 4049383 74075 ≤ slope 9*4049383*74075) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (1166222304:ℕ) < 13653504000
  norm_num

private theorem point_9_6 :
    0 < (74075:ℕ) ∧ ((8098766:ℕ)*288 < baseNum 9*74075 ∨
      totalNum (rows 9) 8098766 74075 ≤ slope 9*8098766*74075) := by
  refine ⟨by decide, Or.inl ?_⟩
  change (2332444608:ℕ) < 13653504000
  norm_num

set_option maxRecDepth 10000 in
private theorem point_9_7 :
    0 < (915:ℕ) ∧ ((8001220:ℕ)*288 < baseNum 9*915 ∨
      totalNum (rows 9) 8001220 915 ≤ slope 9*8001220*915) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 9) 8001220 915 = 207603423341547831300 := by rfl
    _ ≤ slope 9*8001220*915 := by
      change (207603423341547831300:ℕ) ≤ 938303542152083700000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_9_8 :
    0 < (915:ℕ) ∧ ((16002439:ℕ)*288 < baseNum 9*915 ∨
      totalNum (rows 9) 16002439 915 ≤ slope 9*16002439*915) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 9) 16002439 915 = 261668434357743640995 := by rfl
    _ ≤ slope 9*16002439*915 := by
      change (261668434357743640995:ℕ) ≤ 1876606967034108315000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_9_9 :
    0 < (1:ℕ) ∧ ((16000001:ℕ)*288 < baseNum 9*1 ∨
      totalNum (rows 9) 16000001 1 ≤ slope 9*16000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 9) 16000001 1 = 2290436923649823 := by rfl
    _ ≤ slope 9*16000001*1 := by
      change (2290436923649823:ℕ) ≤ 2050624112163999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_9_10 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 9*1 ∨
      totalNum (rows 9) 32000001 1 ≤ slope 9*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 9) 32000001 1 = 4303941035649823 := by rfl
    _ ≤ slope 9*32000001*1 := by
      change (4303941035649823:ℕ) ≤ 4101248096163999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_9_11 :
    0 < (1:ℕ) ∧ ((32000001:ℕ)*288 < baseNum 9*1 ∨
      totalNum (rows 9) 32000001 1 ≤ slope 9*32000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 9) 32000001 1 = 4303941035649823 := by rfl
    _ ≤ slope 9*32000001*1 := by
      change (4303941035649823:ℕ) ≤ 4101248096163999000
      norm_num

set_option maxRecDepth 10000 in
private theorem point_9_12 :
    0 < (1:ℕ) ∧ ((64000001:ℕ)*288 < baseNum 9*1 ∨
      totalNum (rows 9) 64000001 1 ≤ slope 9*64000001*1) := by
  refine ⟨by decide, Or.inr ?_⟩
  calc
    totalNum (rows 9) 64000001 1 = 5327941099649823 := by rfl
    _ ≤ slope 9*64000001*1 := by
      change (5327941099649823:ℕ) ≤ 8202496064163999000
      norm_num

private theorem points9 (x : ℕ × ℕ) (hx : x∈endpoints 9) :
    0<x.2 ∧ (x.1*288<baseNum 9*x.2 ∨
      totalNum (rows 9) x.1 x.2≤slope 9*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point_9_0
  · exact point_9_1
  · exact point_9_2
  · exact point_9_3
  · exact point_9_4
  · exact point_9_5
  · exact point_9_6
  · exact point_9_7
  · exact point_9_8
  · exact point_9_9
  · exact point_9_10
  · exact point_9_11
  · exact point_9_12

theorem row_guards (j : ℕ) (hj : j<10) :
    List.Forall₂ (RowOK (right j)) [1,2,4,8,16,32] (rows j) := by
  interval_cases j
  · exact row_guards_0
  · exact row_guards_1
  · exact row_guards_2
  · exact row_guards_3
  · exact row_guards_4
  · exact row_guards_5
  · exact row_guards_6
  · exact row_guards_7
  · exact row_guards_8
  · exact row_guards_9

theorem points_checked (j : ℕ) (hj : j<10) (x : ℕ × ℕ) (hx : x∈endpoints j) :
    0<x.2 ∧ (x.1*288<baseNum j*x.2 ∨
      totalNum (rows j) x.1 x.2≤slope j*x.1*x.2) := by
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

theorem checked (j : ℕ) (hj : j<10) : check j = true := by
  unfold check
  apply List.all_eq_true.mpr
  intro x hx
  unfold pointCheck
  exact decide_eq_true (points_checked j hj x hx)

end Swarm.BBFM7.BellmanExactBreakpoints

#print axioms Swarm.BBFM7.BellmanExactBreakpoints.checked
