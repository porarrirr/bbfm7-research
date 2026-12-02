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


/-- Each row guard is proved separately by ordinary arithmetic proof
production. No large natural division occurs in the closed checks. -/
theorem row_guards (j : ℕ) (hj : j<10) :
    List.Forall₂ (RowOK (right j)) [1,2,4,8,16,32] (rows j) := by
  interval_cases j
  all_goals
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))
  all_goals norm_num [RowOK,scale,right,boundaries]


private theorem points0 (x : ℕ × ℕ) (hx : x∈endpoints 0) :
    0<x.2 ∧ (x.1*288<baseNum 0*x.2 ∨
      totalNum (rows 0) x.1 x.2≤ slope 0*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · first
      | (left; norm_num [baseNum, left, boundaries]; done)
      | (right; norm_num [totalNum, baseScaled, scoreNum, sumUNum, uNum, vNum,
          scale, rows, slope, witness, witnesses, baseNum, left, boundaries, min_def])

private theorem points1 (x : ℕ × ℕ) (hx : x∈endpoints 1) :
    0<x.2 ∧ (x.1*288<baseNum 1*x.2 ∨
      totalNum (rows 1) x.1 x.2≤ slope 1*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · first
      | (left; norm_num [baseNum, left, boundaries]; done)
      | (right; norm_num [totalNum, baseScaled, scoreNum, sumUNum, uNum, vNum,
          scale, rows, slope, witness, witnesses, baseNum, left, boundaries, min_def])

private theorem points2 (x : ℕ × ℕ) (hx : x∈endpoints 2) :
    0<x.2 ∧ (x.1*288<baseNum 2*x.2 ∨
      totalNum (rows 2) x.1 x.2≤ slope 2*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · first
      | (left; norm_num [baseNum, left, boundaries]; done)
      | (right; norm_num [totalNum, baseScaled, scoreNum, sumUNum, uNum, vNum,
          scale, rows, slope, witness, witnesses, baseNum, left, boundaries, min_def])

private theorem points3 (x : ℕ × ℕ) (hx : x∈endpoints 3) :
    0<x.2 ∧ (x.1*288<baseNum 3*x.2 ∨
      totalNum (rows 3) x.1 x.2≤ slope 3*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · first
      | (left; norm_num [baseNum, left, boundaries]; done)
      | (right; norm_num [totalNum, baseScaled, scoreNum, sumUNum, uNum, vNum,
          scale, rows, slope, witness, witnesses, baseNum, left, boundaries, min_def])

private theorem points4 (x : ℕ × ℕ) (hx : x∈endpoints 4) :
    0<x.2 ∧ (x.1*288<baseNum 4*x.2 ∨
      totalNum (rows 4) x.1 x.2≤ slope 4*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · first
      | (left; norm_num [baseNum, left, boundaries]; done)
      | (right; norm_num [totalNum, baseScaled, scoreNum, sumUNum, uNum, vNum,
          scale, rows, slope, witness, witnesses, baseNum, left, boundaries, min_def])

private theorem points5 (x : ℕ × ℕ) (hx : x∈endpoints 5) :
    0<x.2 ∧ (x.1*288<baseNum 5*x.2 ∨
      totalNum (rows 5) x.1 x.2≤ slope 5*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · first
      | (left; norm_num [baseNum, left, boundaries]; done)
      | (right; norm_num [totalNum, baseScaled, scoreNum, sumUNum, uNum, vNum,
          scale, rows, slope, witness, witnesses, baseNum, left, boundaries, min_def])

private theorem points6 (x : ℕ × ℕ) (hx : x∈endpoints 6) :
    0<x.2 ∧ (x.1*288<baseNum 6*x.2 ∨
      totalNum (rows 6) x.1 x.2≤ slope 6*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · first
      | (left; norm_num [baseNum, left, boundaries]; done)
      | (right; norm_num [totalNum, baseScaled, scoreNum, sumUNum, uNum, vNum,
          scale, rows, slope, witness, witnesses, baseNum, left, boundaries, min_def])

private theorem points7 (x : ℕ × ℕ) (hx : x∈endpoints 7) :
    0<x.2 ∧ (x.1*288<baseNum 7*x.2 ∨
      totalNum (rows 7) x.1 x.2≤ slope 7*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · first
      | (left; norm_num [baseNum, left, boundaries]; done)
      | (right; norm_num [totalNum, baseScaled, scoreNum, sumUNum, uNum, vNum,
          scale, rows, slope, witness, witnesses, baseNum, left, boundaries, min_def])

private theorem points8 (x : ℕ × ℕ) (hx : x∈endpoints 8) :
    0<x.2 ∧ (x.1*288<baseNum 8*x.2 ∨
      totalNum (rows 8) x.1 x.2≤ slope 8*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · first
      | (left; norm_num [baseNum, left, boundaries]; done)
      | (right; norm_num [totalNum, baseScaled, scoreNum, sumUNum, uNum, vNum,
          scale, rows, slope, witness, witnesses, baseNum, left, boundaries, min_def])

private theorem points9 (x : ℕ × ℕ) (hx : x∈endpoints 9) :
    0<x.2 ∧ (x.1*288<baseNum 9*x.2 ∨
      totalNum (rows 9) x.1 x.2≤ slope 9*x.1*x.2) := by
  simp only [endpoints,rows,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · first
      | (left; norm_num [baseNum, left, boundaries]; done)
      | (right; norm_num [totalNum, baseScaled, scoreNum, sumUNum, uNum, vNum,
          scale, rows, slope, witness, witnesses, baseNum, left, boundaries, min_def])

theorem points_checked (j : ℕ) (hj : j<10) (x : ℕ × ℕ) (hx : x∈endpoints j) :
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

theorem checked (j : ℕ) (hj : j<10) : check j = true := by
  unfold check
  apply List.all_eq_true.mpr
  intro x hx
  unfold pointCheck
  exact decide_eq_true (points_checked j hj x hx)

end Swarm.BBFM7.BellmanExactBreakpoints

#print axioms Swarm.BBFM7.BellmanExactBreakpoints.checked
