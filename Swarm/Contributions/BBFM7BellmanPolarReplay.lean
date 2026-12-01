import Swarm.Contributions.BBFM7BellmanCountMesh
import Mathlib.Data.Nat.Sqrt

/-! Independent rational replay of #462's polar budget, with the
signed carry Bellman count mesh and a degree-six reciprocal Taylor
upper exponential. Numerical D values are proposed rational witnesses;
every bound is separately checked by ordinary kernel reduction. -/
namespace Swarm.BBFM7.BellmanPolarReplay
open Finset
open BellmanCount
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def grid : ℕ := 10^16
def down (x : ℚ) : ℚ := ((⌊x*(grid:ℚ)⌋:ℤ):ℚ)/(grid:ℚ)
def up (x : ℚ) : ℚ := -down (-x)
def sl (x : ℚ) : ℚ := (Nat.sqrt ((x.num.toNat*grid*grid)/x.den):ℚ)/grid
def su (x : ℚ) : ℚ := sl x+1/(grid:ℚ)
def pad : ℚ := 1/10^12
def cutoff : ℚ := 1/4
def sumQ (xs : List ℚ) : ℚ := xs.foldl (·+·) 0

theorem down_le (x : ℚ) : down x≤x := by
  unfold down
  apply (div_le_iff₀ (by norm_num [grid] : (0:ℚ)<grid)).2
  exact Int.floor_le _
theorem le_up (x : ℚ) : x≤up x := by
  unfold up
  linarith only [down_le (-x)]


def taylor6 (x : ℚ) : ℚ :=
  1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720
def expUpper (x : ℚ) : ℚ := up (1/taylor6 x)

theorem expUpper_sound (x : ℚ) (hx : 0≤x) :
    Real.exp (-(x:ℝ))≤(expUpper x:ℝ) := by
  have hxR : 0≤(x:ℝ) := by exact_mod_cast hx
  have h := Real.sum_le_exp_of_nonneg hxR 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hT : (taylor6 x:ℝ)≤Real.exp (x:ℝ) := by
    unfold taylor6
    push_cast
    linarith only [h]
  have hpos : 0<(taylor6 x:ℝ) := by
    unfold taylor6
    push_cast
    positivity
  rw [Real.exp_neg,inv_eq_one_div]
  have hh := one_div_le_one_div_of_le hpos hT
  have hround : (1/(taylor6 x:ℝ))≤(expUpper x:ℝ) := by
    unfold expUpper
    exact_mod_cast le_up (1/taylor6 x)
  exact hh.trans hround

def gaussianI (d : ℚ) (r : ℕ) : ℚ :=
  (List.range (r/2)).foldl (fun v k => up (v*(2*(k:ℚ)+1)/(2*d)))
    (su ((22/7:ℚ)/(4*d)))
def gaussianTail (d b : ℚ) : ℚ :=
  let c := 2*d*b
  up (expUpper (d*b*b)*(b*b/c+2*b/c^2+2/c^3))

structure Row where
  w : ℕ
  vl : ℚ
  vu : ℚ
  ul : ℚ
  uu : ℚ
  deriving Inhabited

def row (l Z : ℚ) (w : ℕ) : Row :=
  let x := l^w
  let y := Z^w
  ⟨w,down (l^(w-1)/(1+y)^2),up (Z^(w-1)/(1+x)^2),
    down (l^(2*w-1)/(1+y*y)^2),up (Z^(2*w-1)/(1+x*x)^2)⟩
def den1 (Z : ℚ) (r : Row) : ℚ :=
  1-Z*r.vu*min 4 (((r.w:ℚ)*cutoff)^2)
def den2 (Z : ℚ) (r : Row) : ℚ :=
  1-Z*r.uu*min 4 ((2*(r.w:ℚ)*cutoff)^2)
def cubicRow (l Z : ℚ) (r : Row) : ℚ :=
  up ((r.w:ℚ)^2*max
    (2*r.vu*(1-l^r.w)/(1+l^r.w)/den1 Z r)
    (8*r.uu*(1-l^(2*r.w))/(1+l^(2*r.w))/den2 Z r))
def fourthRow (Z : ℚ) (r : Row) : ℚ :=
  up ((r.w:ℚ)^3*2*r.vu*(Z*r.vu)/(4*den1 Z r))


def witnesses : List ℕ :=
  [296,391,440,388,340,310,291,279,274,274,279,288,301,326,360,387,
   395,406,407,398,390,383,377,372,367,363,360,359,358,358,360,363]
def D (j : ℕ) : ℚ := ((witnesses.getD j 0):ℚ)/1000
def checkD (j : ℕ) : Bool := decide (0<D j ∧ squaredBudget j≤(D j)^2)

/-- The actual old scalar formula, changing only the weighted squared
loss witness and the independently sound directed exponential. -/
def marginData (j : ℕ) : ℚ × Bool :=
  let l : ℚ := (j:ℚ)/96
  let Z := right j
  let n := countBase j
  let rs := strides.map (row l Z)
  let root := rs.headD default
  let vl := down (sumQ (rs.map (fun r => 2*(r.w:ℚ)*r.vl*(1-(r.w:ℚ)/2048))))
  let vu := up (sumQ (rs.map (fun r => 2*(r.w:ℚ)*r.vu))+pad)
  let J3 := pad+sumQ (rs.map (cubicRow l Z))
  let C4 := pad+sumQ (rs.map (fourthRow Z))
  let S := up (2/(2-cutoff^2))
  let G := 2*root.vl*(1-cutoff^2/12)+sumQ (((rs.drop 1).take 2).map
    (fun r => (r.w:ℚ)*(1-(r.w:ℚ)/2048)*
      min (2*r.vl*(1-((r.w:ℚ)*cutoff)^2/12))
        (4*r.ul*(1-(2*(r.w:ℚ)*cutoff)^2/12))))
  let d := down (G/(2*vu))
  let dh := down ((9/10)*(root.vl-2/n)/vu)
  let c2 := up (S*(D j)^2/(2*vl))
  let c4 := up (S*(D j)*J3/(6*sl n*vl^2))
  let c6 := up (S*J3^2/(72*n*vl^3))
  let err := up (c2*gaussianI d 4+c4*gaussianI d 6+c6*gaussianI d 8)
  let s0 := cutoff*sl (vl*n)
  let tail := gaussianTail dh s0+1/1000
  let ref := gaussianTail (1/2) s0+gaussianI (1/2) 4/(12*vl*n)+
    2*C4*gaussianI (1/2) 6/(vl^2*n)
  (down (5/4-err-tail-ref),
    decide (0<vl ∧ vl≤vu ∧ vu≤5 ∧ 0<d ∧ 0<dh ∧ 0<s0) &&
      rs.all (fun r => decide (0<den1 Z r ∧ 0<den2 Z r)))
def checkMargin (j : ℕ) : Bool :=
  (marginData j).2 && decide (1/5 < (marginData j).1)

theorem checkD_sound (j : ℕ) (h : checkD j=true) :
    0<D j ∧ squaredBudget j≤(D j)^2 := of_decide_eq_true h

end Swarm.BBFM7.BellmanPolarReplay
