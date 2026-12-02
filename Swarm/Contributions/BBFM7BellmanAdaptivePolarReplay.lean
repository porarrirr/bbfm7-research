import Swarm.Contributions.BBFM7BellmanExactIntegerReplay
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Floor

/-! Closed scalar replay using the ten adaptive Bellman cells.
The same old root mass and arc constants as #480 are retained.
Only the endpoint count bound, tilt partition, and rounding grid change.
The real source transport is deliberately not asserted here. -/
namespace Swarm.BBFM7.BellmanAdaptivePolarReplay
open BellmanExactBreakpoints

def grid : ℕ := 10^6
def down (x : ℚ) : ℚ := ((⌊x*(grid:ℚ)⌋:ℤ):ℚ)/(grid:ℚ)
def up (x : ℚ) : ℚ := -down (-x)
def sl (x : ℚ) : ℚ := (Nat.sqrt ((x.num.toNat*grid*grid)/x.den):ℚ)/grid
def su (x : ℚ) : ℚ := sl x+1/(grid:ℚ)
def pad : ℚ := 1/10^12
def cutoff : ℚ := 1/4
def sumQ (xs : List ℚ) : ℚ := xs.foldl (·+·) 0

def taylor6 (x : ℚ) : ℚ :=
  1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720
def expUpper (x : ℚ) : ℚ := up (1/taylor6 x)
def gaussianI (d : ℚ) (r : ℕ) : ℚ :=
  (List.range (r/2)).foldl (fun v k => up (v*(2*(k:ℚ)+1)/(2*d)))
    (su ((22/7:ℚ)/(4*d)))
def gaussianTail (d b : ℚ) : ℚ :=
  let c := 2*d*b
  up (expUpper (d*b*b)*(b*b/c+2*b/c^2+2/c^3))

structure PolarRow where
  w : ℕ
  vl : ℚ
  vu : ℚ
  ul : ℚ
  uu : ℚ
  deriving Inhabited

def row (l Z : ℚ) (w : ℕ) : PolarRow :=
  let x := l^w
  let y := Z^w
  ⟨w,down (l^(w-1)/(1+y)^2),up (Z^(w-1)/(1+x)^2),
    down (l^(2*w-1)/(1+y*y)^2),up (Z^(2*w-1)/(1+x*x)^2)⟩
def den1 (Z : ℚ) (r : PolarRow) : ℚ :=
  1-Z*r.vu*min 4 (((r.w:ℚ)*cutoff)^2)
def den2 (Z : ℚ) (r : PolarRow) : ℚ :=
  1-Z*r.uu*min 4 ((2*(r.w:ℚ)*cutoff)^2)
def cubicRow (l Z : ℚ) (r : PolarRow) : ℚ :=
  up ((r.w:ℚ)^2*max
    (2*r.vu*(1-l^r.w)/(1+l^r.w)/den1 Z r)
    (8*r.uu*(1-l^(2*r.w))/(1+l^(2*r.w))/den2 Z r))
def fourthRow (Z : ℚ) (r : PolarRow) : ℚ :=
  up ((r.w:ℚ)^3*2*r.vu*(Z*r.vu)/(4*den1 Z r))
def D (j : ℕ) : ℚ := (witness j:ℚ)/1000

def marginData (j : ℕ) : ℚ × Bool :=
  let l : ℚ := (left j:ℚ)/288
  let Z : ℚ := (right j:ℚ)/288
  let n : ℚ := (baseNum j:ℚ)/288
  let rs := [1,2,4,8,16,32].map (row l Z)
  let root := rs.headD default
  let vl := down (sumQ (rs.map (fun r => 2*(r.w:ℚ)*r.vl*(1-(r.w:ℚ)/2048))))
  let vu := up (sumQ (rs.map (fun r => 2*(r.w:ℚ)*r.vu))+pad)
  let J3 := pad+sumQ (rs.map (cubicRow l Z))
  let C4 := pad+sumQ (rs.map (fourthRow Z))
  let S := up (32/31)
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

set_option maxRecDepth 10000 in
theorem checkedMargin0 : checkMargin 0=true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checkedMargin1 : checkMargin 1=true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checkedMargin2 : checkMargin 2=true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checkedMargin3 : checkMargin 3=true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checkedMargin4 : checkMargin 4=true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checkedMargin5 : checkMargin 5=true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checkedMargin6 : checkMargin 6=true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checkedMargin7 : checkMargin 7=true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checkedMargin8 : checkMargin 8=true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checkedMargin9 : checkMargin 9=true := by decide +kernel

theorem allMargins (j : ℕ) (hj : j<10) : checkMargin j=true := by
  match j, hj with
  | 0, _ => exact checkedMargin0
  | 1, _ => exact checkedMargin1
  | 2, _ => exact checkedMargin2
  | 3, _ => exact checkedMargin3
  | 4, _ => exact checkedMargin4
  | 5, _ => exact checkedMargin5
  | 6, _ => exact checkedMargin6
  | 7, _ => exact checkedMargin7
  | 8, _ => exact checkedMargin8
  | 9, _ => exact checkedMargin9
  | _ + 10, h => omega

end Swarm.BBFM7.BellmanAdaptivePolarReplay

#print axioms Swarm.BBFM7.BellmanAdaptivePolarReplay.allMargins
