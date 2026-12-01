import Mathlib

/-! Exact saturation endpoints for the signed carry Bellman budget.
The finite integer checks use a shared scale and no rational gcd.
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
def rows (j : ℕ) : List Row := [1,2,4,8,16,32].map (capRow (right j))
def baseNum (j : ℕ) : ℕ := max (49*288) (2048*left j)
def slope (j : ℕ) : ℕ := 1000*(1000*(witness j)^2-1)
def endpoints (j : ℕ) : List (ℕ × ℕ) :=
  (baseNum j,288)::(rows j).flatMap (fun r => [(r.s,r.c),(r.v,r.c)])
def pointCheck (j : ℕ) (x : ℕ × ℕ) : Bool :=
  decide (0<x.2 ∧ (x.1*288<baseNum j*x.2 ∨
    totalNum (rows j) x.1 x.2≤slope j*x.1*x.2))
def check (j : ℕ) : Bool := (endpoints j).all (pointCheck j)

set_option maxRecDepth 10000 in
theorem checked0 : check 0 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked1 : check 1 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked2 : check 2 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked3 : check 3 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked4 : check 4 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked5 : check 5 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked6 : check 6 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked7 : check 7 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked8 : check 8 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked9 : check 9 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j<10) : check j = true := by
  interval_cases j <;> first
    | exact checked0 | exact checked1 | exact checked2 | exact checked3
    | exact checked4 | exact checked5 | exact checked6 | exact checked7
    | exact checked8 | exact checked9

end Swarm.BBFM7.BellmanExactBreakpoints

#print axioms Swarm.BBFM7.BellmanExactBreakpoints.checked
