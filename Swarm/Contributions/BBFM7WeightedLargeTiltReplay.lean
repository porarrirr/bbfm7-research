import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! Exact scalar replay for the two-layer weighted large-tilt certificate.
Every cell covers a continuous z interval and a full effective-count slab.
No externally generated acceptance values or precomputed margins are
used in these definitions. Analytic soundness and kernel replay are
separate obligations; this is a closed proof attempt. -/

namespace Swarm.BBFM7.WeightedLargeTiltReplay

def grid : ℕ := 10^20
def down (x : ℚ) : ℚ := ((⌊x*(grid:ℚ)⌋:ℤ):ℚ)/(grid:ℚ)
def up (x : ℚ) : ℚ := -down (-x)
def sqrtDown (x : ℚ) : ℚ :=
  (Nat.sqrt ((x.num.toNat*grid*grid)/x.den):ℚ)/grid
def sqrtUp (x : ℚ) : ℚ := sqrtDown x+1/(grid:ℚ)
def pad : ℚ := 1/10^12
def sumQ (xs : List ℚ) : ℚ := xs.foldl (·+·) 0

def expNegUpper (x : ℚ) : ℚ :=
  if 64 ≤ x then up ((10/27:ℚ)^min 100 ((⌊x⌋:ℤ).toNat)) else
  let k : ℕ := if x≤1 then 0 else if x≤2 then 1 else
    if x≤4 then 2 else if x≤8 then 3 else if x≤16 then 4 else
    if x≤32 then 5 else 6
  let y := x/(2:ℚ)^k
  let (v,_) := (List.range 24).foldl (fun (v,t) j =>
    let u := t*y/((j+1:ℕ):ℚ)
    (v+u,u)) (1,1)
  (List.range k).foldl (fun a _ => up (a*a)) (up (1/v))

def gaussI (d : ℚ) (r : ℕ) : ℚ :=
  (List.range (r/2)).foldl
    (fun v j => up (v*((2*j+1:ℕ):ℚ)/(2*d)))
    (sqrtUp ((22/7:ℚ)/(4*d)))

def tail2 (d a : ℚ) : ℚ :=
  let c := 2*d*a
  up (expNegUpper (d*a*a)*(a*a/c+2*a/c^2+2/c^3))

def volume (c N vu : ℚ) : ℚ :=
  up (4*expNegUpper (c*N)*((22/7:ℚ)*sqrtUp (vu*N))^3/3)

structure Row where
  i : ℕ
  w : ℕ
  pLo : ℚ
  pHi : ℚ
  vLo : ℚ
  vHi : ℚ
  v2Lo : ℚ
  v2Hi : ℚ
  aLo : ℚ
  aHi : ℚ
  bLo : ℚ
  bHi : ℚ
  ratioLo : ℚ
  ratioHi : ℚ

def row (zl zu : ℚ) (i : ℕ) : Row :=
  let w := 2^i
  let x := zl^w
  let y := zu^w
  let p := down (x/(1+x))
  let P := up (y/(1+y))
  let q := down (x*x/(1+x*x))
  let Q := up (y*y/(1+y*y))
  ⟨i,w,p,P,down (p*(1-p)),up (P*(1-P)),
    down (q*(1-q)),up (Q*(1-Q)),
    down (zl^(w-1)/(1+y)^2),up (zu^(w-1)/(1+x)^2),
    down (zl^(2*w-1)/(1+y*y)^2),up (zu^(2*w-1)/(1+x*x)^2),
    down (x*(1+x)^2/(1+y*y)^2),up (y*(1+y)^2/(1+x*x)^2)⟩

def sineLowerSq (x : ℚ) : ℚ := (1-x*x/6)^2

def weightedLayer (r : Row) (a : ℚ) (count : ℕ) : Bool :=
  decide (r.i<count ∧ (r.w:ℚ)*a≤1)

def weightU (r : Row) (a : ℚ) (count : ℕ) : ℚ :=
  let t := (r.w:ℚ)*a
  if weightedLayer r a count then
    up (t*t/2*max 0 (sineLowerSq (t/2)-2*r.ratioLo*sineLowerSq t))
  else 0

def margin (N zl zu a : ℚ) (count : ℕ) : ℚ :=
  let M := max 2048 (N/zu)
  let rs := (List.range 6).map (row zl zu)
  let vl := down (sumQ (rs.map (fun r =>
    2*(r.w:ℚ)*r.aLo*(1-(r.w:ℚ)/M))))
  let vu := up (sumQ (rs.map (fun r => 2*(r.w:ℚ)*r.aHi))+pad)
  let r0 := row zl zu 0
  let r1 := row zl zu 1
  let u0 := weightU r0 a count
  let u1 := weightU r1 a count
  let K0 := up (1/(1-u0))
  let K1 := up (1/(1-u1))
  let den0 := 1-u0-u1*r0.ratioHi
  let den1 := 1-2*u1*r1.vHi
  let K := up (K1/den0/den1)
  let initD := up (sqrtUp (1+2*u0*K0*K0)/sqrtDown N)
  let (_,_,D,DV,J3,J4,good) :=
    rs.foldl (fun (L1,L2,D,DV,J3,J4,good) r =>
      let w := (r.w:ℚ)
      let x := zu^(r.w/2)
      let rho := up (x*(1+x)/(2*(1+x*x)))
      let ki := up (1/(1-weightU r a count))
      let L1 := if r.i=0 then L1 else up (ki/2+r.pHi/2+rho*L1)
      let L2 := if r.i=0 then L2 else up ((3/4)*ki+r.pHi/2+rho*L2)
      let rat := down (zl^r.w*(1+zl^r.w)/(1+zl^(2*r.w)))
      let D := D+(if r.i=0 then 0 else
        up (2*w*(1-rat)*min (up (L2/sqrtDown N))
          (sqrtUp (L2*zu^(r.w-1)/w))))
      let rrlo := down (zl^r.w*(1+zl^r.w)/(1+zu^(2*r.w))^2)
      let rrhi := up (zu^r.w*(1+zu^r.w)/(1+zl^(2*r.w))^2)
      let dv := up (w*w*max (|2*(1-r.pHi)-4*rrhi|)
        (|2*(1-r.pLo)-4*rrlo|)*min (L1/N) (zu^(r.w-1)/w))
      let b3 := up (w*w*max (2*r.aHi*(1-2*r.vLo)) (8*r.bHi*(1-2*r.v2Lo)))
      let b4 := up (w^3*max (2*r.aHi) (16*r.bHi))
      (L1,L2,D,DV+dv,J3+b3,J4+b4,
        good && decide (L1≤3/2 ∧ L2≤7/4 ∧ weightU r a count<1)))
      (up (K0/2),up ((3/4)*K0),initD,0,pad,pad,true)
  let D := D+pad
  let DV := DV+pad
  let damp := sumQ (rs.map (fun r =>
    let t := (r.w:ℚ)*a
    let o := r.aLo*sineLowerSq (t/2)
    let g := if weightedLayer r a count then o else min o (2*r.bLo*sineLowerSq t)
    if t≤2 then (r.w:ℚ)*max 0 (1-3*(r.w:ℚ)/M)*g else 0))
  let d := down (damp/vu)
  let s0 := down (a*sqrtDown (vl*N))
  let err := up (K*((D*D+DV)/(2*vl)*gaussI d 4+
      (D*J3/(6*sqrtDown N)+J4/(24*N))/(vl*vl)*gaussI d 6+
      J3*J3/(72*vl^3*N)*gaussI d 8))
  let c := down (a*a*(1-a*a/12)/(1+zu)^2)
  let tail := volume c N vu+tail2 (1/2) s0+up (1/(2*vl*N))
  if good && decide (0<den0 ∧ 0<den1 ∧ 0<vl ∧ 0<vu ∧ 0<d ∧
      0<s0 ∧ 2≤c*N ∧ 0≤u0 ∧ u0<1 ∧ 0≤u1 ∧ u1<1) then
    down (6/5-err-tail)
  else -1

def bandN (b : ℕ) : ℚ :=
  match b with
  | 0 => 49 | 1 => 64 | 2 => 96 | 3 => 128 | 4 => 192
  | 5 => 256 | 6 => 384 | 7 => 512 | 8 => 768 | _ => 1024

def zMax (b : ℕ) : ℚ :=
  if b<9 then min (1/3) (bandN (b+1)/2048) else 1/3

/-- Select only cutoffs and whether the second layer is weighted.
These are not acceptance certificates or stored curvature margins. -/
def select (b j : ℕ) : ℕ × ℕ :=
  match b with
  | 0 => (10,2)
  | 1 => (8,1)
  | 2 => (7,1)
  | 3 => (if j<4 then 6 else 7,1)
  | 4 => if j<2 then (5,1) else if j<6 then (6,1) else (5,2)
  | 5 => (5,if j<3 then 1 else 2)
  | 6 => if j<2 then (4,1) else if j<7 then (4,2) else (5,2)
  | 7 => (4,if j=0 then 1 else 2)
  | 8 => (if j<5 then 3 else 4,if j=0 then 1 else 2)
  | _ => (3,if j=0 then 1 else 2)

def cellMargin (b j : ℕ) : ℚ :=
  let (a,k) := select b j
  margin (bandN b) ((j:ℚ)*zMax b/8) (((j+1:ℕ):ℚ)*zMax b/8) ((a:ℚ)/16) k

def cellAccepted (b j : ℕ) : Bool :=
  decide ((1/10:ℚ)<cellMargin b j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem band0_accepted (i : Fin 8) : cellAccepted 0 i.val = true := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem band1_accepted (i : Fin 8) : cellAccepted 1 i.val = true := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem band2_accepted (i : Fin 8) : cellAccepted 2 i.val = true := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem band3_accepted (i : Fin 8) : cellAccepted 3 i.val = true := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem band4_accepted (i : Fin 8) : cellAccepted 4 i.val = true := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem band5_accepted (i : Fin 8) : cellAccepted 5 i.val = true := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem band6_accepted (i : Fin 8) : cellAccepted 6 i.val = true := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem band7_accepted (i : Fin 8) : cellAccepted 7 i.val = true := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem band8_accepted (i : Fin 8) : cellAccepted 8 i.val = true := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem band9_accepted (i : Fin 8) : cellAccepted 9 i.val = true := by
  fin_cases i <;> decide +kernel

theorem all_cells_accepted (b : Fin 10) (j : Fin 8) :
    cellAccepted b.val j.val = true := by
  fin_cases b
  · exact band0_accepted j
  · exact band1_accepted j
  · exact band2_accepted j
  · exact band3_accepted j
  · exact band4_accepted j
  · exact band5_accepted j
  · exact band6_accepted j
  · exact band7_accepted j
  · exact band8_accepted j
  · exact band9_accepted j

#print axioms all_cells_accepted

end Swarm.BBFM7.WeightedLargeTiltReplay
