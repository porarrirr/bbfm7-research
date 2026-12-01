import Swarm.Contributions.BBFM7AdaptiveLiteralCover

/-! Proof-level staging of the identical scalar evaluator. The literal
row and preparation checkpoints are all proved by kernel decisions.
No numerical approximation or acceptance bit is introduced. -/

namespace Swarm.BBFM7.DirectedScalarReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

deriving instance DecidableEq for Row

structure ReplayPrep where
  vl : ℚ
  vu : ℚ
  amin : ℚ
  B3 : ℚ
  B4 : ℚ
  D : ℚ
  A : ℚ
  An : ℚ
  Ap : ℚ
  deriving DecidableEq

def marginFromRows (rs : List Row) (N : ℚ) (U : Option ℚ) : ℚ :=
  let vl := sumQ ((rs.filter (fun r => r.j≥9)).map
    (fun r => down (2*r.tl*r.vl*(1-r.tu/N))))
  let vu := sumQ (rs.map (fun r => up (2*r.tu*r.vh)))+1/8192+1/10^8
  let g0 := groups rs none
  let amin := match U with
    | none => down (2*damp g0 N 0 vu)
    | some _ => down (sumQ (g0.map (fun x =>
        down (x.row.tl*min x.o x.g*(1-x.row.tu/N))))/vu)
  let B3 := sumQ (rs.map Row.b3)+1/10^6
  let B4 := sumQ (rs.map Row.b4)+1/10^6
  let D := sumQ (rs.map (fun r =>
    let cap := match U with
      | none => 1/r.tl
      | some u => u/r.tl
    let cap := if r.pl>0 then min cap
      (match U with | none => (3/2)/(r.pl*N) | some _ => (3/2)/r.pl) else cap
    up (r.vd*cap)))+
      (match U with | none => (1/10^5)/N | some _ => 1/10^5)
  let ds := (List.range 4).map (fun i => dominator rs N (i+1) 4 U)
  let (A,An,Ap) := ds.foldl (fun (a,n,p) (x,y,z) => (min a x,min n y,min p z))
    (dominator rs N 1 4 U)
  let normN := match U with | none => 1 | some _ => N
  let base := 1-(3/2)*D/(vl*normN)-(13/5)*A*A/(vl*normN)
  let G := down ((1253/1000)*base)
  let B : ℚ := 9/32
  let smin := sqrtDown (N*vl)
  let smax := U.map (fun u => sqrtUp (u*vu))
  let s0 := B*smin
  let (e6,e8,ep) := (List.range 9).foldl (fun (e6,e8,ep) i =>
    let al := B*(i:ℚ)/8
    let bu := min B (B*((i+1:ℕ):ℚ)/8)
    let gs := groups rs (some bu)
    let d := damp gs N 2 vu
    let aa := al*smin
    let bb := if i<8 then some (bu*smin) else smax.map (B*·)
    let cc := moment d aa bb 6
    let w6 := reward gs N aa bb d 6 vu 1
    let w8 := reward gs N aa bb d 8 vu 1
    let w26 := reward gs N aa bb d 6 vu 2
    (e6+w6,e8+w8,ep+up (min (An*cc) (Ap*sqrtUp (cc*w26))))) (0,0,0)
  let gb := groups rs (some B)
  let d := damp gb N 2 vu
  let bb := smax.map (B*·)
  let e6 := min e6 (reward gb N 0 bb d 6 vu 1)
  let e8 := min e8 (reward gb N 0 bb d 8 vu 1)
  let ep := min ep (up (An*moment d 0 bb 6))
  let err := up (B4*e6/(24*vl*vl*N)+B3*B3*e8/(72*vl^3*N)+
    B3*ep/(6*vl*vl*(match U with | none => sqrtDown N | some _ => N)))
  let slabs := B::((List.range 33).map (fun i => (i:ℚ)/16)).filter (fun s => s>B)
  let t2 := sumQ ((slabs.zip (slabs.drop 1++[2])).map (fun (al,bu) =>
    let gs := groups rs (some bu)
    let dd := damp gs N 0 vu
    let aa := al*smin
    let bb := if al<2 then some (bu*smin) else smax.map (2*·)
    reward gs N aa bb dd 2 vu 1))
  let t2 := t2+tailExp2 (sqrtDown N/25) (2*smin)+2*tailExp2 (sqrtDown N/80) (8*smin)
  let ref := up (reward g0 N s0 none (amin/2) 2 vu 1+
    reward g0 N 0 none (amin/2) 4 vu 1/(768*N*vl))
  if 1<vl ∧ vu<25/16 ∧ 16/25≤amin ∧ 0<base ∧ 0<d ∧
     (List.range 9).all (fun i => decide (0<damp
        (groups rs (some (min B (B*((i+1:ℕ):ℚ)/8)))) N 2 vu)) ∧
     slabs.all (fun s => decide (0<damp (groups rs
        (some (if s=B then 5/16 else min 2 (s+1/16)))) N 0 vu))
  then down (G-err-t2-ref)
  else -100

theorem margin_eq_fromRows (a b N : ℚ) (U : Option ℚ) :
    margin a b N U = marginFromRows ((List.range 19).map (row a b)) N U := rfl

def replayPrep (rs : List Row) (N : ℚ) (U : Option ℚ) : ReplayPrep :=
  let vl := sumQ ((rs.filter (fun r => r.j≥9)).map
    (fun r => down (2*r.tl*r.vl*(1-r.tu/N))))
  let vu := sumQ (rs.map (fun r => up (2*r.tu*r.vh)))+1/8192+1/10^8
  let g0 := groups rs none
  let amin := match U with
    | none => down (2*damp g0 N 0 vu)
    | some _ => down (sumQ (g0.map (fun x =>
        down (x.row.tl*min x.o x.g*(1-x.row.tu/N))))/vu)
  let B3 := sumQ (rs.map Row.b3)+1/10^6
  let B4 := sumQ (rs.map Row.b4)+1/10^6
  let D := sumQ (rs.map (fun r =>
    let cap := match U with
      | none => 1/r.tl
      | some u => u/r.tl
    let cap := if r.pl>0 then min cap
      (match U with | none => (3/2)/(r.pl*N) | some _ => (3/2)/r.pl) else cap
    up (r.vd*cap)))+
      (match U with | none => (1/10^5)/N | some _ => 1/10^5)
  let ds := (List.range 4).map (fun i => dominator rs N (i+1) 4 U)
  let (A,An,Ap) := ds.foldl (fun (a,n,p) (x,y,z) => (min a x,min n y,min p z))
    (dominator rs N 1 4 U)
  ⟨vl,vu,amin,B3,B4,D,A,An,Ap⟩

def marginFromPrep (rs : List Row) (N : ℚ) (U : Option ℚ) (p : ReplayPrep) : ℚ :=
  let vl := p.vl
  let vu := p.vu
  let amin := p.amin
  let B3 := p.B3
  let B4 := p.B4
  let D := p.D
  let A := p.A
  let An := p.An
  let Ap := p.Ap
  let g0 := groups rs none
  let normN := match U with | none => 1 | some _ => N
  let base := 1-(3/2)*D/(vl*normN)-(13/5)*A*A/(vl*normN)
  let G := down ((1253/1000)*base)
  let B : ℚ := 9/32
  let smin := sqrtDown (N*vl)
  let smax := U.map (fun u => sqrtUp (u*vu))
  let s0 := B*smin
  let (e6,e8,ep) := (List.range 9).foldl (fun (e6,e8,ep) i =>
    let al := B*(i:ℚ)/8
    let bu := min B (B*((i+1:ℕ):ℚ)/8)
    let gs := groups rs (some bu)
    let d := damp gs N 2 vu
    let aa := al*smin
    let bb := if i<8 then some (bu*smin) else smax.map (B*·)
    let cc := moment d aa bb 6
    let w6 := reward gs N aa bb d 6 vu 1
    let w8 := reward gs N aa bb d 8 vu 1
    let w26 := reward gs N aa bb d 6 vu 2
    (e6+w6,e8+w8,ep+up (min (An*cc) (Ap*sqrtUp (cc*w26))))) (0,0,0)
  let gb := groups rs (some B)
  let d := damp gb N 2 vu
  let bb := smax.map (B*·)
  let e6 := min e6 (reward gb N 0 bb d 6 vu 1)
  let e8 := min e8 (reward gb N 0 bb d 8 vu 1)
  let ep := min ep (up (An*moment d 0 bb 6))
  let err := up (B4*e6/(24*vl*vl*N)+B3*B3*e8/(72*vl^3*N)+
    B3*ep/(6*vl*vl*(match U with | none => sqrtDown N | some _ => N)))
  let slabs := B::((List.range 33).map (fun i => (i:ℚ)/16)).filter (fun s => s>B)
  let t2 := sumQ ((slabs.zip (slabs.drop 1++[2])).map (fun (al,bu) =>
    let gs := groups rs (some bu)
    let dd := damp gs N 0 vu
    let aa := al*smin
    let bb := if al<2 then some (bu*smin) else smax.map (2*·)
    reward gs N aa bb dd 2 vu 1))
  let t2 := t2+tailExp2 (sqrtDown N/25) (2*smin)+2*tailExp2 (sqrtDown N/80) (8*smin)
  let ref := up (reward g0 N s0 none (amin/2) 2 vu 1+
    reward g0 N 0 none (amin/2) 4 vu 1/(768*N*vl))
  if 1<vl ∧ vu<25/16 ∧ 16/25≤amin ∧ 0<base ∧ 0<d ∧
     (List.range 9).all (fun i => decide (0<damp
        (groups rs (some (min B (B*((i+1:ℕ):ℚ)/8)))) N 2 vu)) ∧
     slabs.all (fun s => decide (0<damp (groups rs
        (some (if s=B then 5/16 else min 2 (s+1/16)))) N 0 vu))
  then down (G-err-t2-ref)
  else -100

theorem marginFromRows_eq_prep (rs : List Row) (N : ℚ) (U : Option ℚ) :
    marginFromRows rs N U = marginFromPrep rs N U (replayPrep rs N U) := by
  unfold marginFromRows marginFromPrep replayPrep
  first
  | rfl
  | dsimp only
    generalize ((List.range 4).map (fun i => dominator rs N (i+1) 4 U)).foldl
      (fun (a,n,p) (x,y,z) => (min a x,min n y,min p z))
      (dominator rs N 1 4 U) = q
    rcases q with ⟨A,An,Ap⟩
    rfl

theorem adaptive_accepted_staged (b i : ℕ) (rs : List Row) (p : ReplayPrep)
    (hrows : (List.range 19).map
      (row ((adaptiveLeft b i:ℚ)/256) ((adaptiveRight b i:ℚ)/256)) = rs)
    (hp : replayPrep rs (band b).1 (band b).2 = p)
    (h : decide ((9/500:ℚ) < marginFromPrep rs (band b).1 (band b).2 p) = true) :
    adaptiveAccepted b i = true := by
  unfold adaptiveAccepted
  rw [margin_eq_fromRows, hrows, marginFromRows_eq_prep, hp]
  exact h

#print axioms marginFromRows_eq_prep
#print axioms adaptive_accepted_staged
end Swarm.BBFM7.DirectedScalarReplay
