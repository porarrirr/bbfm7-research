import Swarm.Contributions.BBFM7PositiveCarryReplay

/-!
Extend the positive residue DP by the number of forced quotient carries.
The terminal-completion mixture theorem requires every cumulative class,
not just the unrestricted residue law. No numerical margin is stored.
The closed kernel decisions below are proof attempts pending Research CI.
-/
namespace Swarm.BBFM7.TerminalResidueReplay

open Swarm.BBFM7.PositiveCarryReplay

/-- State bucket c contains precisely the moment triple for each last
residue digit with c forced carries. No subtraction of positive sums. -/
def residueBuckets (rs : List Row) (parity : ℕ)
    (ps : List Box) (cs : List ℚ) : List (List Triple) :=
  let h := rs.length
  let r0 := rs.getD 0 default
  let start := [(List.range (rad h 0)).map (fun a =>
    shift tone (point (r0.ac*((a:ℕ):ℚ))) (roundBox (bpow r0.ratio a)))]
  (List.range (h-1)).foldl (fun v j =>
    let i := j+1
    let e := (parity/2^j)%2
    let r := rs.getD i default
    let P := ps.getD i bone
    let C := cs.getD i 0
    (List.range (i+1)).map (fun cnt =>
      let below := v.getD cnt []
      let above := if cnt=0 then [] else v.getD (cnt-1) []
      (List.range (rad h i)).map (fun b =>
        let k := 2*b+e+1
        let x := r.ac*((b:ℕ):ℚ)
        let w := bpow r.ratio b
        tadd (shift (tsum (below.take k)) (point x) (roundBox w))
          (shift (tsum (above.drop k)) (point (x+C))
            (roundBox (exactMul w P)))))) start

def cumulative (bs : List (List Triple)) : List Triple :=
  (List.range bs.length).map (fun j => tsum ((bs.take (j+1)).map tsum))

def classMoment (ps : List Box) (cs : List ℚ) (t : Triple) :
    Option (ℚ×ℚ×ℚ) :=
  if t.mass.lo≤0 then none
  else
    let mu := bdiv t.first t.mass
    let sec := bdiv t.second t.mass
    let v := sec.hi-mu.lo^2
    if v<0 ∨ mu.lo<0 then none
    else
      let (ml,mh,V) := (ps.zip cs).foldl (fun (ml,mh,V) (p,c) =>
        (ml+c*p.lo/(1-p.lo),mh+c*p.hi/(1-p.hi),V+c*c*p.hi/(1-p.hi)^2))
        (mu.lo,mu.hi,v)
      some (down ml,up mh,up V)

def classMoments (rs : List Row) (parity : ℕ) : List (Option (ℚ×ℚ×ℚ)) :=
  if rs.isEmpty || !(rs.all (fun r => decide
      (0<r.ratio.lo ∧ r.ratio.lo≤r.ratio.hi ∧ r.ratio.hi<1 ∧ 0≤r.ac))) then [none]
  else
    let ps := (List.range rs.length).map (suffixRatio rs)
    let cs := (List.range rs.length).map (suffixScore rs)
    if ps.all (fun p => decide (0<p.lo ∧ p.lo≤p.hi ∧ p.hi<1)) = false then [none]
    else (cumulative (residueBuckets rs parity ps cs)).map (classMoment ps cs)

abbrev costOf (Slo Shi : ℚ) (x : ℚ×ℚ×ℚ) : ℚ×ℚ :=
  let (_,mh,v) := x
  let d := mh-Slo
  (su (Shi^2+v+(max 0 d)^2),up ((su (v+d^2)+d)/2))

abbrev costStep (Slo Shi : ℚ) (acc : Option (ℚ×ℚ))
    (x : Option (ℚ×ℚ×ℚ)) : Option (ℚ×ℚ) :=
  match acc,x with
  | some a,some x =>
    let c := costOf Slo Shi x
    some (max a.1 c.1,max a.2 c.2)
  | _,_ => none

abbrev parityStep (rs : List Row) (Slo Shi : ℚ)
    (acc : Option (ℚ×ℚ)) (e : ℕ) : Option (ℚ×ℚ) :=
  (classMoments rs e).foldl (costStep Slo Shi) acc

abbrev rawCosts (rs : List Row) (H : ℕ) (zl zu : ℚ) : Option (ℚ×ℚ) :=
  (List.range (2^(H-1))).foldl
    (parityStep (rs.take H) (4/(1-zl)) (4/(1-zu))) (some (0,0))

def classCosts (rs : List Row) (h : ℕ) (zl zu : ℚ) : Option (ℚ×ℚ) :=
  let fine := rs.take h
  let coarse := rs.drop h
  if h<2 ∨ h>6 ∨ fine.all (fun r => decide (r.ratio.hi<9999/10000)) = false then none
  else
    let Slo := 4/(1-zl)
    let Shi := 4/(1-zu)
    let costs := (List.range (2^(h-1))).foldl (parityStep fine Slo Shi) (some (0,0))
    match costs with
    | none => none
    | some (A,An) => some
      (up (A/sl M+1/10^9+sumQ (coarse.map coarseSq)),
       up (An/sl M+1/10^9+sumQ (coarse.map coarseFirst)))

def classBounds (zl zu : ℚ) (h : ℕ) : Option Bounds :=
  let rs := rows zl zu
  let vl := down (sumQ (rs.map (fun r => 2*r.w*r.vl*(1-r.w/M))))
  let vu := up (sumQ (rs.map (fun r => 2*r.w*r.vh))+pad)
  let amin := down (sumQ (rs.map
    (fun r => r.w*min (2*r.vl) (4*r.ul)*(1-r.w/M)))/vu)
  let D := sumQ (rs.map (fun r =>
    let cap := if r.pl=0 then 1/r.w else min (1/r.w) ((3/2)/(r.pl*M))
    up (r.w*r.w*max 0 (4*r.uh-2*r.vl)*cap)))
  let J3 := pad+sumQ (rs.map (fun r =>
    up (r.w^2*max (2*r.vh*(1-2*r.pl)) (8*r.uh*(1-2*r.ql)))))
  let J4 := pad+sumQ (rs.map (fun r => up (r.w^3*
    max (2*max (r.vh*(1-3*r.vl)) (3*r.vh^2))
        (16*max (r.uh*(1-3*r.ul)) (3*r.uh^2)))))
  match classCosts rs h zl zu with
  | none => none
  | some (A,An) => some ⟨rs,vl,vu,amin,D,J3,J4,A,An⟩


def classMargin (zl zu : ℚ) (h : ℕ) (a : ℚ) : Option ℚ :=
  match classBounds zl zu h with
  | none => none
  | some b =>
    let vl := b.vl
    let vu := b.vu
    let amin := b.amin
    let d := damping b.rs vu a 2
    if vl≤0 ∨ vu≤0 ∨ sl amin≤0 ∨ d≤0 ∨ sl M≤0 then none
    else
      let av := 1+b.D/vl
      let c := min 1 (amin/(16/25))
      let bracket := 1-(3/2)*max 0 (av/c-1)-(8/5)*b.A^2/(vl*c)
      if bracket≤0 ∨ c≤0 then none
      else
        let G0 := down ((5/4)*bracket/(c*su c))
        let e4 := up ((b.An*b.J3/(6*sl M)+b.J4/(24*M))/vl^2)
        let e6 := up (b.J3*b.J3/(72*vl^3*M))
        let err := up (e4*gaussianI d 6+e6*gaussianI d 8)
        let v0 := (b.rs.getD 0 default).vl
        let c0 := 2*(1-2/M)*v0*(23/48)^2
        if c0*M<2 ∨ v0*M<2 then none
        else
          match middleTail b.rs vl vu 8 a with
          | none => none
          | some tail =>
            let ref := gaussianTail2 (amin/2) (a*sl (vl*M))+
              gaussianI (amin/2) 4/(12*vl*M)
            some (down (G0-err-tail-volumePay c0 vu-volumePay v0 vu-ref))


def classAccept (l u h a : ℕ) : Bool :=
  if l<u ∧ u≤256 ∧ 2≤h ∧ h≤6 ∧ 0<a ∧ a≤256 ∧
      cutoff a≤1-zAt u ∧ 4*cutoff a/(1-zAt u)≤3 then
    match classMargin (zAt l) (zAt u) h (cutoff a) with
    | some q => decide (1/20<q)
    | none => false
  else false


end Swarm.BBFM7.TerminalResidueReplay
