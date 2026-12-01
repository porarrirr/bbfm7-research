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
    shift tone (point (r0.ac*(a:ℚ))) (roundBox (bpow r0.ratio a)))]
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
        let x := r.ac*(b:ℚ)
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

def classCosts (rs : List Row) (h : ℕ) (zl zu : ℚ) : Option (ℚ×ℚ) :=
  let fine := rs.take h
  let coarse := rs.drop h
  if h<2 ∨ h>6 ∨ fine.all (fun r => decide (r.ratio.hi<9999/10000)) = false then none
  else
    let Slo := 4/(1-zl)
    let Shi := 4/(1-zu)
    let costs := (List.range (2^(h-1))).foldl (fun acc e =>
      (classMoments fine e).foldl (fun a b =>
        match a,b with
        | some (A,An), some (_,mh,v) =>
          let diff := mh-Slo
          some (max A (su (Shi^2+v+(max 0 diff)^2)),
            max An (up ((su (v+diff^2)+diff)/2)))
        | _,_ => none) acc) (some (0,0))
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


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_00 : classAccept 0 8 3 35 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_01 : classAccept 8 16 3 34 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_02 : classAccept 16 24 3 33 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_03 : classAccept 24 32 3 32 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_04 : classAccept 32 40 3 31 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_05 : classAccept 40 48 4 30 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_06 : classAccept 48 56 4 29 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_07 : classAccept 56 64 4 28 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_08 : classAccept 64 72 4 27 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_09 : classAccept 72 80 4 26 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_10 : classAccept 80 88 4 25 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_11 : classAccept 88 96 4 24 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_12 : classAccept 96 104 4 23 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_13 : classAccept 104 112 4 23 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_14 : classAccept 112 120 4 22 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_15 : classAccept 120 128 4 21 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_16 : classAccept 128 136 4 21 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_17 : classAccept 136 144 4 20 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_18 : classAccept 144 152 4 19 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_19 : classAccept 152 160 4 18 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_20 : classAccept 160 164 5 18 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_21 : classAccept 164 168 5 17 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_22 : classAccept 168 172 5 17 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_23 : classAccept 172 176 5 17 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_24 : classAccept 176 180 5 16 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_25 : classAccept 180 184 5 16 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_26 : classAccept 184 192 5 16 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_27 : classAccept 192 200 5 15 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_28 : classAccept 200 208 5 14 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_29 : classAccept 208 212 5 14 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_30 : classAccept 212 216 5 13 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_31 : classAccept 216 220 5 13 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_32 : classAccept 220 224 5 13 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_33 : classAccept 224 226 5 12 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_34 : classAccept 226 228 5 12 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_35 : classAccept 228 230 5 12 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_36 : classAccept 230 231 6 12 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_37 : classAccept 231 232 6 12 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_38 : classAccept 232 233 6 12 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_39 : classAccept 233 234 6 12 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_40 : classAccept 234 235 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_41 : classAccept 235 236 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_42 : classAccept 236 237 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_43 : classAccept 237 238 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_44 : classAccept 238 240 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_45 : classAccept 240 242 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_46 : classAccept 242 244 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_47 : classAccept 244 246 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_48 : classAccept 246 248 6 10 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_49 : classAccept 248 250 6 10 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_50 : classAccept 250 252 6 10 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_51 : classAccept 252 253 6 10 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_52 : classAccept 253 254 6 10 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_53 : classAccept 254 255 6 10 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminal_cell_54 : classAccept 255 256 6 9 = true := by
  decide +kernel

theorem all_terminal_cells_accepted :
    cells.all (fun c => classAccept c.l c.u c.h c.a) = true := by
  simp only [cells,List.all_cons,List.all_nil,Bool.true_and,
    terminal_cell_00,
    terminal_cell_01,
    terminal_cell_02,
    terminal_cell_03,
    terminal_cell_04,
    terminal_cell_05,
    terminal_cell_06,
    terminal_cell_07,
    terminal_cell_08,
    terminal_cell_09,
    terminal_cell_10,
    terminal_cell_11,
    terminal_cell_12,
    terminal_cell_13,
    terminal_cell_14,
    terminal_cell_15,
    terminal_cell_16,
    terminal_cell_17,
    terminal_cell_18,
    terminal_cell_19,
    terminal_cell_20,
    terminal_cell_21,
    terminal_cell_22,
    terminal_cell_23,
    terminal_cell_24,
    terminal_cell_25,
    terminal_cell_26,
    terminal_cell_27,
    terminal_cell_28,
    terminal_cell_29,
    terminal_cell_30,
    terminal_cell_31,
    terminal_cell_32,
    terminal_cell_33,
    terminal_cell_34,
    terminal_cell_35,
    terminal_cell_36,
    terminal_cell_37,
    terminal_cell_38,
    terminal_cell_39,
    terminal_cell_40,
    terminal_cell_41,
    terminal_cell_42,
    terminal_cell_43,
    terminal_cell_44,
    terminal_cell_45,
    terminal_cell_46,
    terminal_cell_47,
    terminal_cell_48,
    terminal_cell_49,
    terminal_cell_50,
    terminal_cell_51,
    terminal_cell_52,
    terminal_cell_53,
    terminal_cell_54]

#print axioms all_terminal_cells_accepted
end Swarm.BBFM7.TerminalResidueReplay
