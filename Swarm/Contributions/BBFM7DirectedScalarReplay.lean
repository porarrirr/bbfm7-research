import Swarm.Contributions.BBFM7DirectedExp
import Mathlib.Data.Nat.Sqrt

/-! Pure rational implementation of the #418 single-layer, upper-only
small-tilt checker, using the directed integer exponential evaluator.
No generated table of accepted margins is imported. All decisions
recompute the scalar budgets. The analytic transport from these budgets
to the literal signed integral is deliberately NOT asserted here. -/

namespace Swarm.BBFM7.DirectedScalarReplay

open DirectedExp

def grid : ℕ := 10^20

def down (x : ℚ) : ℚ := ((⌊x*(grid:ℚ)⌋:ℤ):ℚ)/(grid:ℚ)
def up (x : ℚ) : ℚ := -down (-x)

theorem down_le (x : ℚ) : down x ≤ x := by
  unfold down
  apply (div_le_iff₀ (by norm_num [grid] : (0:ℚ) < grid)).2
  exact Int.floor_le _

theorem le_up (x : ℚ) : x ≤ up x := by
  unfold up
  linarith only [down_le (-x)]

def expBoxR (x : ℚ) (r : ℕ) : ℚ × ℚ :=
  if x < 0 ∨ x > (2:ℚ)^r then (0,1)
  else
    let p := expBounds grid x.num.toNat x.den r
    ((p.1:ℚ)/grid, (p.2:ℚ)/grid)

def expBox (x : ℚ) : ℚ × ℚ := expBoxR x 32

/-- Lower-resolution enclosure used only after the literal rows have been
constructed. It remains a kernel-checked outward enclosure. -/
def expBoxFast (x : ℚ) : ℚ × ℚ := expBoxR x 18

def sqrtDown (x : ℚ) : ℚ :=
  (Nat.sqrt ((x.num.toNat*grid*grid)/x.den):ℚ)/grid
def sqrtUp (x : ℚ) : ℚ := sqrtDown x+1/(grid:ℚ)

def powLoop (r : ℚ) : ℕ → ℕ → (ℚ × ℚ) → (ℚ × ℚ) → ℚ × ℚ
  | 0, _, a, _ => a
  | f+1, k, a, b =>
    if k=0 then a else
      let a' := if k%2=1 then (down (a.1*b.1), up (a.2*b.2)) else a
      powLoop r f (k/2) a' (down (b.1*b.1), up (b.2*b.2))

def powBox (r : ℚ) (k : ℕ) : ℚ × ℚ :=
  powLoop r (Nat.log2 k+1) k (1,1) (r,r)

def geom (r : ℚ) (K : ℕ) : ℚ × ℚ × ℚ :=
  let (l,h) := powBox r K
  let ml := max 0 (down (r*(1-h)/(1-r)))
  let mh := up (r*(1-l)/(1-r))
  let e2 := up (r*((1+r)-((2*(K:ℚ)+1)-(2*(K:ℚ)-1)*r)*l)/(1-r)^2)
  (ml,mh,up (max 0 (e2-ml*ml)))

def sumQ (xs : List ℚ) : ℚ := xs.foldl (·+·) 0

def gaussianI (d : ℚ) (r : ℕ) : ℚ :=
  let base := if r%2=1 then up (1/(2*d)) else up ((887/1000:ℚ)/sqrtDown d)
  (List.range (r/2)).foldl
    (fun b k => up (b*((2*k+1+r%2:ℕ):ℚ)/(2*d))) base

def tail (d a : ℚ) (r : ℕ) : ℚ :=
  if a=0 then gaussianI d r else
    let e := (expBoxFast (d*a*a)).2
    let b0 := if r%2=1 then up (e/(2*d))
      else up (min (gaussianI d 0) (e/(2*d*a)))
    (List.range (r/2)).foldl (fun b k =>
      let n := 2*k+1+r%2
      up ((a^n*e+(n:ℚ)*b)/(2*d))) b0

def secantData (a b ap bp ea eb : ℚ) (r : ℕ) : ℚ :=
  if a=b then 0 else
    let v := (bp-ap)/(r+1:ℚ)
    let v2 := (bp*b*b-ap*a*a)/(r+3:ℚ)
    let w := (v2-a*a*v)/(b*b-a*a)
    up (ea*(v-w)+eb*w)

def secant (d a b : ℚ) (r : ℕ) : ℚ :=
  secantData a b (a^(r+1)) (b^(r+1))
    (expBoxFast (d*a*a)).2 (expBoxFast (d*b*b)).2 r

def arc (d a b : ℚ) (r : ℕ) : ℚ :=
  let c := (a+b)/2
  let ap := a^(r+1)
  let cp := c^(r+1)
  let bp := b^(r+1)
  let ea := (expBoxFast (d*a*a)).2
  let ec := (expBoxFast (d*c*c)).2
  let eb := (expBoxFast (d*b*b)).2
  secantData a c ap cp ea ec r+secantData c b cp bp ec eb r

def moment (d a : ℚ) (b : Option ℚ) (r : ℕ) : ℚ :=
  match b with
  | none => tail d a r
  | some v => arc d a v r

def tailExp2 (d a : ℚ) : ℚ :=
  up ((expBoxFast (d*a)).2*(a^2/d+2*a/d^2+2/d^3))

structure Row where
  j : ℕ
  tl : ℚ
  tu : ℚ
  pl : ℚ
  vl : ℚ
  vh : ℚ
  v2l : ℚ
  v2h : ℚ
  ac : ℚ
  rho : ℚ
  b3 : ℚ
  b4 : ℚ
  vd : ℚ

def row (a b : ℚ) (j : ℕ) : Row :=
  let w := (2:ℚ)^j/4096
  let tl := a*w
  let tu := b*w
  let yl := (expBox tu).1
  let yh := (expBox tl).2
  let pl := down (yl/(1+yl))
  let ph := up (yh/(1+yh))
  let p2l := down (yl*yl/(1+yl*yl))
  let p2h := up (yh*yh/(1+yh*yh))
  let vl := down (pl*(1-pl))
  let vh := min (1/4) (up (min (1/2) ph*(1-min (1/2) ph)))
  let v2l := down (p2l*(1-p2l))
  let v2h := min (1/4) (up (min (1/2) p2h*(1-min (1/2) p2h)))
  let ac := max 0 (up (2*tu*min (min (ph-p2l) (yh*(1-yl)/((1+yl)*(1+yl*yl)))) (tu/4)))
  let rho := up (1-2*vl)
  let c3 := min (vh*(1-2*pl)) (vh*(1-2*vh))
  let c32 := min (v2h*(1-2*p2l)) (v2h*(1-2*v2h))
  let c := max vl (min vh (1/6))
  let c2 := max v2l (min v2h (1/6))
  let c4 := min vh (max (c*(1-3*c)) (3*vh*vh))
  let c42 := min v2h (max (c2*(1-3*c2)) (3*v2h*v2h))
  ⟨j,tl,tu,pl,vl,vh,v2l,v2h,ac,rho,
    up (tu^2*max (2*c3) (8*c32)),
    up (tu^3*max (2*c4) (16*c42)),
    up (tu^2*max 0 (4*v2h-2*vl))⟩

def sinc (x : ℚ) : ℚ := 1-x*x/6+x^4/120-x^6/5040

structure Group where
  row : Row
  o : ℚ
  g : ℚ

def groups (rs : List Row) (B : Option ℚ) : List Group :=
  rs.filterMap (fun r =>
    if r.j<9 then none else
      match B with
      | none => some ⟨r,down (2*r.vl),down (4*r.v2l)⟩
      | some b =>
        if b*r.tu>2 then none else
          let y := b*r.tu/2
          let y2 := y*y
          let y4 := y2*y2
          let y6 := y4*y2
          let s1 := 1-y2/6+y4/120-y6/5040
          let s2 := 1-4*y2/6+16*y4/120-64*y6/5040
          some ⟨r,down (2*r.vl*s1^2),
            down (4*r.v2l*s2^2)⟩)

def damp (gs : List Group) (N : ℚ) (omitted : ℕ) (vu : ℚ) : ℚ :=
  down ((sumQ (gs.map (fun x => down
    (x.row.tl*min x.o x.g*(1-x.row.tu/N)/2)))-9*(omitted:ℚ)/(32*N))/vu)

def Cbound (r : Row) : ℚ :=
  min (7/4) (7/8+(45/32)*(expBoxFast (r.tl/2)).2+(1/2)*(expBoxFast r.tl).2)

def rewardFromJ (gs : List Group) (N a : ℚ) (b : Option ℚ) (d : ℚ)
    (r : ℕ) (vu : ℚ) (power : ℕ) (J : ℚ) : ℚ :=
  gs.foldl (fun ans x =>
    let diff := max 0 (x.o-x.g)
    let m0 := N/x.row.tu-1
    let f := if x.row.pl=0 then 1 else min 1 (up ((3/2)/(x.row.pl*m0)))
    let c := down ((power:ℚ)*x.row.tl*diff*(1-x.row.tu/N)/(2*vu))
    if diff>0 ∧ c>0 ∧ f<1 then
      min ans (up (f*J+(1-f)*moment (d+c) a b r))
    else ans) J

def reward (gs : List Group) (N a : ℚ) (b : Option ℚ) (d : ℚ)
    (r : ℕ) (vu : ℚ) (power : ℕ) : ℚ :=
  rewardFromJ gs N a b d r vu power (moment d a b r)

def coarseNorm (r : Row) (N : ℚ) (first : Bool) : ℚ :=
  let C := if first then min (Cbound r) (3/2) else Cbound r
  let ans := min (up (2*r.tu*C/sqrtDown N))
    (up (3*sqrtUp (r.tu*(expBoxFast r.tl).2)))
  if r.pl>0 then
    min ans (min (up (r.ac*C/(r.pl*sqrtDown N)))
      (up (r.ac*sqrtUp (C/(r.pl*r.tl)))))
  else ans

def dominator (rs : List Row) (N : ℚ) (cut : ℕ) (S : ℚ)
    (U : Option ℚ) : ℚ × ℚ × ℚ :=
  let sel := rs.filter (fun r => r.j≤cut+12)
  let rest := rs.filter (fun r => r.j>cut+12)
  let c0 := sumQ (sel.map Row.ac)
  let c0 := match U with
    | none => c0
    | some u => c0+1/10^8+sumQ (rest.map (fun r => up (r.ac*u/r.tl)))
  let (ml,mh,var) := sel.foldl (fun (ml,mh,var) r =>
    let c := sumQ ((sel.filter (fun s => r.j≤s.j)).map (fun s => s.ac/(2:ℚ)^(s.j-r.j)))
    let rho := r.rho
    let (a,b,v) := match U with
      | none => (rho/(1-rho),rho/(1-rho),rho/(1-rho)^2)
      | some u => geom rho (⌊u/r.tl⌋:ℤ).toNat
    (ml+down (c*a),mh+up (c*b),var+up (c*c*v))) (c0,c0,0)
  let e2 := up (var+mh*mh)
  let d2 := up (var+max ((ml-2*S)^2) ((mh-2*S)^2))
  let cross := up (var+max ((ml-S)^2) ((mh-S)^2)-S*S)
  let A2 := up (S*S+(cross+sqrtUp (e2*d2))/2)
  let Ap := sqrtUp (var+max ((ml-S)^2) ((mh-S)^2))
  match U with
  | some _ => (sqrtUp A2+1/40,max 0 ((mh-S+Ap)/2)+1/40,Ap+1/40)
  | none =>
    let fine := 4/(3*4096^2)+8*sumQ (sel.map (fun r => r.ac/(2:ℚ)^(r.j+1)))
    let high := 1/10^8+sumQ (rest.map (fun r => coarseNorm r N false))
    let high1 := 1/10^8+sumQ (rest.map (fun r => coarseNorm r N true))
    let rt := sqrtDown N
    (up ((sqrtUp A2+fine)/rt+high),
     up ((max 0 ((mh-S+Ap)/2)+fine)/rt+high1),
     up ((Ap+fine)/rt+high))

structure Ledger where
  vl : ℚ
  vu : ℚ
  amin : ℚ
  B3 : ℚ
  B4 : ℚ
  D : ℚ
  A : ℚ
  An : ℚ
  Ap : ℚ
  base : ℚ
  G : ℚ
  e6 : ℚ
  e8 : ℚ
  ep : ℚ
  err : ℚ
  t2 : ℚ
  ref : ℚ
  guard : Prop
  guardDecidable : Decidable guard

def marginLedgerFromRows (rs : List Row) (N : ℚ) (U : Option ℚ) : Ledger :=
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
  let firstd := dominator rs N 1 4 U
  let ds := (List.range 3).map (fun i => dominator rs N (i+2) 4 U)
  let (A,An,Ap) := ds.foldl (fun (a,n,p) (x,y,z) => (min a x,min n y,min p z))
    firstd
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
    let w6 := rewardFromJ gs N aa bb d 6 vu 1 cc
    let w8 := reward gs N aa bb d 8 vu 1
    let w26 := rewardFromJ gs N aa bb d 6 vu 2 cc
    (e6+w6,e8+w8,ep+up (min (An*cc) (Ap*sqrtUp (cc*w26))))) (0,0,0)
  let gb := groups rs (some B)
  let d := damp gb N 2 vu
  let bb := smax.map (B*·)
  let Jg := moment d 0 bb 6
  let e6 := min e6 (rewardFromJ gb N 0 bb d 6 vu 1 Jg)
  let e8 := min e8 (reward gb N 0 bb d 8 vu 1)
  let ep := min ep (up (An*Jg))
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
  let ok := 1<vl ∧ vu<25/16 ∧ 16/25≤amin ∧ 0<base ∧ 0<d ∧
     (List.range 9).all (fun i => decide (0<damp
        (groups rs (some (min B (B*((i+1:ℕ):ℚ)/8)))) N 2 vu)) ∧
     slabs.all (fun s => decide (0<damp (groups rs
        (some (if s=B then 5/16 else min 2 (s+1/16)))) N 0 vu))
  { vl := vl, vu := vu, amin := amin, B3 := B3, B4 := B4,
    D := D, A := A, An := An, Ap := Ap, base := base, G := G,
    e6 := e6, e8 := e8, ep := ep, err := err, t2 := t2, ref := ref,
    guard := ok, guardDecidable := inferInstanceAs (Decidable ok) }

def marginLedger (a b N : ℚ) (U : Option ℚ) : Ledger :=
  marginLedgerFromRows ((List.range 19).map (row a b)) N U

def Ledger.value (L : Ledger) : ℚ :=
  @ite ℚ L.guard L.guardDecidable (down (L.G-L.err-L.t2-L.ref)) (-100)

def marginFromRows (rs : List Row) (N : ℚ) (U : Option ℚ) : ℚ :=
  (marginLedgerFromRows rs N U).value

def margin (a b N : ℚ) (U : Option ℚ) : ℚ :=
  (marginLedger a b N U).value

def band (b : ℕ) : ℚ × Option ℚ :=
  match b with
  | 0 => (128,some 144)
  | 1 => (144,some 208)
  | 2 => (208,some 400)
  | _ => (400,none)

def cellMargin (b i : ℕ) : ℚ :=
  let (n,u) := band b
  margin ((128+(i:ℚ))/256) ((129+(i:ℚ))/256) n u

def cellAccepted (b i : ℕ) : Bool :=
  decide ((9/500:ℚ)<cellMargin b i)


theorem sqrtFloor_sound (Q a b : ℕ) (hQ : 0 < Q) (hb : 0 < b) :
    let l := Nat.sqrt (a*Q*Q/b)
    scaled Q l ≤ Real.sqrt ((a:ℝ)/b) ∧
      Real.sqrt ((a:ℝ)/b) ≤ scaled Q (l+1) := by
  dsimp
  let n := a*Q*Q
  let l := Nat.sqrt (n/b)
  have hlo : l*l ≤ n/b := Nat.sqrt_le _
  have hhi : n/b < (l+1)*(l+1) := Nat.lt_succ_sqrt _
  have hm := Nat.mod_lt n hb
  have he : n/b*b+n%b=n := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod n b
  have hl := (Nat.mul_le_mul_right b hlo).trans (Nat.div_mul_le_self n b)
  have hu0 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hhi)
  have hu : n ≤ (l+1)*(l+1)*b := by
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hu0
    omega
  exact sqrtBounds_sound Q a b l (l+1) hQ hb hl hu

private theorem ratNumDen (x : ℚ) (hx : 0 ≤ x) :
    (x:ℝ) = (x.num.toNat:ℝ)/x.den := by
  have hn : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have he : (x.num.toNat:ℤ)=x.num := Int.toNat_of_nonneg hn
  have heR : (x.num.toNat:ℝ) = (x.num:ℝ) := by exact_mod_cast he
  rw [Rat.cast_def, heR]

theorem expBoxR_sound (x : ℚ) (hx : 0 ≤ x) (r : ℕ) :
    ((expBoxR x r).1:ℝ) ≤ Real.exp (-(x:ℝ)) ∧
      Real.exp (-(x:ℝ)) ≤ ((expBoxR x r).2:ℝ) := by
  unfold expBoxR
  split
  · have hxR : (0:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx
    simpa only [Rat.cast_zero, Rat.cast_one] using
      (show (0:ℝ) ≤ Real.exp (-(x:ℝ)) ∧ Real.exp (-(x:ℝ)) ≤ 1 from
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hxR)⟩)
  · rename_i h
    have hx' : x ≤ (2:ℚ)^r := le_of_not_gt (fun hh => h (Or.inr hh))
    have hxR : (x:ℝ) ≤ (2:ℝ)^r := by exact_mod_cast hx'
    have hdR : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
    rw [ratNumDen x hx] at hxR
    have haR := (div_le_iff₀ hdR).1 hxR
    have ha : x.num.toNat ≤ x.den*2^r := by
      exact_mod_cast (show (x.num.toNat:ℝ) ≤ (x.den:ℝ)*2^r by
        simpa only [mul_comm] using haR)
    have he : -(x:ℝ) = -(x.num.toNat:ℝ)/x.den := by
      rw [ratNumDen x hx]
      ring
    rw [he]
    simpa [scaled, Rat.cast_div] using
      expBounds_sound grid x.num.toNat x.den r (by norm_num [grid]) x.den_pos ha

theorem expBox_sound (x : ℚ) (hx : 0 ≤ x) :
    ((expBox x).1:ℝ) ≤ Real.exp (-(x:ℝ)) ∧
      Real.exp (-(x:ℝ)) ≤ ((expBox x).2:ℝ) :=
  expBoxR_sound x hx 32

theorem expBoxFast_sound (x : ℚ) (hx : 0 ≤ x) :
    ((expBoxFast x).1:ℝ) ≤ Real.exp (-(x:ℝ)) ∧
      Real.exp (-(x:ℝ)) ≤ ((expBoxFast x).2:ℝ) :=
  expBoxR_sound x hx 18

theorem sqrtRound_sound (x : ℚ) (hx : 0 ≤ x) :
    (sqrtDown x:ℝ) ≤ Real.sqrt (x:ℝ) ∧ Real.sqrt (x:ℝ) ≤ (sqrtUp x:ℝ) := by
  rw [ratNumDen x hx]
  have h := sqrtFloor_sound grid x.num.toNat x.den (by norm_num [grid]) x.den_pos
  dsimp at h
  constructor
  · simpa [sqrtDown, scaled, Rat.cast_div] using h.1
  · calc
      _ ≤ scaled grid (Nat.sqrt (x.num.toNat*grid*grid/x.den)+1) := h.2
      _ = (sqrtUp x:ℝ) := by
        unfold scaled sqrtUp sqrtDown
        push_cast
        ring

#print axioms expBox_sound
#print axioms expBoxFast_sound
#print axioms sqrtRound_sound

-- No external results occur in the acceptance predicate.
-- Concrete kernel decisions are kept in the replay modules, not this engine.

end Swarm.BBFM7.DirectedScalarReplay
