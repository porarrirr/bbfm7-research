import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! Exact rational ledger for the deterministic moderate polar route.
No recovered angular rate, exceptional event, union bound, or stochastic
angular MGF occurs in this evaluator. The multiscale moment comparison
is that of #493, evaluated on four row bands. The closed decisions in
the companion modules check the literal arithmetic, not supplied margins.
The real-source transport of all the scalar fields is a separate goal. -/
namespace Swarm.BBFM7.DeterministicModerate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def grid : ℕ := 10^20
def pad : ℚ := 1/10^12
def down (x : ℚ) : ℚ := ((⌊x*(grid:ℚ)⌋:ℤ):ℚ)/(grid:ℚ)
def up (x : ℚ) : ℚ := -down (-x)
def sl (x : ℚ) : ℚ := (Nat.sqrt (x.num.toNat*grid*grid/x.den):ℚ)/grid
def su (x : ℚ) : ℚ := sl x+1/(grid:ℚ)
def sumQ (xs : List ℚ) : ℚ := xs.foldl (·+·) 0

theorem down_le (x : ℚ) : down x ≤ x := by
  unfold down
  apply (div_le_iff₀ (by norm_num [grid] : (0:ℚ)<grid)).2
  exact Int.floor_le _

theorem le_up (x : ℚ) : x ≤ up x := by
  unfold up
  linarith only [down_le (-x)]

def expUpper (x : ℚ) : ℚ :=
  (List.range 32).foldl (fun p _ => up (p*p)) (up (1/(1+x/2^32)))

def gaussianI (d : ℚ) (r : ℕ) : ℚ :=
  (List.range (r/2)).foldl (fun v k => up (v*(2*(k:ℚ)+1)/(2*d)))
    (su ((22/7:ℚ)/(4*d)))

def gaussianTail (d b : ℚ) : ℚ :=
  let c := 2*d*b
  up (expUpper (d*b*b)*(b*b/c+2*b/c^2+2/c^3))

def volume (c vu : ℚ) (M : ℕ) : ℚ :=
  up (expUpper (c*M)*((22/7:ℚ)*su (vu*M))^3/3)

structure Box where
  lo : ℚ
  hi : ℚ
  deriving Inhabited

def point (x : ℚ) : Box := ⟨x,x⟩
def plus (a b : Box) : Box := ⟨down (a.lo+b.lo),up (a.hi+b.hi)⟩
def times (a b : Box) : Box := ⟨down (a.lo*b.lo),up (a.hi*b.hi)⟩
def scale (n : ℕ) (a : Box) : Box := ⟨n*a.lo,n*a.hi⟩

structure Block where
  t : Box
  s : Box
  h : Box
  deriving Inhabited

def blockTable (r : List ℚ) (d : ℕ) : List Block :=
  (List.range d).foldl (fun xs i =>
    let b := xs.getD i default
    let w : ℕ := 2^i
    xs ++ [⟨times (times b.t b.t) (point (r.getD (i+1) 1)),
      times b.s (plus (point 1) b.t),
      plus b.h (times b.t (plus b.h (scale w b.s)))⟩])
    [⟨point (r.getD 0 1),point 1,point 0⟩]

/-- Finite dyadic prefix: all arithmetic is directed outward. -/
def prefixBlock (xs : List Block) : ℕ → ℕ → Box × Box
  | 0, _ => (point 0,point 0)
  | fuel+1, n =>
    if n=0 then (point 0,point 0) else
      let k := Nat.log 2 n
      let b := xs.getD k default
      let w := 2^k
      if n=w then (b.s,b.h) else
        let (s,h) := prefixBlock xs fuel (n-w)
        (plus b.s (times b.t s),
         plus b.h (times b.t (plus h (scale w s))))

structure MomentBox where
  meanLo : ℚ
  meanHi : ℚ
  varHi : ℚ
  deriving Inhabited

def momentBox (r : List ℚ) (cap : Option ℕ) : Option MomentBox := do
  if r.isEmpty || !(r.all (fun x => decide (0≤x ∧ x≤1))) then none else do
    let depth := match cap with
      | some K => Nat.log 2 (K+1)+1
      | none => r.length-1
    let xs := blockTable r depth
    let sh ← match cap with
      | some K => some (prefixBlock xs (depth+1) (K+1))
      | none =>
        let b := xs.getD depth default
        if 1≤r.getD 0 1 ∨ 1≤b.t.hi then none else
          let iv : Box := ⟨down (1/(1-b.t.lo)),up (1/(1-b.t.hi))⟩
          some (times b.s iv,
            plus (times b.h iv) (times (scale (2^depth) b.s)
              (times b.t (times iv iv))))
    let ml := max 0 (sh.1.lo-1)
    let mh := sh.1.hi-1
    let vh := up (2*sh.2.hi-ml-ml^2)
    if 0≤ml ∧ ml≤mh ∧ 0≤vh then some ⟨ml,mh,vh⟩ else none

structure Row where
  w : ℕ
  p : ℚ
  P : ℚ
  q : ℚ
  R : ℚ
  v : ℚ
  V : ℚ
  u : ℚ
  U : ℚ
  B : ℚ
  rho : ℚ
  pu : ℚ
  deriving Inhabited

def row (lo hi : ℚ) (i : ℕ) : Row :=
  let w : ℕ := 2^i
  let x := lo^w
  let y := hi^w
  let p := down (x/(1+x))
  let P := up (y/(1+y))
  let q := down (x*x/(1+x*x))
  let R := up (y*y/(1+y*y))
  let v := down (p*(1-p))
  let V := up (P*(1-P))
  let u := down (q*(1-q))
  let U := up (R*(1-R))
  let B := up (2*(w:ℚ)*min (P-q) (y*(1-x)/((1+x)*(1+x*x))))
  ⟨w,p,P,q,R,v,V,u,U,B,up (1-2*v),y/(1+y)⟩

def rows (lo hi : ℚ) : List Row := (List.range 9).map (row lo hi)
def rowGood (r : Row) : Bool :=
  decide (0≤r.p ∧ r.p≤r.P ∧ r.P≤1/2 ∧
    0≤r.q ∧ r.q≤r.R ∧ r.R≤1/2 ∧ 0≤r.B ∧
    0≤r.v ∧ 0≤r.u ∧ 0≤r.V ∧ 0≤r.U ∧ 0≤r.rho ∧ r.rho≤1)

/-- The same capped multiscale survival moments as #493, cached by layer
before the candidate fine/coarse cuts are considered. -/
def comparisonMoments (rs : List Row) (U : Option ℕ) : List (Option MomentBox) :=
  (List.range rs.length).map (fun i =>
    momentBox ((rs.drop i).map Row.rho) (U.map (fun n => n/(rs.getD i default).w)))

def tailPayment (M : ℕ) (U : Option ℕ) (r : Row) : ℚ × ℚ :=
  let w : ℚ := r.w
  let c := if r.p=0 then 2*w else min (2*w) (r.B/r.p)
  let root := su ((3/2:ℚ)*r.pu/w)
  let b := up (c*min (su (3/(M:ℚ))) root)
  let a := up (c*min ((3/2:ℚ)/sl M) root)
  match U with
  | none => (b,a)
  | some n =>
    let cap := up (r.B*su n/w)
    (min b cap,min a cap)

def momentAt (rs : List Row) (ms : List (Option MomentBox)) (S : ℚ)
    (M : ℕ) (U : Option ℕ) (h : ℕ) : Option (ℚ × ℚ) := do
  let init := sumQ ((List.range h).map (fun i =>
    (rs.getD i default).B*(1-1/(2:ℚ)^i)))
  let mv ← (List.range h).foldl (fun acc i => do
    let (mu,vr) ← acc
    let mb ← ms.getD i none
    let c := sumQ ((List.range (h-i)).map (fun j =>
      (rs.getD (i+j) default).B/(2:ℚ)^j))
    pure (mu+c*mb.meanHi,vr+c*c*mb.varHi)) (some (init,(0:ℚ)))
  let tail := (rs.drop h).foldl (fun acc r =>
    let p := tailPayment M U r
    (acc.1+p.1,acc.2+p.2)) ((1/10^9:ℚ),(1/10^9:ℚ))
  let delta := mv.1-S
  let q := up ((su (mv.2+(max 0 delta)^2)/sl M+tail.1)^2)
  let p := up ((su (mv.2+delta^2)+delta)/(2*sl M)+tail.2)
  if 0≤mv.2 ∧ 0≤q ∧ 0≤p then some (q,p) else none

def momentBudget (rs : List Row) (lo : ℚ) (M : ℕ) (U : Option ℕ) :
    Option (ℚ × ℚ) :=
  let ms := comparisonMoments rs U
  let xs := (List.range rs.length).filterMap (fun i => momentAt rs ms (4/(1-lo)) M U (i+1))
  match xs with
  | [] => none
  | x::ys => some (ys.foldl (fun acc p => (min acc.1 p.1,min acc.2 p.2)) x)

def den1 (a : ℚ) (r : Row) : ℚ := 1-r.V*min 4 (((r.w:ℚ)*a)^2)
def den2 (a : ℚ) (r : Row) : ℚ := 1-r.U*min 4 ((2*(r.w:ℚ)*a)^2)

def rawReserve (M : ℕ) (a : ℚ) (rs : List Row) : ℚ :=
  sumQ (rs.map (fun r =>
    let w : ℚ := r.w
    if a*w≤2 then
      w*max 0 (1-w/M)*min (2*r.v*(1-(a*w/2)^2/6)^2)
        (4*r.u*(1-(a*w)^2/6)^2)/2
    else 0))

def damp (M : ℕ) (a vu : ℚ) (rs : List Row) : ℚ := down (rawReserve M a rs/vu)

/-- Disjoint dyadic exterior slabs with deterministic all-path rates. -/
def slabTail (M : ℕ) (vl vu : ℚ) (rs : List Row) : ℕ → ℚ → Option ℚ
  | 0,t => if 1≤t then some 0 else none
  | fuel+1,t =>
    if 1≤t then some 0 else do
      let y := min (2*t) 1
      let d := damp M y vu rs
      let b := t*sl (vl*M)
      if 0<d ∧ 0<b then do
        let rest ← slabTail M vl vu rs fuel y
        pure (gaussianTail d b+rest)
      else none

structure Cell where
  l : ℕ
  u : ℕ
  a : ℕ
  deriving Inhabited

def cells : List Cell := [
  ⟨0,128,39⟩,
  ⟨128,256,37⟩,
  ⟨256,384,36⟩,
  ⟨384,512,34⟩,
  ⟨512,640,33⟩,
  ⟨640,768,31⟩,
  ⟨768,896,30⟩,
  ⟨896,1024,29⟩,
  ⟨1024,1152,28⟩,
  ⟨1152,1280,27⟩,
  ⟨1280,1408,26⟩,
  ⟨1408,1536,25⟩,
  ⟨1536,1664,24⟩,
  ⟨1664,1792,23⟩,
  ⟨1792,1920,22⟩,
  ⟨1920,2048,21⟩,
  ⟨2048,2176,20⟩,
  ⟨2176,2304,19⟩,
  ⟨2304,2432,18⟩,
  ⟨2432,2560,18⟩,
  ⟨2560,2624,17⟩,
  ⟨2624,2688,16⟩,
  ⟨2688,2752,16⟩,
  ⟨2752,2816,16⟩,
  ⟨2816,2880,15⟩,
  ⟨2880,2944,15⟩,
  ⟨2944,3008,15⟩,
  ⟨3008,3072,14⟩,
  ⟨3072,3136,14⟩,
  ⟨3136,3200,13⟩,
  ⟨3200,3264,13⟩,
  ⟨3264,3328,13⟩,
  ⟨3328,3392,12⟩,
  ⟨3392,3456,12⟩,
  ⟨3456,3520,12⟩,
  ⟨3520,3552,11⟩,
  ⟨3552,3584,11⟩,
  ⟨3584,3600,11⟩,
  ⟨3600,3616,11⟩,
  ⟨3616,3632,11⟩,
  ⟨3632,3640,11⟩,
  ⟨3640,3648,10⟩,
  ⟨3648,3656,10⟩,
  ⟨3656,3664,10⟩,
  ⟨3664,3672,10⟩,
  ⟨3672,3680,10⟩,
  ⟨3680,3688,10⟩,
  ⟨3688,3696,10⟩,
  ⟨3696,3704,10⟩,
  ⟨3704,3712,10⟩,
  ⟨3712,3720,10⟩,
  ⟨3720,3728,10⟩,
  ⟨3728,3736,10⟩,
  ⟨3736,3744,10⟩,
  ⟨3744,3752,10⟩,
  ⟨3752,3760,10⟩,
  ⟨3760,3768,10⟩,
  ⟨3768,3776,10⟩,
  ⟨3776,3784,10⟩,
  ⟨3784,3792,10⟩,
  ⟨3792,3800,10⟩,
  ⟨3800,3808,9⟩,
  ⟨3808,3816,9⟩,
  ⟨3816,3824,9⟩,
  ⟨3824,3832,9⟩,
  ⟨3832,3840,9⟩,
  ⟨3840,3848,9⟩,
  ⟨3848,3856,9⟩,
  ⟨3856,3864,9⟩,
  ⟨3864,3872,9⟩,
  ⟨3872,3880,9⟩,
  ⟨3880,3888,9⟩,
  ⟨3888,3896,9⟩,
  ⟨3896,3904,9⟩,
  ⟨3904,3908,9⟩,
  ⟨3908,3912,9⟩,
  ⟨3912,3916,9⟩,
  ⟨3916,3920,9⟩,
  ⟨3920,3924,9⟩,
  ⟨3924,3928,9⟩,
  ⟨3928,3932,9⟩,
  ⟨3932,3936,9⟩,
  ⟨3936,3940,9⟩,
  ⟨3940,3944,9⟩,
  ⟨3944,3948,8⟩,
  ⟨3948,3952,8⟩,
  ⟨3952,3956,8⟩,
  ⟨3956,3960,8⟩,
  ⟨3960,3964,8⟩,
  ⟨3964,3968,8⟩,
  ⟨3968,3972,8⟩,
  ⟨3972,3976,8⟩,
  ⟨3976,3980,8⟩,
  ⟨3980,3984,8⟩,
  ⟨3984,3988,8⟩,
  ⟨3988,3992,8⟩,
  ⟨3992,3996,8⟩,
  ⟨3996,4000,8⟩,
  ⟨4000,4004,8⟩,
  ⟨4004,4008,8⟩,
  ⟨4008,4012,8⟩,
  ⟨4012,4016,8⟩,
  ⟨4016,4024,8⟩,
  ⟨4024,4032,8⟩,
  ⟨4032,4040,8⟩,
  ⟨4040,4048,8⟩,
  ⟨4048,4056,8⟩,
  ⟨4056,4064,8⟩,
  ⟨4064,4072,8⟩,
  ⟨4072,4076,8⟩,
  ⟨4076,4080,8⟩,
  ⟨4080,4084,8⟩,
  ⟨4084,4088,8⟩,
  ⟨4088,4092,8⟩,
  ⟨4092,4096,8⟩
]

def marginData (M : ℕ) (U : Option ℕ) (c : Cell) : Option ℚ := do
  let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
  let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
  let a : ℚ := (c.a:ℚ)/256
  let S : ℚ := 4/(1-hi)
  if ¬ (2048≤M ∧ c.l<c.u ∧ c.u≤4096 ∧ 0<a ∧ a≤1-hi ∧ S*a≤3/2) then none else do
    let rs := rows lo hi
    if !(rs.all rowGood) then none else do
      let vl := down (sumQ (rs.map (fun r => 2*(r.w:ℚ)*r.v*(1-(r.w:ℚ)/M))))
      let vu := up (sumQ (rs.map (fun r => 2*(r.w:ℚ)*r.V))+pad)
      if !(decide (0<vl ∧ vl≤vu)) || !(rs.all (fun r => decide (0<den1 a r ∧ 0<den2 a r))) then none else do
        let Qref := pad+sumQ (rs.map (fun r => up ((r.w:ℚ)^3*r.V^2/den1 a r)))
        let E := pad+sumQ (rs.map (fun r =>
          let w : ℚ := r.w
          let cap := if r.p=0 then 1/w else min (1/w) ((3/2:ℚ)/(r.p*M))
          up (w*w*max 0 (2*r.U-r.v)*cap/den2 a r)))
        let J := pad+sumQ (rs.map (fun r =>
          up ((r.w:ℚ)^2*max (2*r.V*(1-2*r.p)/den1 a r)
            (8*r.U*(1-2*r.q)/den2 a r))))
        let d := damp M a vu rs
        if ¬ (0<d) then none else do
          let (q,p) ← momentBudget rs lo M U
          let err := up (q/(2*vl)*gaussianI d 4+
            p*J/(6*sl M*vl^2)*gaussianI d 6+
            J*J/(72*M*vl^3)*gaussianI d 8)
          let ref := up ((S*S/(2*vl*M)+E/vl+1/(12*vl*M))*gaussianI (1/2) 4+
            Qref/(vl*vl*M)*gaussianI (1/2) 6+
            gaussianTail (1/2) (a*sl (vl*M)))
          let tails ← slabTail M vl vu rs 8 a
          let v0 := (rs.headD default).v
          let c0 := 2*(1-2/(M:ℚ))*v0*(23/48:ℚ)^2
          if 2≤c0*(M:ℚ) ∧ 2≤v0*(M:ℚ) then
            some (down (5/4-err-ref-(tails+volume c0 vu M+volume v0 vu M)))
          else none

def accept (M : ℕ) (U : Option ℕ) (c : Cell) : Bool :=
  match marginData M U c with
  | none => false
  | some v => decide ((1/4:ℚ)<v)

end Swarm.BBFM7.DeterministicModerate
