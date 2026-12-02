import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-!
Positive residue and geometric-increment scalar replay. Each cell is
evaluated from the actual interval of ratios, not a single inflated
ratio vector. No externally computed moment or margin is stored.
The real-to-rational and source Fourier soundness still require integration.
-/

namespace Swarm.BBFM7.PositiveCarryReplay

def grid : ℕ := 10^20
def fineGrid : ℕ := 10^48
def downAt (s : ℕ) (x : ℚ) : ℚ := ((⌊x*(s:ℚ)⌋:ℤ):ℚ)/(s:ℚ)
def upAt (s : ℕ) (x : ℚ) : ℚ := -downAt s (-x)
def down := downAt grid
def up := upAt grid

theorem downAt_le (s : ℕ) (hs : 0 < s) (x : ℚ) : downAt s x ≤ x := by
  unfold downAt
  apply (div_le_iff₀ (by exact_mod_cast hs : (0:ℚ)<s)).2
  exact Int.floor_le _

theorem le_upAt (s : ℕ) (hs : 0 < s) (x : ℚ) : x ≤ upAt s x := by
  unfold upAt
  linarith only [downAt_le s hs (-x)]

def sl (x : ℚ) : ℚ := (Nat.sqrt ((x.num.toNat*grid*grid)/x.den):ℚ)/grid
def su (x : ℚ) : ℚ := sl x+1/(grid:ℚ)

def expSquares : ℕ → ℚ → ℚ
  | 0, q => q
  | n+1, q => up ((expSquares n q)^2)

def expUpper (x : ℚ) : ℚ :=
  expSquares 32 (up (1/(1+x/(2:ℚ)^32)))

theorem expSquares_sound (n : ℕ) (q : ℚ) (u : ℝ)
    (h : Real.exp (-u) ≤ (q:ℝ)) :
    Real.exp (-((2:ℝ)^n*u)) ≤ (expSquares n q:ℝ) := by
  induction n with
  | zero => simpa [expSquares] using h
  | succ n ih =>
    have he : Real.exp (-((2:ℝ)^(n+1)*u)) =
        (Real.exp (-((2:ℝ)^n*u)))^2 := by
      rw [pow_two, ← Real.exp_add, pow_succ]
      congr 1
      ring
    rw [he]
    have hh := pow_le_pow_left₀ (Real.exp_pos _).le ih 2
    have hr : ((expSquares n q:ℝ)^2) ≤ (up ((expSquares n q)^2):ℝ) := by
      have h0 := (Rat.cast_le (K:=ℝ)).mpr
        (le_upAt grid (by norm_num [grid]) ((expSquares n q)^2))
      push_cast at h0
      exact h0
    exact hh.trans hr

theorem expUpper_sound (x : ℚ) (hx : 0 ≤ x) :
    Real.exp (-(x:ℝ)) ≤ (expUpper x:ℝ) := by
  let u : ℝ := (x:ℝ)/(2:ℝ)^32
  have hu : 0 ≤ u := div_nonneg (by exact_mod_cast hx) (by positivity)
  have hseed : Real.exp (-u) ≤ 1/(1+u) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (by linarith)).2
    linarith only [Real.add_one_le_exp u]
  have hrat : ((1/(1+x/(2:ℚ)^32):ℚ):ℝ) = 1/(1+u) := by
    push_cast
    rfl
  have hround : ((1/(1+x/(2:ℚ)^32):ℚ):ℝ) ≤
      (up (1/(1+x/(2:ℚ)^32)):ℝ) := by
    exact (Rat.cast_le (K:=ℝ)).mpr
      (le_upAt grid (by norm_num [grid]) (1/(1+x/(2:ℚ)^32)))
  rw [hrat] at hround
  have hh := expSquares_sound 32 _ u (hseed.trans hround)
  have he : (2:ℝ)^32*u = (x:ℝ) := by
    dsimp [u]
    field_simp
  rw [he] at hh
  exact hh

structure Box where
  lo : ℚ
  hi : ℚ
  deriving Inhabited

def roundBox (a : Box) : Box := ⟨downAt fineGrid a.lo, upAt fineGrid a.hi⟩
def point (x : ℚ) : Box := roundBox ⟨x,x⟩
def bzero : Box := ⟨0,0⟩
def bone : Box := ⟨1,1⟩
def badd (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def exactMul (a b : Box) : Box := ⟨a.lo*b.lo,a.hi*b.hi⟩
def bmul (a b : Box) : Box := roundBox (exactMul a b)
def bdiv (a b : Box) : Box := roundBox ⟨a.lo/b.hi,a.hi/b.lo⟩
def bpow (a : Box) (n : ℕ) : Box := ⟨a.lo^n,a.hi^n⟩

structure Triple where
  mass : Box
  first : Box
  second : Box
  deriving Inhabited

def tzero : Triple := ⟨bzero,bzero,bzero⟩
def tone : Triple := ⟨bone,bzero,bzero⟩
def tadd (p q : Triple) : Triple :=
  ⟨badd p.mass q.mass,badd p.first q.first,badd p.second q.second⟩
def tsum (xs : List Triple) : Triple := xs.foldl tadd tzero
def shift (p : Triple) (c w : Box) : Triple :=
  let cc := bmul c c
  let cs := bmul c p.first
  ⟨bmul w p.mass,
    bmul w (badd p.first (bmul c p.mass)),
    bmul w (badd p.second (badd (badd cs cs) (bmul cc p.mass)))⟩

def M : ℚ := 2048
def pad : ℚ := 1/10^12
def sumQ (xs : List ℚ) : ℚ := xs.foldl (·+·) 0

structure Row where
  w : ℚ
  pl : ℚ
  ph : ℚ
  ql : ℚ
  qh : ℚ
  vl : ℚ
  vh : ℚ
  ul : ℚ
  uh : ℚ
  ac : ℚ
  ratio : Box
  pHigh : ℚ
  deriving Inhabited

def rawRow (zl zu : ℚ) (i : ℕ) : Row :=
  let n : ℕ := 2^i
  let w : ℚ := n
  let x := zl^n
  let y := zu^n
  let pl := down (x/(1+x))
  let ph := up (y/(1+y))
  let ql := down (x*x/(1+x*x))
  let qh := up (y*y/(1+y*y))
  let vl := down (pl*(1-pl))
  let vh := up (ph*(1-ph))
  let ul := down (ql*(1-ql))
  let uh := up (qh*(1-qh))
  let ac := up (2*w*min (ph-ql) (y*(1-x)/((1+x)*(1+x*x))))
  ⟨w,pl,ph,ql,qh,vl,vh,ul,uh,ac,⟨down (1-2*vh),up (1-2*vl)⟩,y/(1+y)⟩

def rows (zl zu : ℚ) : List Row := (List.range 9).map (rawRow zl zu)
def rad (h i : ℕ) : ℕ := 2^(h-1-i)

def suffixRatio (rs : List Row) (j : ℕ) : Box :=
  ((List.range rs.length).drop j).foldl
    (fun p i => exactMul p (bpow (rs.getD i default).ratio (rad rs.length i))) bone

def suffixScore (rs : List Row) (j : ℕ) : ℚ :=
  sumQ (((List.range rs.length).drop j).map
    (fun i => (rs.getD i default).ac*(rad rs.length i:ℚ)))

def residueDP (rs : List Row) (parity : ℕ) (ps : List Box) (cs : List ℚ) : Triple :=
  let h := rs.length
  let r0 := rs.getD 0 default
  let start := (List.range (rad h 0)).map (fun a : ℕ =>
    shift tone (point (r0.ac*(↑a:ℚ))) (roundBox (bpow r0.ratio a)))
  let final := (List.range (h-1)).foldl (fun v j =>
    let i := j+1
    let e := (parity/2^j)%2
    let r := rs.getD i default
    let P := ps.getD i bone
    let C := cs.getD i 0
    (List.range (rad h i)).map (fun b =>
      let k := min v.length (2*b+e+1)
      let x := r.ac*(b:ℚ)
      let w := bpow r.ratio b
      tadd (shift (tsum (v.take k)) (point x) (roundBox w))
        (shift (tsum (v.drop k)) (point (x+C)) (roundBox (exactMul w P))))) start
  tsum final

/-- Raw residue moments plus the first two moments of the independent
geometric increments. All interval DP products and sums are positive. -/
def prefixMoments (rs : List Row) (parity : ℕ) : Option (ℚ × ℚ × ℚ) :=
  if rs.isEmpty || !(rs.all (fun r => decide
      (0<r.ratio.lo ∧ r.ratio.lo≤r.ratio.hi ∧ r.ratio.hi<1 ∧ 0≤r.ac))) then none
  else
    let ps := (List.range rs.length).map (suffixRatio rs)
    let cs := (List.range rs.length).map (suffixScore rs)
    let t := residueDP rs parity ps cs
    if t.mass.lo≤0 ∨ ps.all (fun p => decide (0<p.lo ∧ p.lo≤p.hi ∧ p.hi<1)) = false then none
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

def coarseMult (r : Row) : ℚ :=
  if r.pl=0 then 2*r.w else min (2*r.w) (r.ac/r.pl)
def coarseSq (r : Row) : ℚ :=
  up (coarseMult r*min (su (3/M)) (su ((3/2)*r.pHigh/r.w)))
def coarseFirst (r : Row) : ℚ :=
  up (coarseMult r*min ((3/2)/sl M) (su ((3/2)*r.pHigh/r.w)))

def prefixCosts (rs : List Row) (h : ℕ) (zl zu : ℚ) : Option (ℚ × ℚ) :=
  let fine := rs.take h
  let coarse := rs.drop h
  if h<2 ∨ h>6 ∨ fine.all (fun r => decide (r.ratio.hi<9999/10000)) = false then none
  else
    let Slo := 4/(1-zl)
    let Shi := 4/(1-zu)
    let costs := [0].foldl (fun acc e =>
      match acc, prefixMoments fine e with
      | some (A,An), some (_,mh,v) =>
        let diff := mh-Slo
        some (max A (su (Shi^2+v+(max 0 diff)^2)),
          max An (up ((su (v+diff^2)+diff)/2)))
      | _, _ => none) (some (0,0))
    match costs with
    | none => none
    | some (A,An) => some
      (up (A/sl M+1/10^9+sumQ (coarse.map coarseSq)),
       up (An/sl M+1/10^9+sumQ (coarse.map coarseFirst)))

structure Bounds where
  rs : List Row
  vl : ℚ
  vu : ℚ
  amin : ℚ
  D : ℚ
  J3 : ℚ
  J4 : ℚ
  A : ℚ
  An : ℚ

def bounds (zl zu : ℚ) (h : ℕ) : Option Bounds :=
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
  match prefixCosts rs h zl zu with
  | none => none
  | some (A,An) => some ⟨rs,vl,vu,amin,D,J3,J4,A,An⟩

def gaussianI (d : ℚ) (r : ℕ) : ℚ :=
  (List.range (r/2)).foldl
    (fun v k => up (v*(2*(k:ℚ)+1)/(2*d))) (su ((22/7:ℚ)/(4*d)))

def gaussianTail2 (d a : ℚ) : ℚ :=
  let c := 2*d*a
  up (expUpper (d*a*a)*(a*a/c+2*a/c^2+2/c^3))

def volumePay (c vu : ℚ) : ℚ :=
  up (expUpper (c*M)*((22/7:ℚ)*su (vu*M))^3/3)

def damping (rs : List Row) (vu t om : ℚ) : ℚ :=
  down (sumQ (rs.map (fun r =>
    if t*r.w≤2 then
      r.w*max 0 (1-(1+om)*r.w/M)*
        min (2*r.vl*(1-(t*r.w/2)^2/6)^2)
          (4*r.ul*(1-(t*r.w)^2/6)^2)/2
    else 0))/vu)

def middleTail (rs : List Row) (vl vu : ℚ) : ℕ → ℚ → Option ℚ
  | 0, t => if 1≤t then some 0 else none
  | n+1, t =>
    if 1≤t then some 0
    else
      let y := min (2*t) 1
      let dh := damping rs vu y 0
      if dh≤0 ∨ t≤0 ∨ sl (vl*M)≤0 then none
      else
        match middleTail rs vl vu n y with
        | none => none
        | some q => some (gaussianTail2 dh (t*sl (vl*M))+q)

def margin (zl zu : ℚ) (h : ℕ) (a : ℚ) : Option ℚ :=
  match bounds zl zu h with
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

def zAt (i : ℕ) : ℚ := 1/3+5*(i:ℚ)/(9*256)
def cutoff (i : ℕ) : ℚ := (i:ℚ)/256

def accept (l u h a : ℕ) : Bool :=
  if l<u ∧ u≤256 ∧ 2≤h ∧ h≤6 ∧ 0<a ∧ a≤256 ∧
      cutoff a≤1-zAt u ∧ 4*cutoff a/(1-zAt u)≤3 then
    match margin (zAt l) (zAt u) h (cutoff a) with
    | some q => decide (1/20<q)
    | none => false
  else false

structure Cell where
  l : ℕ
  u : ℕ
  h : ℕ
  a : ℕ

def cells : List Cell := [
  ⟨0,8,3,35⟩,
  ⟨8,16,3,34⟩,
  ⟨16,24,3,33⟩,
  ⟨24,32,3,32⟩,
  ⟨32,40,3,31⟩,
  ⟨40,48,4,30⟩,
  ⟨48,56,4,29⟩,
  ⟨56,64,4,28⟩,
  ⟨64,72,4,27⟩,
  ⟨72,80,4,26⟩,
  ⟨80,88,4,25⟩,
  ⟨88,96,4,24⟩,
  ⟨96,104,4,23⟩,
  ⟨104,112,4,23⟩,
  ⟨112,120,4,22⟩,
  ⟨120,128,4,21⟩,
  ⟨128,136,4,21⟩,
  ⟨136,144,4,20⟩,
  ⟨144,152,4,19⟩,
  ⟨152,160,4,18⟩,
  ⟨160,164,5,18⟩,
  ⟨164,168,5,17⟩,
  ⟨168,172,5,17⟩,
  ⟨172,176,5,17⟩,
  ⟨176,180,5,16⟩,
  ⟨180,184,5,16⟩,
  ⟨184,192,5,16⟩,
  ⟨192,200,5,15⟩,
  ⟨200,208,5,14⟩,
  ⟨208,212,5,14⟩,
  ⟨212,216,5,13⟩,
  ⟨216,220,5,13⟩,
  ⟨220,224,5,13⟩,
  ⟨224,226,5,12⟩,
  ⟨226,228,5,12⟩,
  ⟨228,230,5,12⟩,
  ⟨230,231,6,12⟩,
  ⟨231,232,6,12⟩,
  ⟨232,233,6,12⟩,
  ⟨233,234,6,12⟩,
  ⟨234,235,6,11⟩,
  ⟨235,236,6,11⟩,
  ⟨236,237,6,11⟩,
  ⟨237,238,6,11⟩,
  ⟨238,240,6,11⟩,
  ⟨240,242,6,11⟩,
  ⟨242,244,6,11⟩,
  ⟨244,246,6,11⟩,
  ⟨246,248,6,10⟩,
  ⟨248,250,6,10⟩,
  ⟨250,252,6,10⟩,
  ⟨252,253,6,10⟩,
  ⟨253,254,6,10⟩,
  ⟨254,255,6,10⟩,
  ⟨255,256,6,9⟩]

def chain : ℕ → List Cell → Bool
  | l, [] => decide (l=256)
  | l, c::cs => decide (l=c.l ∧ c.l<c.u) && chain c.u cs

set_option maxRecDepth 1000000 in
theorem cell_geometry : chain 0 cells = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tail_constants :
    (16*2*512^3:ℚ)*(8/9)^512 < pad ∧
    (16*512*(3/2):ℚ)*(8/9)^512 < 1/10^18 ∧
    (2:ℚ)*(8/9)^512 < 1/4 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_00 : accept 0 8 3 35 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_01 : accept 8 16 3 34 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_02 : accept 16 24 3 33 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_03 : accept 24 32 3 32 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_04 : accept 32 40 3 31 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_05 : accept 40 48 4 30 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_06 : accept 48 56 4 29 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_07 : accept 56 64 4 28 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_08 : accept 64 72 4 27 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_09 : accept 72 80 4 26 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_10 : accept 80 88 4 25 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_11 : accept 88 96 4 24 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_12 : accept 96 104 4 23 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_13 : accept 104 112 4 23 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_14 : accept 112 120 4 22 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_15 : accept 120 128 4 21 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_16 : accept 128 136 4 21 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_17 : accept 136 144 4 20 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_18 : accept 144 152 4 19 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_19 : accept 152 160 4 18 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_20 : accept 160 164 5 18 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_21 : accept 164 168 5 17 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_22 : accept 168 172 5 17 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_23 : accept 172 176 5 17 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_24 : accept 176 180 5 16 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_25 : accept 180 184 5 16 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_26 : accept 184 192 5 16 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_27 : accept 192 200 5 15 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_28 : accept 200 208 5 14 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_29 : accept 208 212 5 14 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_30 : accept 212 216 5 13 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_31 : accept 216 220 5 13 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_32 : accept 220 224 5 13 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_33 : accept 224 226 5 12 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_34 : accept 226 228 5 12 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_35 : accept 228 230 5 12 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_36 : accept 230 231 6 12 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_37 : accept 231 232 6 12 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_38 : accept 232 233 6 12 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_39 : accept 233 234 6 12 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_40 : accept 234 235 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_41 : accept 235 236 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_42 : accept 236 237 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_43 : accept 237 238 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_44 : accept 238 240 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_45 : accept 240 242 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_46 : accept 242 244 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_47 : accept 244 246 6 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_48 : accept 246 248 6 10 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_49 : accept 248 250 6 10 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_50 : accept 250 252 6 10 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_51 : accept 252 253 6 10 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_52 : accept 253 254 6 10 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_53 : accept 254 255 6 10 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cell_54 : accept 255 256 6 9 = true := by
  decide +kernel

theorem all_cells_accepted :
    cells.all (fun c => accept c.l c.u c.h c.a) = true := by
  simp only [cells, List.all_cons, List.all_nil, Bool.true_and,
    cell_00,
    cell_01,
    cell_02,
    cell_03,
    cell_04,
    cell_05,
    cell_06,
    cell_07,
    cell_08,
    cell_09,
    cell_10,
    cell_11,
    cell_12,
    cell_13,
    cell_14,
    cell_15,
    cell_16,
    cell_17,
    cell_18,
    cell_19,
    cell_20,
    cell_21,
    cell_22,
    cell_23,
    cell_24,
    cell_25,
    cell_26,
    cell_27,
    cell_28,
    cell_29,
    cell_30,
    cell_31,
    cell_32,
    cell_33,
    cell_34,
    cell_35,
    cell_36,
    cell_37,
    cell_38,
    cell_39,
    cell_40,
    cell_41,
    cell_42,
    cell_43,
    cell_44,
    cell_45,
    cell_46,
    cell_47,
    cell_48,
    cell_49,
    cell_50,
    cell_51,
    cell_52,
    cell_53,
    cell_54]

#print axioms expUpper_sound
#print axioms all_cells_accepted

end Swarm.BBFM7.PositiveCarryReplay
