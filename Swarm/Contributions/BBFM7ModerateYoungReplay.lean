import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! Directed rational scalar evaluator for the full moderate saddle.
This file recomputes the scalar budget from each interval endpoint.
It does not import externally computed margin values. The remaining
analytic transport of the #456 scalar budget to the Fourier integral
is not asserted here. -/

namespace Swarm.BBFM7.ModerateYoungReplay

def grid : ℕ := 10^20
def down (x : ℚ) : ℚ := ((⌊x*(grid:ℚ)⌋:ℤ):ℚ)/(grid:ℚ)
def up (x : ℚ) : ℚ := -down (-x)

theorem down_le (x : ℚ) : down x≤x := by
  unfold down
  apply (div_le_iff₀ (by norm_num [grid] : (0:ℚ)<grid)).2
  exact Int.floor_le _

theorem le_up (x : ℚ) : x≤up x := by
  unfold up
  linarith only [down_le (-x)]

def sl (x : ℚ) : ℚ := (Nat.sqrt ((x.num.toNat*grid*grid)/x.den):ℚ)/grid
def su (x : ℚ) : ℚ := sl x+1/(grid:ℚ)

def expSquares : ℕ → ℚ → ℚ
  | 0, q => q
  | n+1, q => up ((expSquares n q)^2)

/-- No Taylor remainder, and no special branch for large arguments. -/
def expUpper (x : ℚ) : ℚ :=
  expSquares 32 (up (1/(1+x/(2:ℚ)^32)))

theorem expSquares_sound (n : ℕ) (q : ℚ) (u : ℝ)
    (h : Real.exp (-u)≤(q:ℝ)) :
    Real.exp (-((2:ℝ)^n*u))≤(expSquares n q:ℝ) := by
  induction n with
  | zero => simpa [expSquares] using h
  | succ n ih =>
    have he : Real.exp (-((2:ℝ)^(n+1)*u)) =
        (Real.exp (-((2:ℝ)^n*u)))^2 := by
      rw [pow_two,← Real.exp_add,pow_succ]
      congr 1
      ring
    rw [he]
    have hh := pow_le_pow_left₀ (Real.exp_pos _).le ih 2
    have hr : ((expSquares n q:ℝ)^2) ≤ (up ((expSquares n q)^2):ℝ) := by
      have h0 := (Rat.cast_le (K:=ℝ)).mpr (le_up ((expSquares n q)^2))
      push_cast at h0
      exact h0
    exact hh.trans hr

theorem expUpper_sound (x : ℚ) (hx : 0≤x) :
    Real.exp (-(x:ℝ))≤(expUpper x:ℝ) := by
  let u : ℝ := (x:ℝ)/(2:ℝ)^32
  have hu : 0≤u := div_nonneg (by exact_mod_cast hx) (by positivity)
  have hseed : Real.exp (-u)≤1/(1+u) := by
    rw [Real.exp_neg,inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (by linarith)).2
    linarith only [Real.add_one_le_exp u]
  have hrat : ((1/(1+x/(2:ℚ)^32):ℚ):ℝ)=1/(1+u) := by
    push_cast
    rfl
  have hround : ((1/(1+x/(2:ℚ)^32):ℚ):ℝ) ≤
      (up (1/(1+x/(2:ℚ)^32)):ℝ) := by
    exact (Rat.cast_le (K:=ℝ)).mpr (le_up (1/(1+x/(2:ℚ)^32)))
  rw [hrat] at hround
  have hh := expSquares_sound 32 _ u (hseed.trans hround)
  have he : (2:ℝ)^32*u=(x:ℝ) := by
    dsimp [u]
    field_simp
  rw [he] at hh
  exact hh

def sumQ (xs : List ℚ) : ℚ := xs.foldl (·+·) 0
def M : ℚ := 2048
def pad : ℚ := 1/10^12

def gaussianI (d : ℚ) (r : ℕ) : ℚ :=
  (List.range (r/2)).foldl
    (fun v k => up (v*(2*(k:ℚ)+1)/(2*d))) (su ((22/7:ℚ)/(4*d)))

def gaussianTail2 (d a : ℚ) : ℚ :=
  let c := 2*d*a
  up (expUpper (d*a*a)*(a*a/c+2*a/c^2+2/c^3))

def volumePay (c vu : ℚ) : ℚ :=
  up (expUpper (c*M)*((22/7:ℚ)*su (vu*M))^3/3)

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
  rho : ℚ
  y : ℚ
  L1 : ℚ
  L2 : ℚ
  deriving Inhabited

def rawRow (zl zu : ℚ) (i : ℕ) : Row :=
  let n : ℕ := 2^i
  let w : ℚ := n
  let x := zl^n
  let y := zu^n
  let pl := down (x/(1+x))
  let ph := min (1/2) (up (y/(1+y)))
  let ql := down (x*x/(1+x*x))
  let qh := min (1/2) (up (y*y/(1+y*y)))
  let vl := down (pl*(1-pl))
  let vh := up (ph*(1-ph))
  let ul := down (ql*(1-ql))
  let uh := up (qh*(1-qh))
  let ac := up (2*w*min (ph-ql) (y*(1-x)/((1+x)*(1+x*x))))
  ⟨w,pl,ph,ql,qh,vl,vh,ul,uh,ac,min 1 (up (1-2*vl)),y,0,0⟩

def cappedRows : List Row → Option Row → List Row
  | [], _ => []
  | r::rs, prev =>
    let (R,B,p1,p2) := match prev with
      | none => (0,0,0,0)
      | some p => (up (p.y*(1+p.y)/(2*(1+p.y*p.y))),r.ph/2,p.L1,p.L2)
    let l1 := min (3/2) (up (R*p1+B+1/2))
    let l2 := min 3 (up (R^2*p2+(2*R*B+R)*p1+B^2+B+3/4))
    let r' := {r with L1 := l1, L2 := l2}
    r'::cappedRows rs (some r')

def rows (zl zu : ℚ) : List Row :=
  cappedRows ((List.range 9).map (rawRow zl zu)) none

def coarseSq (r : Row) : ℚ :=
  let C := su r.L2
  let b := min (up (2*r.w*C/sl M)) (up (2*su (r.w*r.L1*r.y)))
  if 0<r.pl then
    min b (min (up (r.ac*C/(r.pl*sl M))) (up (r.ac*su (r.L1/(r.w*r.pl)))))
  else b

def coarseFirst (r : Row) : ℚ :=
  let b := min (up (2*r.w*r.L1/M)) (up (2*r.y))
  if 0<r.pl then min b (min (up (r.ac*r.L1/(r.pl*M))) (up (r.ac/r.w)))
  else b

/-- Optimize the exact quadratic majorant with an outward rational
choice of t. Every positive t is valid; its optimality is not a
premise of soundness. -/
def youngCost (mu v s : ℚ) : ℚ :=
  let e2 := v+mu*mu
  let b := e2-4*s*mu+4*s*s
  if e2=0 then 0
  else if e2<0 ∨ b<0 then 10^6
  else
    let t := su (b/e2)
    max 0 ((1/2+t/4+1/(4*t))*e2-(s+s/t)*mu+s*s/t)

def prefixCosts (rs : List Row) (n : ℕ) (zl zu : ℚ) : Option (ℚ × ℚ) :=
  let fine := rs.take n
  let coarse := rs.drop n
  if !(fine.all (fun r => decide (r.rho<1))) then none
  else
    let sL := 4/(1-zl)
    let sU := 4/(1-zu)
    let ql := if n=0 then 0 else (fine.getD (n-1) default).ql
    let coeff := fine.map (fun r => up (2*r.w*(r.ph-ql)))
    let ps := fine.zip coeff
    let v := sumQ (ps.map (fun (r,c) => up (c*c*r.rho/(1-r.rho)^2)))
    let mu := sumQ (coeff.drop 1)/2+
      sumQ (ps.map (fun (r,c) => c*r.rho/(1-r.rho)))
    let c2 := 1/10^9+sumQ (coarse.map coarseSq)
    let c1 := 1/10^9+sumQ (coarse.map coarseFirst)
    let old := v+max ((mu-sL)^2) ((mu-sU)^2)
    let sq := sU*sU+min old (youngCost mu v sL)
    let pre := if n=0 then up (sU/sl M) else up (su sq/sl M)
    let h := mu-sL
    let adverse := if n=0 then 0 else up (max 0 ((su (v+h*h)+h)/2)/M)
    some (up (pre+c2),up (adverse+c1))

structure Bounds where
  rs : List Row
  vl : ℚ
  vu : ℚ
  amin : ℚ
  D : ℚ
  J3 : ℚ
  J4 : ℚ
  A : ℚ
  E : ℚ

def bounds (zl zu : ℚ) : Bounds :=
  let rs := rows zl zu
  let vl := down (sumQ (rs.map (fun r => 2*r.w*r.vl*(1-r.w/M))))
  let vu := up (sumQ (rs.map (fun r => 2*r.w*r.vh))+pad)
  let amin := down (sumQ (rs.map
    (fun r => r.w*min (2*r.vl) (4*r.ul)*(1-r.w/M)))/vu)
  let D := sumQ (rs.map (fun r =>
    let cap := if r.pl=0 then 1/r.w else min (1/r.w) (r.L1/(r.pl*M))
    up (r.w*r.w*max 0 (4*r.uh-2*r.vl)*cap)))
  let J3 := pad+sumQ (rs.map (fun r =>
    up (r.w^2*max (2*r.vh*(1-2*r.pl)) (8*r.uh*(1-2*r.ql)))))
  let J4 := pad+sumQ (rs.map (fun r => up (r.w^3*
    max (2*max (r.vh*(1-3*r.vl)) (3*r.vh^2))
        (16*max (r.uh*(1-3*r.ul)) (3*r.uh^2)))))
  let (A,E) := (List.range 10).foldl (fun (a,e) n =>
    match prefixCosts rs n zl zu with
    | none => (a,e)
    | some (b,c) => (min a b,min e c)) (10^6,10^6)
  ⟨rs,vl,vu,amin,D,J3,J4,A,E⟩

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

def margin (zl zu a : ℚ) : ℚ :=
  let b := bounds zl zu
  let vl := b.vl
  let vu := b.vu
  let amin := b.amin
  let d := damping b.rs vu a 2
  if vl≤0 ∨ vu≤0 ∨ sl amin≤0 ∨ d≤0 ∨ sl M≤0 then -1
  else
    let av := 1+b.D/vl
    let base := 1/(av*su av)-(3/2)*b.A*b.A/(vl*amin*amin*sl amin)
    let c := min 1 (amin/(16/25))
    let jb := 5/2-(3/2)*av/c-(13/5)*b.A*b.A/(vl*c)
    let base' := if 0<jb then max base (jb/(c*su c)) else base
    if base'≤0 then -1
    else
      let G := down ((6/5)*base')
      let cross := min b.E (b.A/sl M)
      let e4 := up ((cross*b.J3/6+b.J4/(24*M))/(vl*vl))
      let e6 := up (b.J3*b.J3/(72*vl^3*M))
      let err := up (e4*gaussianI d 6+e6*gaussianI d 8)
      let v0 := (b.rs.getD 0 default).vl
      let c0 := 2*(1-2/M)*v0*(23/48)^2
      if c0*M<2 ∨ v0*M<2 then -1
      else
        match middleTail b.rs vl vu 8 a with
        | none => -1
        | some tail =>
          let ref := gaussianTail2 (amin/2) (a*sl (vl*M))+
            gaussianI (amin/2) 4/(12*vl*M)
          down (G-err-tail-volumePay c0 vu-volumePay v0 vu-ref)

def zAt (i : ℕ) : ℚ := 1/3+5*(i:ℚ)/(9*8192)
def cutoff (i : ℕ) : ℚ := (i:ℚ)/128

def accept (l u a : ℕ) : Bool :=
  decide (l<u ∧ u≤8192 ∧ 2≤a ∧ a≤64 ∧
    cutoff a ≤ (1-zAt u)/2 ∧ 1/100 < margin (zAt l) (zAt u) (cutoff a))

lemma pow89_512_lt_tiny : (8/9:ℚ)^512 < 1/10^25 := by
  have h20 : (8/9:ℚ)^20 < 1/10 := by norm_num
  have hpos : 0 < (8/9:ℚ) := by norm_num
  have hpow : ((8/9:ℚ)^20)^25 < (1/10)^25 :=
    pow_lt_pow_left₀ h20 (pow_nonneg hpos.le _) (by norm_num)
  have h12le : (8/9:ℚ)^12 ≤ 1 := pow_le_one₀ hpos.le (by norm_num)
  rw [show 512=20*25+12 by norm_num,pow_add,pow_mul]
  simpa using mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hpow h12le
    (pow_nonneg (pow_nonneg hpos.le _) _) (by norm_num : (0:ℚ)<1)

theorem tail_constants :
    (16*2*512^3:ℚ)*(8/9)^512 < pad ∧
    (16*512*(7/4):ℚ)*(8/9)^512 < 1/10^18 ∧
    (2:ℚ)*(8/9)^512 < 1/4 ∧
    (4:ℚ)*(8/9)^512 < 1/10^9 := by
  constructor
  · exact (mul_lt_mul_of_pos_left pow89_512_lt_tiny (by norm_num)).trans
      (by norm_num [pad])
  constructor
  · exact (mul_lt_mul_of_pos_left pow89_512_lt_tiny (by norm_num)).trans
      (by norm_num)
  constructor
  · exact (mul_lt_mul_of_pos_left pow89_512_lt_tiny (by norm_num)).trans
      (by norm_num)
  · exact (mul_lt_mul_of_pos_left pow89_512_lt_tiny (by norm_num)).trans
      (by norm_num)

#print axioms expUpper_sound
#print axioms tail_constants

end Swarm.BBFM7.ModerateYoungReplay
