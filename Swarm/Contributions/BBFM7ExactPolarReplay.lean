import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-!
Directed rational budget for the exact-polar large-tilt argument.
The only cell inputs are the endpoints j/96 and (j+1)/96. The evaluator
uses no precomputed margin values and no native evaluation. Its full
real-to-rational analytic transport is a remaining obligation.
-/
namespace Swarm.BBFM7.ExactPolarReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

def grid : ℕ := 10^12
def down (x : ℚ) : ℚ := ((⌊x*(grid:ℚ)⌋:ℤ):ℚ)/(grid:ℚ)
def up (x : ℚ) : ℚ := -down (-x)
def sl (x : ℚ) : ℚ := (Nat.sqrt ((x.num.toNat*grid*grid)/x.den):ℚ)/grid
def su (x : ℚ) : ℚ := sl x+1/(grid:ℚ)
def pad : ℚ := 1/10^12
def cutoff : ℚ := 1/4
def sumQ (xs : List ℚ) : ℚ := xs.foldl (·+·) 0

theorem down_le (x : ℚ) : down x≤x := by
  unfold down
  apply (div_le_iff₀ (by norm_num [grid] : (0:ℚ)<grid)).2
  exact Int.floor_le _
theorem le_up (x : ℚ) : x≤up x := by
  unfold up
  linarith only [down_le (-x)]

def expSquares : ℕ → ℚ → ℚ
  | 0,q => q
  | n+1,q => up ((expSquares n q)^2)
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
      rw [pow_two,←Real.exp_add,pow_succ]
      congr 1
      ring
    rw [he]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le ih 2).trans
      (by
        rw [← Rat.cast_pow (expSquares n q) 2]
        exact Rat.cast_le.mpr (le_up _))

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
    exact Rat.cast_le.mpr (le_up _)
  rw [hrat] at hround
  have hh := expSquares_sound 32 _ u (hseed.trans hround)
  have he : (2:ℝ)^32*u=(x:ℝ) := by
    dsimp [u]
    field_simp
  rw [he] at hh
  exact hh

def gaussianI (d : ℚ) (r : ℕ) : ℚ :=
  (List.range (r/2)).foldl (fun v k => up (v*(2*(k:ℚ)+1)/(2*d)))
    (su ((22/7:ℚ)/(4*d)))
def gaussianTail (d b : ℚ) : ℚ :=
  let c := 2*d*b
  up (expUpper (d*b*b)*(b*b/c+2*b/c^2+2/c^3))

structure Row where
  w : ℕ
  vl : ℚ
  vu : ℚ
  ul : ℚ
  uu : ℚ
  deriving Inhabited

def row (l Z : ℚ) (w : ℕ) : Row :=
  let x := l^w
  let y := Z^w
  ⟨w,down (l^(w-1)/(1+y)^2),up (Z^(w-1)/(1+x)^2),
    down (l^(2*w-1)/(1+y*y)^2),up (Z^(2*w-1)/(1+x*x)^2)⟩
def den1 (Z : ℚ) (r : Row) : ℚ :=
  1-Z*r.vu*min 4 (((r.w:ℚ)*cutoff)^2)
def den2 (Z : ℚ) (r : Row) : ℚ :=
  1-Z*r.uu*min 4 ((2*(r.w:ℚ)*cutoff)^2)
def cubicRow (l Z : ℚ) (r : Row) : ℚ :=
  up ((r.w:ℚ)^2*max
    (2*r.vu*(1-l^r.w)/(1+l^r.w)/den1 Z r)
    (8*r.uu*(1-l^(2*r.w))/(1+l^(2*r.w))/den2 Z r))
def fourthRow (Z : ℚ) (r : Row) : ℚ :=
  up ((r.w:ℚ)^3*2*r.vu*(Z*r.vu)/(4*den1 Z r))

structure Term where
  a : ℚ
  b : ℚ
  c : ℚ
  cap : ℚ
  deriving Inhabited

def terms (l Z : ℚ) : List Row → ℚ → List Term
  | [],_ => []
  | r::rs,prev =>
    let y := Z^r.w
    let x := Z^(r.w/2)
    let C := up ((1+y)*(71/100)+y/(2*(1+y))+
      x*(1+x)/(2*(1+x*x))*prev)
    let rat := l^r.w*(1+l^r.w)/(1+l^(2*r.w))
    ⟨2*(1-rat),(r.w:ℚ)*C,Z^(r.w-1),C⟩ :: terms l Z rs C

def normSq (C : ℚ) (ts : List Term) (N : ℚ) : ℚ :=
  (C+sumQ (ts.map (fun t => t.a*min t.b (N*t.c))))^2/N
def normMax (C N : ℚ) (ts : List Term) : ℚ :=
  ts.foldl (fun h t => if N≤t.b/t.c then max h (normSq C ts (t.b/t.c))
    else h) (normSq C ts N)

def marginData (j : ℕ) : ℚ × Bool :=
  let l : ℚ := (j:ℚ)/96
  let Z : ℚ := ((j+1:ℕ):ℚ)/96
  let n := max 49 (2048*l)
  let rs := ([1,2,4,8,16,32] : List ℕ).map (row l Z)
  let root := rs.headD default
  let vl := down (sumQ (rs.map (fun r => 2*(r.w:ℚ)*r.vl*(1-(r.w:ℚ)/2048))))
  let vu := up (sumQ (rs.map (fun r => 2*(r.w:ℚ)*r.vu))+pad)
  let J3 := pad+sumQ (rs.map (cubicRow l Z))
  let C4 := pad+sumQ (rs.map (fourthRow Z))
  let pL := l/(1+l)
  let pU := Z/(1+Z)
  let S := up (2/(2-cutoff^2))
  let Croot := su (1+max 0 (4/(2-cutoff^2)-2)*(1-2*pL)*S)
  let Cprev := su 2/((1-pU)*(2-cutoff^2))
  let ts := terms l Z (rs.drop 1) Cprev
  let D := up (su (normMax Croot n ts)+pad)
  let G := 2*root.vl*(1-cutoff^2/12)+sumQ (((rs.drop 1).take 2).map
    (fun r => (r.w:ℚ)*(1-(r.w:ℚ)/2048)*
      min (2*r.vl*(1-((r.w:ℚ)*cutoff)^2/12))
        (4*r.ul*(1-(2*(r.w:ℚ)*cutoff)^2/12))))
  let d := down (G/(2*vu))
  let dh := down ((9/10)*(root.vl-2/n)/vu)
  let c2 := up (S*D^2/(2*vl))
  let c4 := up (S*D*J3/(6*sl n*vl^2))
  let c6 := up (S*J3^2/(72*n*vl^3))
  let err := up (c2*gaussianI d 4+c4*gaussianI d 6+c6*gaussianI d 8)
  let s0 := cutoff*sl (vl*n)
  let tail := gaussianTail dh s0+1/1000
  let ref := gaussianTail (1/2) s0+gaussianI (1/2) 4/(12*vl*n)+
    2*C4*gaussianI (1/2) 6/(vl^2*n)
  (down (5/4-err-tail-ref),
    decide (0<vl ∧ vl≤vu ∧ vu≤5 ∧ 0<d ∧ 0<dh ∧
      Cprev≤2 ∧ 0<s0) &&
      rs.all (fun r => decide (0<den1 Z r ∧ 0<den2 Z r)) &&
      ts.all (fun t => decide (t.cap≤2 ∧ 0<t.c)))

def accept (j : ℕ) : Bool :=
  (marginData j).2 && decide (1/100 < (marginData j).1)

theorem tail_guards :
    32*64*(1/3:ℚ)^63 < pad^2 ∧
    128*64^3*(1/3:ℚ)^63 < pad ∧
    4*64*(1/3:ℚ)^63 < pad ∧
    1200*49^2*(3/8:ℚ)^24 < 1/1000 := by
  norm_num [pad]

theorem accept0 : accept 0=true := by decide +kernel
theorem accept1 : accept 1=true := by decide +kernel
theorem accept2 : accept 2=true := by decide +kernel
theorem accept3 : accept 3=true := by decide +kernel
theorem accept4 : accept 4=true := by decide +kernel
theorem accept5 : accept 5=true := by decide +kernel
theorem accept6 : accept 6=true := by decide +kernel
theorem accept7 : accept 7=true := by decide +kernel
theorem accept8 : accept 8=true := by decide +kernel
theorem accept9 : accept 9=true := by decide +kernel
theorem accept10 : accept 10=true := by decide +kernel
theorem accept11 : accept 11=true := by decide +kernel
theorem accept12 : accept 12=true := by decide +kernel
theorem accept13 : accept 13=true := by decide +kernel
theorem accept14 : accept 14=true := by decide +kernel
theorem accept15 : accept 15=true := by decide +kernel
theorem accept16 : accept 16=true := by decide +kernel
theorem accept17 : accept 17=true := by decide +kernel
theorem accept18 : accept 18=true := by decide +kernel
theorem accept19 : accept 19=true := by decide +kernel
theorem accept20 : accept 20=true := by decide +kernel
theorem accept21 : accept 21=true := by decide +kernel
theorem accept22 : accept 22=true := by decide +kernel
theorem accept23 : accept 23=true := by decide +kernel
theorem accept24 : accept 24=true := by decide +kernel
theorem accept25 : accept 25=true := by decide +kernel
theorem accept26 : accept 26=true := by decide +kernel
theorem accept27 : accept 27=true := by decide +kernel
theorem accept28 : accept 28=true := by decide +kernel
theorem accept29 : accept 29=true := by decide +kernel
theorem accept30 : accept 30=true := by decide +kernel
theorem accept31 : accept 31=true := by decide +kernel

theorem all_cells_accepted : (List.range 32).all accept=true := by
  simp [List.range_succ, accept0,accept1,accept2,accept3,accept4,accept5,accept6,accept7,accept8,accept9,accept10,accept11,accept12,accept13,accept14,accept15,accept16,accept17,accept18,accept19,accept20,accept21,accept22,accept23,accept24,accept25,accept26,accept27,accept28,accept29,accept30,accept31]

/-- Exact scalar cover without rounding a real tilt to a grid point. -/
theorem continuous_cover_aux (n : ℕ) (hn : 0<n) (x : ℝ)
    (hx : 0≤x) (hu : x≤n) :
    ∃ j : ℕ, j<n ∧ (j:ℝ)≤x ∧ x≤(j+1:ℕ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : x≤(n:ℝ)
    · by_cases hz : n=0
      · subst n
        exact ⟨0,by decide,by simpa using hx,by simpa using hu⟩
      · obtain ⟨j,hj,hl,hh⟩ := ih (by omega) h
        exact ⟨j,by omega,hl,hh⟩
    · exact ⟨n,by omega,le_of_lt (lt_of_not_ge h),hu⟩

theorem continuous_cell_cover (z : ℝ) (hz : 0≤z) (hu : z≤1/3) :
    ∃ j : ℕ, j<32 ∧ (j:ℝ)/96≤z ∧ z≤((j+1:ℕ):ℝ)/96 ∧
      accept j=true := by
  obtain ⟨j,hj,hlo,hhi⟩ := continuous_cover_aux 32 (by decide) (96*z)
    (by linarith) (by norm_num; linarith)
  have ha := List.all_eq_true.mp all_cells_accepted j (List.mem_range.mpr hj)
  exact ⟨j,hj,by linarith,by linarith,ha⟩

/-- Algebraic convexity of the normalized square between two breakpoints.
The remaining tail is decreasing when B=0. This is the exact unbounded-N
principle behind normMax, not a finite sampling argument. -/
theorem square_segment (A B L U N : ℝ)
    (hL : 0<L) (hLU : L<U) (hl : L≤N) (hu : N≤U) :
    (A+B*N)^2/N ≤ max ((A+B*L)^2/L) ((A+B*U)^2/U) := by
  have hN : 0<N := hL.trans_le hl
  have hU : 0<U := hL.trans hLU
  have hwidth : 0<U-L := sub_pos.mpr hLU
  let q := (U-N)/(U-L)
  let r := (N-L)/(U-L)
  have hq : 0≤q := div_nonneg (sub_nonneg.mpr hu) hwidth.le
  have hr : 0≤r := div_nonneg (sub_nonneg.mpr hl) hwidth.le
  have hsum : q+r=1 := by dsimp [q,r]; field_simp [hwidth.ne']; ring
  have hid : q*((A+B*L)^2/L)+r*((A+B*U)^2/U)-(A+B*N)^2/N =
      A^2*(N-L)*(U-N)/(L*U*N) := by
    dsimp [q,r]
    field_simp [hL.ne',hU.ne',hN.ne',hwidth.ne']
    ring
  have hdiff : 0≤A^2*(N-L)*(U-N)/(L*U*N) :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg A) (sub_nonneg.mpr hl))
      (sub_nonneg.mpr hu)) (by positivity)
  calc
    _ ≤ q*((A+B*L)^2/L)+r*((A+B*U)^2/U) := by linarith only [hid,hdiff]
    _ ≤ q*max ((A+B*L)^2/L) ((A+B*U)^2/U)+
        r*max ((A+B*L)^2/L) ((A+B*U)^2/U) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hq)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hr)
    _ = _ := by rw [←add_mul,hsum,one_mul]

end Swarm.BBFM7.ExactPolarReplay
#print axioms Swarm.BBFM7.ExactPolarReplay.all_cells_accepted
#print axioms Swarm.BBFM7.ExactPolarReplay.continuous_cell_cover
#print axioms Swarm.BBFM7.ExactPolarReplay.square_segment
