import Mathlib.Analysis.Real.Pi.Bounds
import Swarm.Contributions.BBFM7ExactFourierInversion
import Mathlib.Tactic

/-! Closed scalar soundness on the exact ten #507/#511 cells, using
the #508 two-layer reserve and the elementary analytic checks of #506.
Only the accepted physical partition and its existing witness data are used.
All arithmetic checks are separate kernel-checkable propositions. -/
namespace Swarm.BBFM7.AdaptiveScalarSoundness

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

structure Cell where
  lo : ℕ
  hi : ℕ
  normWitness : ℕ
  v0 : ℝ
  q : ℝ
  c2 : ℝ
  c4 : ℝ
  c6 : ℝ
  d : ℝ
  dh : ℝ
  s0 : ℝ
  b0 : ℝ
  bd : ℝ
  x0 : ℝ
  e0 : ℝ
  t0 : ℝ
  xh : ℝ
  eh : ℝ
  th : ℝ
  i04 : ℝ
  i06 : ℝ
  id4 : ℝ
  id6 : ℝ
  id8 : ℝ

def scaled (x : ℕ) : ℝ := (x:ℝ)/1000000

def mkCell (lo hi D : ℕ) (v0 q c2 c4 c6 d dh s0 b0 bd x0 e0 t0 xh eh th i04 i06 id4 id6 id8 : ℕ) : Cell :=
  ⟨lo,hi,D,scaled v0, scaled q, scaled c2, scaled c4, scaled c6, scaled d, scaled dh, scaled s0, scaled b0, scaled bd, scaled x0, scaled e0, scaled t0, scaled xh, scaled eh, scaled th, scaled i04, scaled i06, scaled id4, scaled id6, scaled id8⟩

def data (i : Fin 10) : Cell :=
  match i.val with
  | 0 => mkCell 0 4 284 95286870 76 21408 3920 180 470752 408026 2440374 1414214 1457485 2977712 58007 165329 2429968 96124 346604 4242642 21213210 4932661 26195646 194762340
  | 1 => mkCell 4 9 393 94820439 163 41195 5566 188 451699 390916 2434394 1414214 1487906 2963137 58786 167257 2316675 106816 404376 4242642 21213210 5469387 30271193 234557030
  | 2 => mkCell 9 19 396 120529728 269 42977 5571 181 407924 355904 2744650 1414214 1565707 3766551 28415 88343 2681061 76181 348527 4242642 21213210 7056892 43248816 371076123
  | 3 => mkCell 19 41 344 241494222 311 34172 4435 144 325127 288068 3885021 1414214 1753774 7546694 1141 4727 4347922 16962 127533 4242642 21213210 12443107 95678820 1029984806
  | 4 => mkCell 41 56 408 569210908 154 44008 3391 66 302633 267081 5964535 1414214 1817783 17787838 1 7 9501587 244 2868 4242642 21213210 14885753 122968687 1422152920
  | 5 => mkCell 56 66 406 829517994 116 40843 2900 52 291630 251606 7200338 1414214 1851757 25922433 1 8 13044479 18 268 4242642 21213210 16329802 139987330 1680059168
  | 6 => mkCell 66 75 381 1012444458 109 34732 2615 50 278417 233867 7954733 1414214 1895188 31638888 1 9 14798583 6 106 4242642 21213210 18336742 164651782 2069849316
  | 7 => mkCell 75 83 367 1190488000 104 31144 2406 47 269359 218879 8625862 1414214 1926790 37202747 1 9 16285800 2 41 4242642 21213210 19917403 184859268 2402026434
  | 8 => mkCell 83 90 360 1361303288 101 29002 2249 44 263668 206402 9223960 1414214 1947473 42540719 1 10 17560978 1 23 4242642 21213210 21009609 199205147 2644302739
  | _ => mkCell 90 96 358 1522133760 98 27814 2130 41 260600 196211 9753633 1414214 1958903 47566678 1 10 18666211 1 26 4242642 21213210 21633431 207534834 2787305906

def closedTail (d s : ℝ) : ℝ :=
  Real.exp (-d*s^2)*(s/(2*d)+1/(4*d^2*s))

def closedEven (d : ℝ) : ℕ → ℝ
  | 0 => Real.sqrt (Real.pi/d)/2
  | n+1 => ((2*(n:ℝ)+1)/(2*d))*closedEven d n

def lowBudget (V q c2 c4 c6 d s0 : ℝ) : ℝ :=
  5/4-closedTail (1/2) s0-
    (1/(12*V))*closedEven (1/2) 2-q*closedEven (1/2) 3-
    c2*closedEven d 2-c4*closedEven d 3-c6*closedEven d 4

def Cert (c : Cell) : Prop :=
  0<c.v0 ∧ 0<c.d ∧ 0<c.dh ∧ 0<c.s0 ∧
  0≤c.q ∧ 0≤c.c2 ∧ 0≤c.c4 ∧ 0≤c.c6 ∧ 16*c.s0^2≤c.v0 ∧
  0≤c.b0 ∧ 0≤c.bd ∧ 1≤(1/2:ℝ)*c.b0^2 ∧ 1≤c.d*c.bd^2 ∧
  0≤c.x0 ∧ 0≤c.xh ∧ c.x0≤(1/2:ℝ)*c.s0^2 ∧ c.xh≤c.dh*c.s0^2 ∧
  1≤c.e0*(1+c.x0/32)^32 ∧ 1≤c.eh*(1+c.xh/32)^32 ∧
  c.e0*(c.s0/(2*(1/2:ℝ))+1/(4*(1/2:ℝ)^2*c.s0))≤c.t0 ∧
  c.eh*(c.s0/(2*c.dh)+1/(4*c.dh^2*c.s0))≤c.th ∧
  (3/(4*(1/2:ℝ)^2))*c.b0≤c.i04 ∧
  (15/(8*(1/2:ℝ)^3))*c.b0≤c.i06 ∧
  (3/(4*c.d^2))*c.bd≤c.id4 ∧
  (15/(8*c.d^3))*c.bd≤c.id6 ∧
  (105/(16*c.d^4))*c.bd≤c.id8 ∧ 0≤c.i04 ∧
  c.th+1/50000+1/20+c.t0+c.i04/(12*c.v0)+
    c.q*c.i06+c.c2*c.id4+c.c4*c.id6+c.c6*c.id8≤5/4

private theorem cert_0 : Cert (data 0) := by
  unfold Cert
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [data,mkCell,scaled]

private theorem cert_1 : Cert (data 1) := by
  unfold Cert
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [data,mkCell,scaled]

private theorem cert_2 : Cert (data 2) := by
  unfold Cert
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [data,mkCell,scaled]

private theorem cert_3 : Cert (data 3) := by
  unfold Cert
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [data,mkCell,scaled]

private theorem cert_4 : Cert (data 4) := by
  unfold Cert
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [data,mkCell,scaled]

private theorem cert_5 : Cert (data 5) := by
  unfold Cert
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [data,mkCell,scaled]

private theorem cert_6 : Cert (data 6) := by
  unfold Cert
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [data,mkCell,scaled]

private theorem cert_7 : Cert (data 7) := by
  unfold Cert
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [data,mkCell,scaled]

private theorem cert_8 : Cert (data 8) := by
  unfold Cert
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [data,mkCell,scaled]

private theorem cert_9 : Cert (data 9) := by
  unfold Cert
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [data,mkCell,scaled]

theorem cert_all (i : Fin 10) : Cert (data i) := by
  fin_cases i
  · exact cert_0
  · exact cert_1
  · exact cert_2
  · exact cert_3
  · exact cert_4
  · exact cert_5
  · exact cert_6
  · exact cert_7
  · exact cert_8
  · exact cert_9

private theorem exp_nmul (x : ℝ) (n : ℕ) :
    Real.exp ((n:ℝ)*x)=Real.exp x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,ih,pow_succ]

theorem exp_inv32 (x : ℝ) (hx : 0≤x) :
    Real.exp (-x)≤1/(1+x/32)^32 := by
  have hb : 1+x/32≤Real.exp (x/32) := by
    linarith only [Real.add_one_le_exp (x/32)]
  have hp : 0<1+x/32 := by linarith
  have h := pow_le_pow_left₀ hp.le hb 32
  have he : Real.exp (x/32)^32=Real.exp x := by
    calc
      _ = Real.exp ((32:ℝ)*(x/32)) := (exp_nmul (x/32) 32).symm
      _ = _ := by congr 1; ring
  rw [he] at h
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (pow_pos hp 32) h

theorem tail_upper (d s x e T : ℝ) (hd : 0<d) (hs : 0<s)
    (hx : 0≤x) (hxb : x≤d*s^2) (he : 1≤e*(1+x/32)^32)
    (hT : e*(s/(2*d)+1/(4*d^2*s))≤T) : closedTail d s≤T := by
  have hpos : 0<(1+x/32)^32 := by positivity
  have hinv : 1/(1+x/32)^32≤e := (div_le_iff₀ hpos).2 he
  have hE : Real.exp (-d*s^2)≤e :=
    (Real.exp_le_exp.mpr (show -d*s^2≤ -x by linarith only [hxb])).trans
      ((exp_inv32 x hx).trans hinv)
  exact (mul_le_mul_of_nonneg_right hE (by positivity :
    0≤s/(2*d)+1/(4*d^2*s))).trans hT

theorem base_upper (d b : ℝ) (hd : 0<d) (hb : 0≤b)
    (hs : 1≤d*b^2) : closedEven d 0≤b := by
  have hp : Real.pi/d≤(2*b)^2 := by
    apply (div_le_iff₀ hd).2
    nlinarith only [Real.pi_lt_d2,hs]
  have hh := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_sq (show 0≤2*b by positivity)] at hh
  simp only [closedEven]
  linarith only [hh]

private theorem even_two (d : ℝ) (hd : 0<d) :
    closedEven d 2=(3/(4*d^2))*closedEven d 0 := by
  norm_num [closedEven]; field_simp [hd.ne']; ring
private theorem even_three (d : ℝ) (hd : 0<d) :
    closedEven d 3=(15/(8*d^3))*closedEven d 0 := by
  norm_num [closedEven]; field_simp [hd.ne']; ring
private theorem even_four (d : ℝ) (hd : 0<d) :
    closedEven d 4=(105/(16*d^4))*closedEven d 0 := by
  norm_num [closedEven]; field_simp [hd.ne']; ring

theorem moment_two_upper (d b M : ℝ) (hd : 0<d) (hb : 0≤b)
    (hs : 1≤d*b^2) (hM : (3/(4*d^2))*b≤M) : closedEven d 2≤M := by
  rw [even_two d hd]
  exact (mul_le_mul_of_nonneg_left (base_upper d b hd hb hs) (by positivity)).trans hM

theorem moment_three_upper (d b M : ℝ) (hd : 0<d) (hb : 0≤b)
    (hs : 1≤d*b^2) (hM : (15/(8*d^3))*b≤M) : closedEven d 3≤M := by
  rw [even_three d hd]
  exact (mul_le_mul_of_nonneg_left (base_upper d b hd hb hs) (by positivity)).trans hM

theorem moment_four_upper (d b M : ℝ) (hd : 0<d) (hb : 0≤b)
    (hs : 1≤d*b^2) (hM : (105/(16*d^4))*b≤M) : closedEven d 4≤M := by
  rw [even_four d hd]
  exact (mul_le_mul_of_nonneg_left (base_upper d b hd hb hs) (by positivity)).trans hM

/-- The actual closed scalar guard of #479, with a further margin of 1/20.
The only remaining inequality on V is its physical variance lower bound. -/
theorem cell_margin (i : Fin 10) (V : ℝ) (hV : (data i).v0≤V) :
    let c := data i
    closedTail c.dh c.s0+1/50000+1/20 ≤
      lowBudget V c.q c.c2 c.c4 c.c6 c.d c.s0 := by
  let c := data i
  change c.v0≤V at hV
  change closedTail c.dh c.s0+1/50000+1/20 ≤
    lowBudget V c.q c.c2 c.c4 c.c6 c.d c.s0
  have hc := cert_all i
  change Cert c at hc
  unfold Cert at hc
  obtain ⟨hv0,hd,hdh,hs0,hq,hc2,hc4,hc6,hcut,hb0,hbd,hb0sq,hbdsq,
    hx0,hxh,hx0b,hxhb,he0,heh,ht0,hth,hi04,hi06,hid4,hid6,hid8,hi04nn,hm⟩ := hc
  have hv := hv0.trans_le hV
  have ht0' := tail_upper (1/2) c.s0 c.x0 c.e0 c.t0 (by norm_num) hs0 hx0 hx0b he0 ht0
  have hth' := tail_upper c.dh c.s0 c.xh c.eh c.th hdh hs0 hxh hxhb heh hth
  have hi04' := moment_two_upper (1/2) c.b0 c.i04 (by norm_num) hb0 hb0sq hi04
  have hi06' := moment_three_upper (1/2) c.b0 c.i06 (by norm_num) hb0 hb0sq hi06
  have hid4' := moment_two_upper c.d c.bd c.id4 hd hbd hbdsq hid4
  have hid6' := moment_three_upper c.d c.bd c.id6 hd hbd hbdsq hid6
  have hid8' := moment_four_upper c.d c.bd c.id8 hd hbd hbdsq hid8
  have hinv : 1/(12*V)≤1/(12*c.v0) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hV])
  have hVterm : (1/(12*V))*closedEven (1/2) 2≤c.i04/(12*c.v0) := by
    calc
      _ ≤ (1/(12*V))*c.i04 :=
        mul_le_mul_of_nonneg_left hi04' (by positivity)
      _ ≤ (1/(12*c.v0))*c.i04 :=
        mul_le_mul_of_nonneg_right hinv hi04nn
      _ = _ := by ring
  have hqterm := mul_le_mul_of_nonneg_left hi06' hq
  have hc2term := mul_le_mul_of_nonneg_left hid4' hc2
  have hc4term := mul_le_mul_of_nonneg_left hid6' hc4
  have hc6term := mul_le_mul_of_nonneg_left hid8' hc6
  unfold lowBudget
  linarith only [hm,ht0',hth',hVterm,hqterm,hc2term,hc4term,hc6term]

theorem cell_cutoff (i : Fin 10) (V : ℝ) (hV : (data i).v0≤V) :
    (data i).s0≤Real.sqrt V/4 := by
  let c := data i
  change c.v0≤V at hV
  change c.s0≤Real.sqrt V/4
  have hc := cert_all i
  change Cert c at hc
  unfold Cert at hc
  obtain ⟨hv0,hd,hdh,hs0,hq,hc2,hc4,hc6,hcut,_⟩ := hc
  have hb : (4*c.s0)^2≤V := by nlinarith only [hcut,hV]
  have h := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq (show 0≤4*c.s0 by positivity)] at h
  linarith only [h]


/-- Unchanged physical endpoints (denominator 288), and the exact
deterministic aggregate caps from #507. J and Q include the dyadic pad. -/
structure Caps where
  n : ℝ
  sqrtN : ℝ
  vl : ℝ
  vu : ℝ
  J : ℝ
  Q : ℝ
  root : ℝ
  child : ℝ

def mkCaps (n sn vl vu J Q root child : ℕ) : Caps :=
  ⟨(n:ℝ)/288, scaled sn, scaled vl, scaled vu,
    scaled J+1/10^12, 2*(scaled Q+1/10^12), scaled root, scaled child⟩

def caps (i : Fin 10) : Caps :=
  match i.val with
  | 0 => mkCaps 14112 7000000 1944630 2055693 2123740 6966 972790 0
  | 1 => mkCaps 14112 7000000 1935111 2070895 2157498 14942 940312 2
  | 2 => mkCaps 18432 8000000 1883277 2146419 2319793 30430 880051 30
  | 3 => mkCaps 38912 11623730 1787375 2347841 2782460 67005 766290 286
  | 4 => mkCaps 83968 17074997 1952324 2338811 3143180 85354 700919 2876
  | 5 => mkCaps 114688 19955506 2083053 2349585 3593871 99941 661878 7311
  | 6 => mkCaps 135168 21664102 2157197 2405991 4020788 118709 629465 11925
  | 7 => mkCaps 153600 23094010 2232165 2462433 4384525 137989 602611 17419
  | 8 => mkCaps 169984 24294489 2306425 2516437 4692175 157176 580498 23486
  | _ => mkCaps 184320 25298221 2378334 2565791 4948616 175594 562500 29777

def D (i : Fin 10) : ℝ := ((data i).normWitness:ℝ)/1000
def reserve (a : Caps) : ℝ :=
  (191/192)*a.root+(11/3)*(1-2/2048)*a.child

structure PhysicalCert (c : Cell) (a : Caps) (D : ℝ) : Prop where
  npos : 0<a.n
  snpos : 0<a.sqrtN
  snsq : a.sqrtN^2≤a.n
  vlpos : 0<a.vl
  vu5 : a.vu≤5
  Jnn : 0≤a.J
  Qnn : 0≤a.Q
  Dnn : 0≤D
  v0 : c.v0≤a.vl*a.n
  dpos : 0<c.d
  dhpos : 0<c.dh
  qnn : 0≤c.q
  c2nn : 0≤c.c2
  c4nn : 0≤c.c4
  c6nn : 0≤c.c6
  damp : c.d*a.vu≤reserve a
  middle : c.dh*a.vu≤(9/10)*(a.root-2/a.n)
  quartic : a.Q≤c.q*a.vl^2*a.n
  square : (32/31:ℝ)*D^2≤2*c.c2*a.vl
  cubic : (32/31:ℝ)*D*a.J≤6*c.c4*a.vl^2*a.sqrtN
  sextic : (32/31:ℝ)*a.J^2≤72*c.c6*a.vl^3*a.n

private theorem phys_0 : PhysicalCert (data 0) (caps 0) (D 0) := by
  constructor <;> norm_num [data,mkCell,caps,mkCaps,scaled,D,reserve]

private theorem phys_1 : PhysicalCert (data 1) (caps 1) (D 1) := by
  constructor <;> norm_num [data,mkCell,caps,mkCaps,scaled,D,reserve]

private theorem phys_2 : PhysicalCert (data 2) (caps 2) (D 2) := by
  constructor <;> norm_num [data,mkCell,caps,mkCaps,scaled,D,reserve]

private theorem phys_3 : PhysicalCert (data 3) (caps 3) (D 3) := by
  constructor <;> norm_num [data,mkCell,caps,mkCaps,scaled,D,reserve]

private theorem phys_4 : PhysicalCert (data 4) (caps 4) (D 4) := by
  constructor <;> norm_num [data,mkCell,caps,mkCaps,scaled,D,reserve]

private theorem phys_5 : PhysicalCert (data 5) (caps 5) (D 5) := by
  constructor <;> norm_num [data,mkCell,caps,mkCaps,scaled,D,reserve]

private theorem phys_6 : PhysicalCert (data 6) (caps 6) (D 6) := by
  constructor <;> norm_num [data,mkCell,caps,mkCaps,scaled,D,reserve]

private theorem phys_7 : PhysicalCert (data 7) (caps 7) (D 7) := by
  constructor <;> norm_num [data,mkCell,caps,mkCaps,scaled,D,reserve]

private theorem phys_8 : PhysicalCert (data 8) (caps 8) (D 8) := by
  constructor <;> norm_num [data,mkCell,caps,mkCaps,scaled,D,reserve]

private theorem phys_9 : PhysicalCert (data 9) (caps 9) (D 9) := by
  constructor <;> norm_num [data,mkCell,caps,mkCaps,scaled,D,reserve]

theorem physical_cert (i : Fin 10) : PhysicalCert (data i) (caps i) (D i) := by
  fin_cases i
  · exact phys_0
  · exact phys_1
  · exact phys_2
  · exact phys_3
  · exact phys_4
  · exact phys_5
  · exact phys_6
  · exact phys_7
  · exact phys_8
  · exact phys_9

/-- All normalized coefficients, and the outside decay, follow from the
existing continuous physical source bounds; no scalar margin is assumed.
Here C,Q,R are the literal cubic, quartic and reserve budgets; B is m*unitVar z. -/
theorem normalize_physical (i : Fin 10) (N V C Q R B : ℝ)
    (hN : (caps i).n≤N)
    (hVL : (caps i).vl*N≤V) (hVU : V≤(caps i).vu*N)
    (hC0 : 0≤C) (hC : C≤(caps i).J*N)
    (hQ : Q≤(caps i).Q*N)
    (hR : reserve (caps i)*N≤R)
    (hB : (caps i).root*N≤B) :
    let c := data i
    0<V ∧ V≤5*N ∧ c.v0≤V ∧
    Q/V^2≤c.q ∧
    ((32/31:ℝ)*(D i)^2*N)/(2*V)≤c.c2 ∧
    (C*((32/31:ℝ)*D i*Real.sqrt N))/(6*V^2)≤c.c4 ∧
    (C^2*(32/31:ℝ))/(72*V^3)≤c.c6 ∧
    c.d*V≤R ∧ c.dh*V≤(9/10)*(B-1) := by
  let c := data i
  let a := caps i
  let D0 := D i
  have h := physical_cert i
  change PhysicalCert c a D0 at h
  change a.n≤N at hN
  change a.vl*N≤V at hVL
  change V≤a.vu*N at hVU
  change C≤a.J*N at hC
  change Q≤a.Q*N at hQ
  change reserve a*N≤R at hR
  change a.root*N≤B at hB
  have hn := h.npos.trans_le hN
  have hv := (mul_pos h.vlpos hn).trans_le hVL
  have hv0 := h.v0.trans ((mul_le_mul_of_nonneg_left hN h.vlpos.le).trans hVL)
  have hV2 := pow_le_pow_left₀ (mul_nonneg h.vlpos.le hn.le) hVL 2
  have hV3 := pow_le_pow_left₀ (mul_nonneg h.vlpos.le hn.le) hVL 3
  have hsn : a.sqrtN≤Real.sqrt N := by
    have hh := Real.sqrt_le_sqrt (h.snsq.trans hN)
    rw [Real.sqrt_sq h.snpos.le] at hh
    exact hh
  have hs := Real.sq_sqrt hn.le
  have hq : Q/V^2≤c.q := by
    apply (div_le_iff₀ (pow_pos hv 2)).2
    calc
      Q ≤ a.Q*N := hQ
      _ ≤ (c.q*a.vl^2*a.n)*N := mul_le_mul_of_nonneg_right h.quartic hn.le
      _ ≤ (c.q*a.vl^2*N)*N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN
          (mul_nonneg h.qnn (sq_nonneg _))) hn.le
      _ = c.q*(a.vl*N)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hV2 h.qnn
  have h2 : ((32/31:ℝ)*D0^2*N)/(2*V)≤c.c2 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hv)).2
    calc
      _ ≤ (2*c.c2*a.vl)*N := mul_le_mul_of_nonneg_right h.square hn.le
      _ = c.c2*(2*(a.vl*N)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hVL (by norm_num)) h.c2nn
  have h4 : C*((32/31:ℝ)*D0*Real.sqrt N)/(6*V^2)≤c.c4 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (pow_pos hv 2))).2
    have hpos : 0≤(32/31:ℝ)*D0*Real.sqrt N :=
      mul_nonneg (mul_nonneg (by norm_num) h.Dnn) (Real.sqrt_nonneg _)
    calc
      _ ≤ (a.J*N)*((32/31:ℝ)*D0*Real.sqrt N) :=
        mul_le_mul_of_nonneg_right hC hpos
      _ = ((32/31:ℝ)*D0*a.J)*(N*Real.sqrt N) := by ring
      _ ≤ (6*c.c4*a.vl^2*a.sqrtN)*(N*Real.sqrt N) :=
        mul_le_mul_of_nonneg_right h.cubic (mul_nonneg hn.le (Real.sqrt_nonneg _))
      _ ≤ (6*c.c4*a.vl^2*Real.sqrt N)*(N*Real.sqrt N) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsn
            (mul_nonneg (mul_nonneg (by norm_num) h.c4nn) (sq_nonneg _)))
          (mul_nonneg hn.le (Real.sqrt_nonneg _))
      _ = (6*c.c4*a.vl^2*N)*(Real.sqrt N)^2 := by ring
      _ = c.c4*(6*(a.vl*N)^2) := by rw [hs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hV2 (by norm_num)) h.c4nn
  have h6 : C^2*(32/31:ℝ)/(72*V^3)≤c.c6 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (pow_pos hv 3))).2
    calc
      _ ≤ (a.J*N)^2*(32/31:ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC0 hC 2) (by norm_num)
      _ = ((32/31:ℝ)*a.J^2)*N^2 := by ring
      _ ≤ (72*c.c6*a.vl^3*a.n)*N^2 :=
        mul_le_mul_of_nonneg_right h.sextic (sq_nonneg _)
      _ ≤ (72*c.c6*a.vl^3*N)*N^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN
          (mul_nonneg (mul_nonneg (by norm_num) h.c6nn) (pow_nonneg h.vlpos.le 3))) (sq_nonneg _)
      _ = c.c6*(72*(a.vl*N)^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hV3 (by norm_num)) h.c6nn
  have hd : c.d*V≤R := calc
    _ ≤ c.d*(a.vu*N) := mul_le_mul_of_nonneg_left hVU h.dpos.le
    _ = (c.d*a.vu)*N := by ring
    _ ≤ reserve a*N := mul_le_mul_of_nonneg_right h.damp hn.le
    _ ≤ _ := hR
  have hNdiv : 1≤N/a.n := (le_div_iff₀ h.npos).2 (by simpa using hN)
  have hmid : c.dh*V≤(9/10)*(B-1) := calc
    _ ≤ c.dh*(a.vu*N) := mul_le_mul_of_nonneg_left hVU h.dhpos.le
    _ = (c.dh*a.vu)*N := by ring
    _ ≤ ((9/10:ℝ)*(a.root-2/a.n))*N :=
      mul_le_mul_of_nonneg_right h.middle hn.le
    _ = (9/10:ℝ)*(a.root*N-2*(N/a.n)) := by ring
    _ ≤ _ := by linarith only [hB,hNdiv]
  exact ⟨hv,hVU.trans (mul_le_mul_of_nonneg_right h.vu5 hn.le),
    hv0,hq,h2,h4,h6,hd,hmid⟩

/-- Unconditional scalar guard at every physical reference variance
bounded below by the already computed same-cell deterministic cap. -/
theorem physical_scalar_margin (i : Fin 10) (N V : ℝ)
    (hN : (caps i).n≤N) (hV : (caps i).vl*N≤V) :
    let c := data i
    c.s0≤Real.sqrt V/4 ∧
    closedTail c.dh c.s0+1/50000+1/20≤
      lowBudget V c.q c.c2 c.c4 c.c6 c.d c.s0 := by
  have h := physical_cert i
  have hv0 : (data i).v0≤V := h.v0.trans
    ((mul_le_mul_of_nonneg_left hN h.vlpos.le).trans hV)
  exact ⟨cell_cutoff i V hv0,cell_margin i V hv0⟩

end
end Swarm.BBFM7.AdaptiveScalarSoundness

#print axioms Swarm.BBFM7.AdaptiveScalarSoundness.cert_all
#print axioms Swarm.BBFM7.AdaptiveScalarSoundness.physical_cert
#print axioms Swarm.BBFM7.AdaptiveScalarSoundness.normalize_physical
#print axioms Swarm.BBFM7.AdaptiveScalarSoundness.physical_scalar_margin
