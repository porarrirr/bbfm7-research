import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-! Compact, independently checkable scalar guard for the large polar ledger.
The named real expressions are identical to the corresponding #479 formulas.
This module does not import or assert the unverified source-law transport.
Every proposed rational witness is checked using ordinary arithmetic tactics. -/
namespace Swarm.BBFM7.CompactPolarScalar

noncomputable section
set_option maxHeartbeats 0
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
  | 0 => mkCell 0 6 393 92105545 183 42409 6194 227 440120 389540 2399290 1414214 1507352 2870000 64024 180297 2240000 114742 432156 4242642 21213210 5836248 33151459 263632885
  | 1 => mkCell 6 13 397 120160320 278 43327 5655 185 405256 360063 2740441 1414214 1570853 3750000 28839 89556 2700000 74862 337565 4242642 21213210 7173613 44253585 382196802
  | 2 => mkCell 13 27 339 249481578 293 32968 4214 135 328067 293585 3948746 1414214 1745898 7790000 938 3942 4570000 13958 104121 4242642 21213210 12166203 92711264 989094974
  | 3 => mkCell 27 36 393 565684128 146 40585 3118 60 309604 274771 5946028 1414214 1797202 17670000 1 7 9710000 208 2367 4242642 21213210 14061934 113547736 1283630293
  | 4 => mkCell 36 42 411 799001856 113 41902 2856 49 299201 260286 7066655 1414214 1828179 24960000 1 8 12990000 19 268 4242642 21213210 15316302 127976688 1497048497
  | 5 => mkCell 42 48 387 957373312 110 36173 2669 50 283215 240893 7735362 1414214 1879066 29910000 1 8 14410000 7 117 4242642 21213210 17569961 155093842 1916665589
  | 6 => mkCell 48 53 370 1133843968 103 31907 2412 46 275159 227006 8418149 1414214 1906375 35430000 1 9 16080000 3 58 4242642 21213210 18884355 171576751 2182442251
  | 7 => mkCell 53 57 360 1293199434 97 29242 2216 42 271115 216539 8990270 1414214 1920540 40410000 1 10 17500000 1 22 4242642 21213210 19596456 180702429 2332805268
  | 8 => mkCell 57 61 357 1421502176 97 28136 2157 42 265005 205065 9425703 1414214 1942554 44420000 1 10 18210000 1 24 4242642 21213210 20745611 195709618 2584795235
  | _ => mkCell 61 64 356 1566709034 92 27167 2029 38 265103 198012 9895418 1414214 1942195 48950000 1 10 19380000 1 26 4242642 21213210 20726445 195456527 2580498308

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
  c.th+1/50000+1/10+c.t0+c.i04/(12*c.v0)+
    c.q*c.i06+c.c2*c.id4+c.c4*c.id6+c.c6*c.id8≤5/4

theorem cert_all (i : Fin 10) : Cert (data i) := by
  fin_cases i <;> norm_num [Cert,data,mkCell,scaled]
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
      _ = _ := by congr 1 <;> ring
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
    nlinarith only [Real.pi_lt_four,hs]
  have hh := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_sq (show 0≤2*b by positivity)] at hh
  simp only [closedEven]
  linarith only [hh]

private theorem even_two (d : ℝ) (hd : 0<d) :
    closedEven d 2=(3/(4*d^2))*closedEven d 0 := by
  norm_num [closedEven] <;> field_simp [hd.ne'] <;> ring
private theorem even_three (d : ℝ) (hd : 0<d) :
    closedEven d 3=(15/(8*d^3))*closedEven d 0 := by
  norm_num [closedEven] <;> field_simp [hd.ne'] <;> ring
private theorem even_four (d : ℝ) (hd : 0<d) :
    closedEven d 4=(105/(16*d^4))*closedEven d 0 := by
  norm_num [closedEven] <;> field_simp [hd.ne'] <;> ring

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

/-- The actual closed scalar guard of #479, with a further margin of 1/10.
The only remaining inequality on V is its physical variance lower bound. -/
theorem cell_margin (i : Fin 10) (V : ℝ) (hV : (data i).v0≤V) :
    let c := data i
    closedTail c.dh c.s0+1/50000+1/10 ≤
      lowBudget V c.q c.c2 c.c4 c.c6 c.d c.s0 := by
  let c := data i
  change c.v0≤V at hV
  change closedTail c.dh c.s0+1/50000+1/10 ≤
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

theorem covers (z : ℝ) (hz : 0≤z) (hu : z≤1/3) :
    ∃ i : Fin 10, ((data i).lo:ℝ)/192≤z ∧ z≤((data i).hi:ℝ)/192 := by
  by_cases h0 : z≤(6:ℝ)/192
  · refine ⟨0, ?_, ?_⟩ <;> norm_num [data,mkCell] <;> linarith
  by_cases h1 : z≤(13:ℝ)/192
  · refine ⟨1, ?_, ?_⟩ <;> norm_num [data,mkCell] <;> linarith
  by_cases h2 : z≤(27:ℝ)/192
  · refine ⟨2, ?_, ?_⟩ <;> norm_num [data,mkCell] <;> linarith
  by_cases h3 : z≤(36:ℝ)/192
  · refine ⟨3, ?_, ?_⟩ <;> norm_num [data,mkCell] <;> linarith
  by_cases h4 : z≤(42:ℝ)/192
  · refine ⟨4, ?_, ?_⟩ <;> norm_num [data,mkCell] <;> linarith
  by_cases h5 : z≤(48:ℝ)/192
  · refine ⟨5, ?_, ?_⟩ <;> norm_num [data,mkCell] <;> linarith
  by_cases h6 : z≤(53:ℝ)/192
  · refine ⟨6, ?_, ?_⟩ <;> norm_num [data,mkCell] <;> linarith
  by_cases h7 : z≤(57:ℝ)/192
  · refine ⟨7, ?_, ?_⟩ <;> norm_num [data,mkCell] <;> linarith
  by_cases h8 : z≤(61:ℝ)/192
  · refine ⟨8, ?_, ?_⟩ <;> norm_num [data,mkCell] <;> linarith
  refine ⟨9, ?_, ?_⟩ <;> norm_num [data,mkCell] <;> linarith

end
end Swarm.BBFM7.CompactPolarScalar

#print axioms Swarm.BBFM7.CompactPolarScalar.cert_all
#print axioms Swarm.BBFM7.CompactPolarScalar.cell_margin
#print axioms Swarm.BBFM7.CompactPolarScalar.cell_cutoff
#print axioms Swarm.BBFM7.CompactPolarScalar.covers
