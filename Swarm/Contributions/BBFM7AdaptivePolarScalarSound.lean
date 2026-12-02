import Swarm.Contributions.BBFM7AdaptivePolarScalarData
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! Soundness of the directed scalar guard on the original #507 cells.
The elementary analytic inequalities follow the independently proposed
#506 argument, now using the original #507 partition and #521 reserve.
Only the finite data module contains the numerical certificate. -/
namespace Swarm.BBFM7.AdaptivePolarScalar

noncomputable section

def closedTail (d s : ℝ) : ℝ :=
  Real.exp (-d*s^2)*(s/(2*d)+1/(4*d^2*s))

def closedEven (d : ℝ) : ℕ → ℝ
  | 0 => Real.sqrt (Real.pi/d)/2
  | n+1 => ((2*(n:ℝ)+1)/(2*d))*closedEven d n

def lowBudget (V q c2 c4 c6 d s0 : ℝ) : ℝ :=
  5/4-closedTail (1/2) s0-
    (1/(12*V))*closedEven (1/2) 2-q*closedEven (1/2) 3-
    c2*closedEven d 2-c4*closedEven d 3-c6*closedEven d 4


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
    (hs : (22/7:ℝ)≤4*d*b^2) : closedEven d 0≤b := by
  have hp : Real.pi/d≤(2*b)^2 := by
    apply (div_le_iff₀ hd).2
    have hpi : Real.pi < (22/7:ℝ) := by linarith only [Real.pi_lt_d4]
    nlinarith only [hpi,hs]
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
    (hs : (22/7:ℝ)≤4*d*b^2) (hM : (3/(4*d^2))*b≤M) : closedEven d 2≤M := by
  rw [even_two d hd]
  exact (mul_le_mul_of_nonneg_left (base_upper d b hd hb hs) (by positivity)).trans hM

theorem moment_three_upper (d b M : ℝ) (hd : 0<d) (hb : 0≤b)
    (hs : (22/7:ℝ)≤4*d*b^2) (hM : (15/(8*d^3))*b≤M) : closedEven d 3≤M := by
  rw [even_three d hd]
  exact (mul_le_mul_of_nonneg_left (base_upper d b hd hb hs) (by positivity)).trans hM

theorem moment_four_upper (d b M : ℝ) (hd : 0<d) (hb : 0≤b)
    (hs : (22/7:ℝ)≤4*d*b^2) (hM : (105/(16*d^4))*b≤M) : closedEven d 4≤M := by
  rw [even_four d hd]
  exact (mul_le_mul_of_nonneg_left (base_upper d b hd hb hs) (by positivity)).trans hM


/-- The closed scalar certificate of #479; it pays its high-arc 1/50000
and still leaves at least 1/5 of normalized curvature margin. -/
theorem cell_margin (i : Fin 10) (V : ℝ) (hV : ((data i).v0:ℝ)≤V) :
    let c := data i
    closedTail c.dh c.s0+1/50000+1/5 ≤
      lowBudget V c.q c.c2 c.c4 c.c6 c.d c.s0 := by
  let c := data i
  change (c.v0:ℝ)≤V at hV
  change closedTail c.dh c.s0+1/50000+1/5 ≤ lowBudget V c.q c.c2 c.c4 c.c6 c.d c.s0
  have hc : Cert c := cert_all i
  have hv0 : 0<(c.v0:ℝ) := by exact_mod_cast hc.v0_pos
  have hv := hv0.trans_le hV
  have hd : 0<(c.d:ℝ) := by exact_mod_cast hc.d_pos
  have hdh : 0<(c.dh:ℝ) := by exact_mod_cast hc.dh_pos
  have hs0 : 0<(c.s0:ℝ) := by exact_mod_cast hc.s0_pos
  have hq : 0≤(c.q:ℝ) := by exact_mod_cast hc.q_nn
  have hc2 : 0≤(c.c2:ℝ) := by exact_mod_cast hc.c2_nn
  have hc4 : 0≤(c.c4:ℝ) := by exact_mod_cast hc.c4_nn
  have hc6 : 0≤(c.c6:ℝ) := by exact_mod_cast hc.c6_nn
  have ht0' := tail_upper (1/2) c.s0 c.x0 c.e0 c.t0 (by norm_num) hs0
    (by simpa using Rat.cast_mono (K := ℝ) hc.x0_nn) (by simpa using Rat.cast_mono (K := ℝ) hc.x0_le)
    (by simpa using Rat.cast_mono (K := ℝ) hc.e0_guard) (by simpa using Rat.cast_mono (K := ℝ) hc.t0_guard)
  have hth' := tail_upper c.dh c.s0 c.xh c.eh c.th hdh hs0
    (by simpa using Rat.cast_mono (K := ℝ) hc.xh_nn) (by simpa using Rat.cast_mono (K := ℝ) hc.xh_le)
    (by simpa using Rat.cast_mono (K := ℝ) hc.eh_guard) (by simpa using Rat.cast_mono (K := ℝ) hc.th_guard)
  have hi04' := moment_two_upper (1/2) c.b0 c.i04 (by norm_num)
    (by simpa using Rat.cast_mono (K := ℝ) hc.b0_nn) (by simpa using Rat.cast_mono (K := ℝ) hc.b0_sq)
    (by simpa using Rat.cast_mono (K := ℝ) hc.i04_guard)
  have hi06' := moment_three_upper (1/2) c.b0 c.i06 (by norm_num)
    (by simpa using Rat.cast_mono (K := ℝ) hc.b0_nn) (by simpa using Rat.cast_mono (K := ℝ) hc.b0_sq)
    (by simpa using Rat.cast_mono (K := ℝ) hc.i06_guard)
  have hid4' := moment_two_upper c.d c.bd c.id4 hd
    (by simpa using Rat.cast_mono (K := ℝ) hc.bd_nn) (by simpa using Rat.cast_mono (K := ℝ) hc.bd_sq)
    (by simpa using Rat.cast_mono (K := ℝ) hc.id4_guard)
  have hid6' := moment_three_upper c.d c.bd c.id6 hd
    (by simpa using Rat.cast_mono (K := ℝ) hc.bd_nn) (by simpa using Rat.cast_mono (K := ℝ) hc.bd_sq)
    (by simpa using Rat.cast_mono (K := ℝ) hc.id6_guard)
  have hid8' := moment_four_upper c.d c.bd c.id8 hd
    (by simpa using Rat.cast_mono (K := ℝ) hc.bd_nn) (by simpa using Rat.cast_mono (K := ℝ) hc.bd_sq)
    (by simpa using Rat.cast_mono (K := ℝ) hc.id8_guard)
  have hinv : 1/(12*V)≤1/(12*(c.v0:ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hV])
  have hVterm : (1/(12*V))*closedEven (1/2) 2≤(c.i04:ℝ)/(12*c.v0) := by
    calc
      _ ≤ (1/(12*V))*(c.i04:ℝ) :=
        mul_le_mul_of_nonneg_left hi04' (by positivity)
      _ ≤ (1/(12*(c.v0:ℝ)))*(c.i04:ℝ) :=
        mul_le_mul_of_nonneg_right hinv (by exact_mod_cast hc.i04_nn)
      _ = _ := by ring
  have hqterm := mul_le_mul_of_nonneg_left hi06' hq
  have hc2term := mul_le_mul_of_nonneg_left hid4' hc2
  have hc4term := mul_le_mul_of_nonneg_left hid6' hc4
  have hc6term := mul_le_mul_of_nonneg_left hid8' hc6
  have hm : (c.th:ℝ)+1/50000+1/5+c.t0+c.i04/(12*(c.v0:ℝ))+
    (c.q:ℝ)*c.i06+(c.c2:ℝ)*c.id4+(c.c4:ℝ)*c.id6+(c.c6:ℝ)*c.id8≤5/4 := by
    simpa using Rat.cast_mono (K := ℝ) hc.margin
  unfold lowBudget
  linarith only [hm,ht0',hth',hVterm,hqterm,hc2term,hc4term,hc6term]

theorem cell_cutoff (i : Fin 10) (V : ℝ) (hV : ((data i).v0:ℝ)≤V) :
    ((data i).s0:ℝ)≤Real.sqrt V/4 := by
  let c := data i
  change (c.v0:ℝ)≤V at hV
  change (c.s0:ℝ)≤Real.sqrt V/4
  have hc : Cert c := cert_all i
  have hs0 : 0<(c.s0:ℝ) := by exact_mod_cast hc.s0_pos
  have hcut : 16*(c.s0:ℝ)^2≤(c.v0:ℝ) := by exact_mod_cast hc.cut
  have hb : (4*(c.s0:ℝ))^2≤V := by nlinarith only [hcut,hV]
  have h := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq (show 0≤4*(c.s0:ℝ) by positivity)] at h
  linarith only [h]

end
end Swarm.BBFM7.AdaptivePolarScalar

#print axioms Swarm.BBFM7.AdaptivePolarScalar.cell_margin
#print axioms Swarm.BBFM7.AdaptivePolarScalar.cell_cutoff
