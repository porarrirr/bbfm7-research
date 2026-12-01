import Swarm.Contributions.BBFM7AdaptiveScalarCertificateChecked
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Swarm.BBFM7.AdaptiveScalarCertificate
noncomputable section

/-- Exact #479 scalar expressions, independently compiled. -/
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

theorem exp_inv16 (x : ℝ) (hx : 0≤x) :
    Real.exp (-x)≤1/(1+x/16)^16 := by
  have hb : 1+x/16≤Real.exp (x/16) := by
    linarith only [Real.add_one_le_exp (x/16)]
  have hp : 0<1+x/16 := by linarith
  have h := pow_le_pow_left₀ hp.le hb 16
  have he : Real.exp (x/16)^16=Real.exp x := by
    calc
      _ = Real.exp ((16:ℝ)*(x/16)) := (exp_nmul (x/16) 16).symm
      _ = _ := by rw [show (16:ℝ)*(x/16)=x by ring]
  rw [he] at h
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (pow_pos hp 16) h

theorem tail_upper (d s x e T : ℝ) (hd : 0<d) (hs : 0<s)
    (hx : 0≤x) (hxb : x≤d*s^2) (he : 1≤e*(1+x/16)^16)
    (hT : e*(s/(2*d)+1/(4*d^2*s))≤T) : closedTail d s≤T := by
  have hpos : 0<(1+x/16)^16 := by positivity
  have hinv : 1/(1+x/16)^16≤e := (div_le_iff₀ hpos).2 he
  have hE : Real.exp (-d*s^2)≤e :=
    (Real.exp_le_exp.mpr (show -d*s^2≤ -x by linarith only [hxb])).trans
      ((exp_inv16 x hx).trans hinv)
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
  norm_num [closedEven]
  all_goals field_simp [hd.ne']
  all_goals ring
private theorem even_three (d : ℝ) (hd : 0<d) :
    closedEven d 3=(15/(8*d^3))*closedEven d 0 := by
  norm_num [closedEven]
  all_goals field_simp [hd.ne']
  all_goals ring
private theorem even_four (d : ℝ) (hd : 0<d) :
    closedEven d 4=(105/(16*d^4))*closedEven d 0 := by
  norm_num [closedEven]
  all_goals field_simp [hd.ne']
  all_goals ring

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

/-- Unconditional scalar acceptance for all ten existing cell indices.
The V premise is exactly the literal physical lower variance requirement,
not an acceptance bit or an integral sign premise. -/
theorem cell_margin (j : ℕ) (hj : j<10) (V : ℝ)
    (hV : ((data j).v0:ℝ)≤V) :
    let c := data j
    closedTail (c.dh:ℝ) (c.s0:ℝ)+1/50000+3/50 ≤
      lowBudget V (c.q:ℝ) (c.c2:ℝ) (c.c4:ℝ) (c.c6:ℝ) (c.d:ℝ) (c.s0:ℝ) := by
  let c := data j
  have H : Cert c := cert_all j hj
  change (c.v0:ℝ)≤V at hV
  change closedTail (c.dh:ℝ) (c.s0:ℝ)+1/50000+3/50 ≤ _
  have hv0 : 0 < (c.v0:ℝ) := by exact_mod_cast H.v0_pos
  have hv : 0<V := hv0.trans_le hV
  have hd : 0 < (c.d:ℝ) := by exact_mod_cast H.d_pos
  have hdh : 0 < (c.dh:ℝ) := by exact_mod_cast H.dh_pos
  have hs : 0 < (c.s0:ℝ) := by exact_mod_cast H.s0_pos
  have ht0 := tail_upper (1/2) (c.s0:ℝ) (c.x0:ℝ) (c.e0:ℝ) (c.t0:ℝ)
    (by norm_num) hs (by exact_mod_cast H.x0_nonneg) (by exact_mod_cast H.x0_bound)
    (by exact_mod_cast H.e0_guard) (by exact_mod_cast H.t0_guard)
  have hth := tail_upper (c.dh:ℝ) (c.s0:ℝ) (c.xh:ℝ) (c.eh:ℝ) (c.th:ℝ)
    hdh hs (by exact_mod_cast H.xh_nonneg) (by exact_mod_cast H.xh_bound)
    (by exact_mod_cast H.eh_guard) (by exact_mod_cast H.th_guard)
  have hi04 := moment_two_upper (1/2) (c.b0:ℝ) (c.i04:ℝ) (by norm_num)
    (by exact_mod_cast H.b0_nonneg) (by exact_mod_cast H.b0_sq) (by exact_mod_cast H.i04_guard)
  have hi06 := moment_three_upper (1/2) (c.b0:ℝ) (c.i06:ℝ) (by norm_num)
    (by exact_mod_cast H.b0_nonneg) (by exact_mod_cast H.b0_sq) (by exact_mod_cast H.i06_guard)
  have hid4 := moment_two_upper (c.d:ℝ) (c.bd:ℝ) (c.id4:ℝ) hd
    (by exact_mod_cast H.bd_nonneg) (by exact_mod_cast H.bd_sq) (by exact_mod_cast H.id4_guard)
  have hid6 := moment_three_upper (c.d:ℝ) (c.bd:ℝ) (c.id6:ℝ) hd
    (by exact_mod_cast H.bd_nonneg) (by exact_mod_cast H.bd_sq) (by exact_mod_cast H.id6_guard)
  have hid8 := moment_four_upper (c.d:ℝ) (c.bd:ℝ) (c.id8:ℝ) hd
    (by exact_mod_cast H.bd_nonneg) (by exact_mod_cast H.bd_sq) (by exact_mod_cast H.id8_guard)
  have hinv : 1/(12*V)≤1/(12*(c.v0:ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hV])
  have hVterm : (1/(12*V))*closedEven (1/2) 2≤(c.i04:ℝ)/(12*(c.v0:ℝ)) := by
    calc
      _ ≤ (1/(12*V))*(c.i04:ℝ) := mul_le_mul_of_nonneg_left hi04 (by positivity)
      _ ≤ (1/(12*(c.v0:ℝ)))*(c.i04:ℝ) :=
        mul_le_mul_of_nonneg_right hinv (by exact_mod_cast H.i04_nonneg)
      _ = _ := by ring
  have hq := mul_le_mul_of_nonneg_left hi06 (show 0≤(c.q:ℝ) by exact_mod_cast H.q_nonneg)
  have h2 := mul_le_mul_of_nonneg_left hid4 (show 0≤(c.c2:ℝ) by exact_mod_cast H.c2_nonneg)
  have h4 := mul_le_mul_of_nonneg_left hid6 (show 0≤(c.c4:ℝ) by exact_mod_cast H.c4_nonneg)
  have h6 := mul_le_mul_of_nonneg_left hid8 (show 0≤(c.c6:ℝ) by exact_mod_cast H.c6_nonneg)
  have hm : (c.th:ℝ)+1/50000+3/50+(c.t0:ℝ)+(c.i04:ℝ)/(12*(c.v0:ℝ))+
      (c.q:ℝ)*(c.i06:ℝ)+(c.c2:ℝ)*(c.id4:ℝ)+(c.c4:ℝ)*(c.id6:ℝ)+
      (c.c6:ℝ)*(c.id8:ℝ)≤5/4 := by exact_mod_cast H.margin
  change _ ≤ lowBudget V (c.q:ℝ) (c.c2:ℝ) (c.c4:ℝ) (c.c6:ℝ) (c.d:ℝ) (c.s0:ℝ)
  unfold lowBudget
  linarith only [hm,ht0,hth,hVterm,hq,h2,h4,h6]

theorem cell_cutoff (j : ℕ) (hj : j<10) (V : ℝ) (hV : ((data j).v0:ℝ)≤V) :
    ((data j).s0:ℝ)≤Real.sqrt V/4 := by
  let c := data j
  have H : Cert c := cert_all j hj
  have hc : 16*(c.s0:ℝ)^2≤(c.v0:ℝ) := by exact_mod_cast H.cutoff
  have hs : 0<(c.s0:ℝ) := by exact_mod_cast H.s0_pos
  have hb : (4*(c.s0:ℝ))^2≤V := by
    change (c.v0:ℝ)≤V at hV
    nlinarith only [hc,hV]
  have h := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq (show 0≤4*(c.s0:ℝ) by positivity)] at h
  change (c.s0:ℝ)≤Real.sqrt V/4
  linarith only [h]

end
end Swarm.BBFM7.AdaptiveScalarCertificate

#print axioms Swarm.BBFM7.AdaptiveScalarCertificate.cell_margin
#print axioms Swarm.BBFM7.AdaptiveScalarCertificate.cell_cutoff
