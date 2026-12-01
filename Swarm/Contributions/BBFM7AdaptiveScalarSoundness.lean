import Swarm.Contributions.BBFM7AdaptiveScalarChecks
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Exponential

/-! Analytic soundness of the exact Taylor-six and Gaussian guards.
The three functions below are definitionally identical to #479's
LiteralPolarIntegral.closedTail, closedEven and lowBudget.
They are isolated here so the scalar proof does not wait on the
independent integral build. -/
namespace Swarm.BBFM7.AdaptiveScalar
open Finset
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

def lowComparison (q c2 c4 c6 d s : ℝ) : ℝ :=
  Real.exp (-s^2/2-q*s^4) -
    Real.exp (-d*s^2)*(c2*s^2+c4*s^4+c6*s^6)

/-- The literal sixth Taylor polynomial in #507. No replacement
exponential approximation is needed. -/
theorem taylor6_le_exp (x : ℝ) (hx : 0≤x) : taylor6 x ≤ Real.exp x := by
  calc
    taylor6 x = ∑ i ∈ range 7, x^i/(Nat.factorial i:ℝ) := by
      norm_num [taylor6,Finset.sum_range_succ,Nat.factorial]
    _ ≤ _ := Real.sum_le_exp_of_nonneg hx 7

theorem tail_upper (d s e T : ℝ) (hd : 0<d) (hs : 0<s) (he : 0≤e)
    (hE : 1≤e*taylor6 (d*s^2))
    (hT : e*(s/(2*d)+1/(4*d^2*s))≤T) :
    closedTail d s≤T := by
  have hx : 0≤d*s^2 := mul_nonneg hd.le (sq_nonneg s)
  have hexp : Real.exp (-(d*s^2))≤e := by
    rw [Real.exp_neg,inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    exact hE.trans (mul_le_mul_of_nonneg_left (taylor6_le_exp _ hx) he)
  have hexp' : Real.exp (-d*s^2)≤e := by
    simpa only [neg_mul] using hexp
  exact (mul_le_mul_of_nonneg_right hexp' (by positivity :
    0≤s/(2*d)+1/(4*d^2*s))).trans hT

theorem base_upper (d b : ℝ) (hd : 0<d) (hb : 0≤b)
    (hs : 22/7≤4*d*b^2) : closedEven d 0≤b := by
  have hpi : Real.pi ≤ (22/7:ℝ) := by linarith only [Real.pi_lt_d4]
  have hp : Real.pi/d≤(2*b)^2 := by
    apply (div_le_iff₀ hd).2
    nlinarith only [hpi,hs]
  have hh := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_sq (show 0≤2*b by positivity)] at hh
  change Real.sqrt (Real.pi/d)/2 ≤ b
  linarith only [hh]

private theorem even_two (d : ℝ) (hd : 0<d) :
    closedEven d 2=(3/(4*d^2))*closedEven d 0 := by
  norm_num [closedEven]
  field_simp [hd.ne'] <;> ring

private theorem even_three (d : ℝ) (hd : 0<d) :
    closedEven d 3=(15/(8*d^3))*closedEven d 0 := by
  norm_num [closedEven]
  field_simp [hd.ne'] <;> ring

private theorem even_four (d : ℝ) (hd : 0<d) :
    closedEven d 4=(105/(16*d^4))*closedEven d 0 := by
  norm_num [closedEven]
  field_simp [hd.ne'] <;> ring

theorem moment_two_upper (d b M : ℝ) (hd : 0<d) (hb : 0≤b)
    (hs : 22/7≤4*d*b^2) (hM : (3/(4*d^2))*b≤M) : closedEven d 2≤M := by
  rw [even_two d hd]
  exact (mul_le_mul_of_nonneg_left (base_upper d b hd hb hs) (by positivity)).trans hM

theorem moment_three_upper (d b M : ℝ) (hd : 0<d) (hb : 0≤b)
    (hs : 22/7≤4*d*b^2) (hM : (15/(8*d^3))*b≤M) : closedEven d 3≤M := by
  rw [even_three d hd]
  exact (mul_le_mul_of_nonneg_left (base_upper d b hd hb hs) (by positivity)).trans hM

theorem moment_four_upper (d b M : ℝ) (hd : 0<d) (hb : 0≤b)
    (hs : 22/7≤4*d*b^2) (hM : (105/(16*d^4))*b≤M) : closedEven d 4≤M := by
  rw [even_four d hd]
  exact (mul_le_mul_of_nonneg_left (base_upper d b hd hb hs) (by positivity)).trans hM

/-- All ten scalar guards, for every physical variance above the
certified lower floor. There is no supplied acceptance predicate. -/
theorem cell_margin (j : Fin 10) (V : ℝ) (hV : (realData j).v0≤V) :
    let c := realData j
    closedTail c.dh c.s0+1/50000+1/5 ≤
      lowBudget V c.qq c.c2 c.c4 c.c6 c.d c.s0 := by
  let c := realData j
  change c.v0≤V at hV
  change closedTail c.dh c.s0+1/50000+1/5 ≤
    lowBudget V c.qq c.c2 c.c4 c.c6 c.d c.s0
  have hp : PhysicalCert c (realCount j) (realWitness j) := physical_real j
  have hc : ScalarCert c := scalar_real j
  have hv0 := hp.v0_pos
  have hv := hv0.trans_le hV
  have hd := hp.d_pos
  have hdh := hp.dh_pos
  have hs0 := hp.s0_pos
  have ht0 := tail_upper (1/2) c.s0 c.e0 c.t0 (by norm_num) hs0
    hc.e0_nonneg hc.e0_guard hc.t0_guard
  have hth := tail_upper c.dh c.s0 c.eh c.th hdh hs0
    hc.eh_nonneg hc.eh_guard hc.th_guard
  have hi04 := moment_two_upper (1/2) c.b0 c.i04 (by norm_num)
    hc.b0_nonneg hc.b0_sq hc.i04_guard
  have hi06 := moment_three_upper (1/2) c.b0 c.i06 (by norm_num)
    hc.b0_nonneg hc.b0_sq hc.i06_guard
  have hid4 := moment_two_upper c.d c.bd c.id4 hd
    hc.bd_nonneg hc.bd_sq hc.id4_guard
  have hid6 := moment_three_upper c.d c.bd c.id6 hd
    hc.bd_nonneg hc.bd_sq hc.id6_guard
  have hid8 := moment_four_upper c.d c.bd c.id8 hd
    hc.bd_nonneg hc.bd_sq hc.id8_guard
  have hinv : 1/(12*V)≤1/(12*c.v0) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hV])
  have hVterm : (1/(12*V))*closedEven (1/2) 2≤c.i04/(12*c.v0) := by
    calc
      _ ≤ (1/(12*V))*c.i04 := mul_le_mul_of_nonneg_left hi04 (by positivity)
      _ ≤ (1/(12*c.v0))*c.i04 := mul_le_mul_of_nonneg_right hinv hc.i04_nonneg
      _ = _ := by ring
  have hqterm := mul_le_mul_of_nonneg_left hi06 hp.q_nonneg
  have hc2term := mul_le_mul_of_nonneg_left hid4 hp.c2_nonneg
  have hc4term := mul_le_mul_of_nonneg_left hid6 hp.c4_nonneg
  have hc6term := mul_le_mul_of_nonneg_left hid8 hp.c6_nonneg
  unfold lowBudget
  linarith only [hc.margin,ht0,hth,hVterm,hqterm,hc2term,hc4term,hc6term]

theorem cell_cutoff (j : Fin 10) (V : ℝ) (hV : (realData j).v0≤V) :
    (realData j).s0≤Real.sqrt V/4 := by
  let c := realData j
  change c.v0≤V at hV
  change c.s0≤Real.sqrt V/4
  have hp : PhysicalCert c (realCount j) (realWitness j) := physical_real j
  have hs0 := hp.s0_pos
  have hb : (4*c.s0)^2≤V := by nlinarith only [hp.cutoff,hV]
  have h := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq (show 0≤4*c.s0 by positivity)] at h
  linarith only [h]

/-- The exact monotonicity needed after #512's normalization, with no
approximation of the characteristic product itself. -/
theorem lowComparison_mono (q q' c2 c2' c4 c4' c6 c6' d d' s : ℝ)
    (hs : 0≤s) (h2 : 0≤c2) (h4 : 0≤c4) (h6 : 0≤c6)
    (hq : q≤q') (h2' : c2≤c2') (h4' : c4≤c4') (h6' : c6≤c6')
    (hd : d'≤d) :
    lowComparison q' c2' c4' c6' d' s≤lowComparison q c2 c4 c6 d s := by
  have hmain : Real.exp (-s^2/2-q'*s^4)≤Real.exp (-s^2/2-q*s^4) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hq (pow_nonneg hs 4)]
  have hdec : Real.exp (-d*s^2)≤Real.exp (-d'*s^2) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg s)]
  have hp : c2*s^2+c4*s^4+c6*s^6≤c2'*s^2+c4'*s^4+c6'*s^6 :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_right h2' (sq_nonneg s))
      (mul_le_mul_of_nonneg_right h4' (pow_nonneg hs 4)))
      (mul_le_mul_of_nonneg_right h6' (pow_nonneg hs 6))
  have hp0 : 0≤c2*s^2+c4*s^4+c6*s^6 := by positivity
  exact sub_le_sub hmain (mul_le_mul hdec hp hp0 (Real.exp_pos _).le)

end
end Swarm.BBFM7.AdaptiveScalar

#print axioms Swarm.BBFM7.AdaptiveScalar.taylor6_le_exp
#print axioms Swarm.BBFM7.AdaptiveScalar.cell_margin
#print axioms Swarm.BBFM7.AdaptiveScalar.cell_cutoff
#print axioms Swarm.BBFM7.AdaptiveScalar.lowComparison_mono
