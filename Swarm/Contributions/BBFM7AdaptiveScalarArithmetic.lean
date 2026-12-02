import Swarm.Contributions.BBFM7TwoLayerPolarDamping
import Mathlib.Analysis.Real.Pi.Bounds

/-! Analytic soundness for the closed scalar ledger in #479. Use only
pi < 4, exp(x) >= 1+x, and ordinary rational comparison. The formulas
for the two Gaussian bounds are definitionally the ones in #479.
No external acceptance or supplied integral margin enters the certificate. -/
namespace Swarm.BBFM7.AdaptiveScalarGuard
noncomputable section

def evenBound (d : ℝ) : ℕ → ℝ
  | 0 => Real.sqrt (Real.pi/d)/2
  | n+1 => ((2*(n:ℝ)+1)/(2*d))*evenBound d n

def tailBound (d s : ℝ) : ℝ :=
  Real.exp (-d*s^2)*(s/(2*d)+1/(4*d^2*s))

theorem exp_neg_upper (x : ℝ) (hx : 0≤x) :
    Real.exp (-x) ≤ 1/(1+x/16)^16 := by
  have h : 1+x/16≤Real.exp (x/16) := by
    simpa only [add_comm] using Real.add_one_le_exp (x/16)
  have hp := pow_le_pow_left₀ (show 0≤1+x/16 by positivity) h 16
  have he : (Real.exp (x/16))^16 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he] at hp
  have hp0 : 0<(1+x/16)^16 := by positivity
  simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le hp0 hp

theorem tail_le (d s E T : ℝ) (hd : 0<d) (hs : 0<s)
    (hE : 1≤E*(1+d*s^2/16)^16)
    (hT : E*(s/(2*d)+1/(4*d^2*s))≤T) :
    tailBound d s ≤ T := by
  have hx : 0≤d*s^2 := mul_nonneg hd.le (sq_nonneg _)
  have he : 1/(1+d*s^2/16)^16≤E :=
    (div_le_iff₀ (by positivity)).2 hE
  have hexp : Real.exp (-d*s^2)≤E := by
    rw [neg_mul]
    exact (exp_neg_upper _ hx).trans he
  exact (mul_le_mul_of_nonneg_right hexp
    (by positivity : 0≤s/(2*d)+1/(4*d^2*s))).trans hT

theorem even_nonneg (d : ℝ) (hd : 0<d) (n : ℕ) :
    0≤evenBound d n := by
  induction n with
  | zero => exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  | succ n ih =>
    exact mul_nonneg (by positivity) ih

theorem even_zero_le (d A : ℝ) (hd : 0<d) (hA : 0≤A)
    (h : 1≤d*A^2) : evenBound d 0≤A := by
  have hs : Real.pi/d≤(2*A)^2 := by
    apply (div_le_iff₀ hd).2
    nlinarith only [h,Real.pi_lt_four]
  unfold evenBound
  calc
    _ ≤ Real.sqrt ((2*A)^2)/2 :=
      div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hs) (by norm_num)
    _ = A := by rw [Real.sqrt_sq (by positivity)]; ring

theorem even_step_le (d A B : ℝ) (n : ℕ) (hd : 0<d)
    (hA : evenBound d n≤A)
    (hB : (2*(n:ℝ)+1)*A≤B*(2*d)) :
    evenBound d (n+1)≤B := by
  rw [evenBound]
  calc
    _ ≤ ((2*(n:ℝ)+1)/(2*d))*A :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    _ = ((2*(n:ℝ)+1)*A)/(2*d) := by ring
    _ ≤ B := (div_le_iff₀ (by positivity)).2 hB

def ref4 : ℝ := 4242642/1000000
def ref6 : ℝ := 21213210/1000000

theorem ref_even4 : evenBound (1/2) 2≤ref4 := by
  have h0 : evenBound (1/2) 0≤1414214/1000000 :=
    even_zero_le _ _ (by norm_num) (by norm_num) (by norm_num)
  have h1 : evenBound (1/2) 1≤1414214/1000000 :=
    even_step_le _ _ _ 0 (by norm_num) h0 (by norm_num)
  exact even_step_le _ _ _ 1 (by norm_num) h1 (by norm_num [ref4])

theorem ref_even6 : evenBound (1/2) 3≤ref6 :=
  even_step_le _ _ _ 2 (by norm_num) ref_even4 (by norm_num [ref4,ref6])

/-- Fixed physical cell data. The variables are the same as in #507, #508,
#512 and #479: Q is the full quartic cost, i.e. twice C4 in #507. -/
structure Cell where
  n : ℝ
  D : ℝ
  vl : ℝ
  vu : ℝ
  J : ℝ
  Q : ℝ
  root : ℝ
  child : ℝ
  d : ℝ
  dh : ℝ
  q : ℝ
  c2 : ℝ
  c4 : ℝ
  c6 : ℝ
  sqrtN : ℝ
  s0 : ℝ
  ep : ℝ
  expRef : ℝ
  expHigh : ℝ
  tailRef : ℝ
  tailHigh : ℝ
  u0 : ℝ
  u1 : ℝ
  u2 : ℝ
  u3 : ℝ
  u4 : ℝ

def reserveLower (a : Cell) : ℝ :=
  ((191/96)*a.root+(22/3)*(1-2/2048)*a.child)/2

/-- Every condition is a closed rational inequality. The analytic theorem
below discharges the actual transcendental scalar comparison from them. -/
structure Accepted (a : Cell) : Prop where
  n_pos : 0<a.n
  D_nonneg : 0≤a.D
  vl_pos : 0<a.vl
  vl_le : a.vl≤a.vu
  vu_le : a.vu≤5
  J_nonneg : 0≤a.J
  Q_nonneg : 0≤a.Q
  d_pos : 0<a.d
  dh_pos : 0<a.dh
  q_nonneg : 0≤a.q
  c2_nonneg : 0≤a.c2
  c4_nonneg : 0≤a.c4
  c6_nonneg : 0≤a.c6
  sqrtN_pos : 0<a.sqrtN
  s0_pos : 0<a.s0
  ep_nonneg : 0≤a.ep
  sqrtN_sq : a.sqrtN^2≤a.n
  cutoff_sq : 16*a.s0^2≤a.vl*a.n
  damp : a.d*a.vu≤reserveLower a
  high_damp : a.dh*a.vu≤(9/10)*(a.root-2/a.n)
  coeffq : a.Q≤a.q*a.vl^2*a.n
  coeff2 : (32/31)*a.D^2≤2*a.c2*a.vl
  coeff4 : (32/31)*a.D*a.J≤6*a.c4*a.sqrtN*a.vl^2
  coeff6 : (32/31)*a.J^2≤72*a.c6*a.n*a.vl^3
  recip : 1≤a.ep*(12*(a.vl*a.n))
  exp_ref : 1≤a.expRef*(1+(1/2)*a.s0^2/16)^16
  exp_high : 1≤a.expHigh*(1+a.dh*a.s0^2/16)^16
  tail_ref : a.expRef*(a.s0/(2*(1/2))+1/(4*(1/2)^2*a.s0))≤a.tailRef
  tail_high : a.expHigh*(a.s0/(2*a.dh)+1/(4*a.dh^2*a.s0))≤a.tailHigh
  u0_nonneg : 0≤a.u0
  u0_sq : 1≤a.d*a.u0^2
  u1_step : a.u0≤a.u1*(2*a.d)
  u2_step : 3*a.u1≤a.u2*(2*a.d)
  u3_step : 5*a.u2≤a.u3*(2*a.d)
  u4_step : 7*a.u3≤a.u4*(2*a.d)
  margin : a.tailRef+a.tailHigh+1/50000+a.ep*ref4+a.q*ref6+
    a.c2*a.u2+a.c4*a.u3+a.c6*a.u4≤5/4-1/20

theorem accepted_scalar (a : Cell) (ha : Accepted a) (V : ℝ)
    (hV : a.vl*a.n≤V) :
    tailBound a.dh a.s0+1/50000 ≤
      5/4-tailBound (1/2) a.s0-(1/(12*V))*evenBound (1/2) 2-
      a.q*evenBound (1/2) 3-a.c2*evenBound a.d 2-
      a.c4*evenBound a.d 3-a.c6*evenBound a.d 4-1/20 := by
  have hV0 := mul_pos ha.vl_pos ha.n_pos
  have he0 : 1/(12*(a.vl*a.n))≤a.ep :=
    (div_le_iff₀ (by positivity)).2 ha.recip
  have he : 1/(12*V)≤a.ep :=
    (div_le_div_of_nonneg_left (by norm_num)
      (mul_pos (by norm_num) hV0)
      (mul_le_mul_of_nonneg_left hV (by norm_num))).trans he0
  have href := tail_le (1/2) a.s0 a.expRef a.tailRef
    (by norm_num) ha.s0_pos ha.exp_ref ha.tail_ref
  have hhigh := tail_le a.dh a.s0 a.expHigh a.tailHigh
    ha.dh_pos ha.s0_pos ha.exp_high ha.tail_high
  have hu0 := even_zero_le a.d a.u0 ha.d_pos ha.u0_nonneg ha.u0_sq
  have hu1 : evenBound a.d 1≤a.u1 :=
    even_step_le _ _ _ 0 ha.d_pos hu0 (by norm_num; exact ha.u1_step)
  have hu2 : evenBound a.d 2≤a.u2 :=
    even_step_le _ _ _ 1 ha.d_pos hu1 (by norm_num; exact ha.u2_step)
  have hu3 : evenBound a.d 3≤a.u3 :=
    even_step_le _ _ _ 2 ha.d_pos hu2 (by norm_num; exact ha.u3_step)
  have hu4 : evenBound a.d 4≤a.u4 :=
    even_step_le _ _ _ 3 ha.d_pos hu3 (by norm_num; exact ha.u4_step)
  have h1 := mul_le_mul he ref_even4 (even_nonneg _ (by norm_num) _) ha.ep_nonneg
  have h2 := mul_le_mul_of_nonneg_left ref_even6 ha.q_nonneg
  have h3 := mul_le_mul_of_nonneg_left hu2 ha.c2_nonneg
  have h4 := mul_le_mul_of_nonneg_left hu3 ha.c4_nonneg
  have h5 := mul_le_mul_of_nonneg_left hu4 ha.c6_nonneg
  linarith only [href,hhigh,h1,h2,h3,h4,h5,ha.margin]

end
end Swarm.BBFM7.AdaptiveScalarGuard

#print axioms Swarm.BBFM7.AdaptiveScalarGuard.accepted_scalar
