import Swarm.Contributions.BBFM7AdaptiveScalarCertificate

/-! Algebraic transport from the actual same-cell deterministic budgets and
the literal Bellman moment caps into the #479 scalar comparison. The only
inputs are precisely the physical bounds proved by the source modules. -/
namespace Swarm.BBFM7.AdaptiveScalarGuard
noncomputable section

theorem cell_count_eq (j : ℕ) (hj : j<10) :
    (cell j).n=max 49 (2048*((physicalLeft j:ℝ)/288)) := by
  interval_cases j <;> norm_num [cell,physicalLeft,max_def]

theorem physical_count_lower (j m : ℕ) (z : ℝ) (hj : j<10)
    (hm : 2048≤m) (hl : (physicalLeft j:ℝ)/288≤z)
    (hN : 49≤(m:ℝ)*z) : (cell j).n≤(m:ℝ)*z := by
  have hmR : (2048:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have h0 : 0≤(physicalLeft j:ℝ)/288 := by positivity
  rw [cell_count_eq j hj]
  exact max_le hN (mul_le_mul hmR hl h0 (Nat.cast_nonneg m))

/-- Normalized #512 payment, with the scalar constants of this very cell. -/
structure Normalized (a : Cell) (N V C Q R M : ℝ) : Prop where
  Vpos : 0<V
  Vupper : V≤5*N
  Vlower : a.vl*a.n≤V
  cutoff : a.s0≤Real.sqrt V/4
  quartic : Q/V^2≤a.q
  square : ((32/31)*a.D^2*N)/(2*V)≤a.c2
  adverse : (C*((32/31)*a.D*Real.sqrt N))/(6*V^2)≤a.c4
  cubic : C^2*(32/31)/(72*V^3)≤a.c6
  damping : a.d≤R/V
  high : a.dh*V≤(9/10)*(M-1)

theorem normalized_coefficients (a : Cell) (ha : Accepted a) (N V C Q R M : ℝ)
    (hN : a.n≤N) (hVl : a.vl*N≤V) (hVu : V≤a.vu*N)
    (hC0 : 0≤C) (hC : C≤a.J*N) (hQ : Q≤a.Q*N)
    (hR : reserveLower a*N≤R) (hroot : a.root*N≤M) :
    Normalized a N V C Q R M := by
  have hn := ha.n_pos.trans_le hN
  have hvl := ha.vl_pos
  have hV := (mul_pos hvl hn).trans_le hVl
  have hV0 := (mul_le_mul_of_nonneg_left hN hvl.le).trans hVl
  have hD := ha.D_nonneg
  have hq := ha.q_nonneg
  have hc2 := ha.c2_nonneg
  have hc4 := ha.c4_nonneg
  have hc6 := ha.c6_nonneg
  have hs0 := ha.s0_pos
  have hV2 := pow_le_pow_left₀ (mul_nonneg hvl.le hn.le) hVl 2
  have hV3 := pow_le_pow_left₀ (mul_nonneg hvl.le hn.le) hVl 3
  have hcut : a.s0≤Real.sqrt V/4 := by
    have hs : (4*a.s0)^2≤V := by nlinarith only [ha.cutoff_sq,hV0]
    have hh := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_sq (by positivity)] at hh
    linarith only [hh]
  have hq' : Q/V^2≤a.q := by
    apply (div_le_iff₀ (by positivity)).2
    calc
      Q≤a.Q*N := hQ
      _≤(a.q*a.vl^2*a.n)*N := mul_le_mul_of_nonneg_right ha.coeffq hn.le
      _≤(a.q*a.vl^2*N)*N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN (by positivity)) hn.le
      _=a.q*(a.vl*N)^2 := by ring
      _≤a.q*V^2 := mul_le_mul_of_nonneg_left hV2 hq
  have hc2' : ((32/31)*a.D^2*N)/(2*V)≤a.c2 := by
    apply (div_le_iff₀ (by positivity)).2
    calc
      _≤(2*a.c2*a.vl)*N := mul_le_mul_of_nonneg_right ha.coeff2 hn.le
      _=a.c2*(2*(a.vl*N)) := by ring
      _≤a.c2*(2*V) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVl (by norm_num)) hc2
  have hsN : a.sqrtN≤Real.sqrt N := calc
    _=Real.sqrt (a.sqrtN^2) := (Real.sqrt_sq ha.sqrtN_pos.le).symm
    _≤Real.sqrt N := Real.sqrt_le_sqrt (ha.sqrtN_sq.trans hN)
  have hss : a.sqrtN*Real.sqrt N≤N := calc
    _≤Real.sqrt N*Real.sqrt N :=
      mul_le_mul_of_nonneg_right hsN (Real.sqrt_nonneg _)
    _=N := by rw [← pow_two,Real.sq_sqrt hn.le]
  have hc4' : (C*((32/31)*a.D*Real.sqrt N))/(6*V^2)≤a.c4 := by
    apply (div_le_iff₀ (by positivity)).2
    calc
      _≤(a.J*N)*((32/31)*a.D*Real.sqrt N) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
      _=((32/31)*a.D*a.J)*(N*Real.sqrt N) := by ring
      _≤(6*a.c4*a.sqrtN*a.vl^2)*(N*Real.sqrt N) :=
        mul_le_mul_of_nonneg_right ha.coeff4 (by positivity)
      _=(6*a.c4*a.vl^2*N)*(a.sqrtN*Real.sqrt N) := by ring
      _≤(6*a.c4*a.vl^2*N)*N := mul_le_mul_of_nonneg_left hss (by positivity)
      _=a.c4*(6*(a.vl*N)^2) := by ring
      _≤a.c4*(6*V^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV2 (by norm_num)) hc4
  have hc6' : C^2*(32/31)/(72*V^3)≤a.c6 := by
    apply (div_le_iff₀ (by positivity)).2
    calc
      _≤(a.J*N)^2*(32/31) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC0 hC 2) (by norm_num)
      _=((32/31)*a.J^2)*N^2 := by ring
      _≤(72*a.c6*a.n*a.vl^3)*N^2 := mul_le_mul_of_nonneg_right ha.coeff6 (sq_nonneg _)
      _=(72*a.c6*a.vl^3*N^2)*a.n := by ring
      _≤(72*a.c6*a.vl^3*N^2)*N := mul_le_mul_of_nonneg_left hN (by positivity)
      _=a.c6*(72*(a.vl*N)^3) := by ring
      _≤a.c6*(72*V^3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV3 (by norm_num)) hc6
  have hd : a.d≤R/V := by
    apply (le_div_iff₀ hV).2
    calc
      a.d*V≤a.d*(a.vu*N) := mul_le_mul_of_nonneg_left hVu ha.d_pos.le
      _=(a.d*a.vu)*N := by ring
      _≤reserveLower a*N := mul_le_mul_of_nonneg_right ha.damp hn.le
      _≤R := hR
  have hnratio : 2≤(2/a.n)*N := calc
    _=(2/a.n)*a.n := by field_simp [ha.n_pos.ne']
    _≤_ := mul_le_mul_of_nonneg_left hN (by positivity : 0≤2/a.n)
  have hroot' : (a.root-2/a.n)*N≤M-1 := by
    rw [sub_mul]
    linarith only [hroot,hnratio]
  have hh : a.dh*V≤(9/10)*(M-1) := calc
    _≤a.dh*(a.vu*N) := mul_le_mul_of_nonneg_left hVu ha.dh_pos.le
    _=(a.dh*a.vu)*N := by ring
    _≤((9/10)*(a.root-2/a.n))*N := mul_le_mul_of_nonneg_right ha.high_damp hn.le
    _=(9/10)*((a.root-2/a.n)*N) := by ring
    _≤_ := mul_le_mul_of_nonneg_left hroot' (by norm_num)
  exact ⟨hV,hVu.trans (mul_le_mul_of_nonneg_right ha.vu_le hn.le),hV0,hcut,
    hq',hc2',hc4',hc6',hd,hh⟩

/-- This is #479 lowComparison with the fixed accepted cell parameters. -/
def lowComparison (a : Cell) (s : ℝ) : ℝ :=
  Real.exp (-s^2/2-a.q*s^4)-
    Real.exp (-a.d*s^2)*(a.c2*s^2+a.c4*s^4+a.c6*s^6)

/-- Pointwise monotonicity, from the exact normalized #512 payment to
the accepted #479 comparison. No extra approximation is introduced. -/
theorem pointwise_transport (a : Cell) (ha : Accepted a) (N V C Q R M s : ℝ)
    (h : Normalized a N V C Q R M) :
    lowComparison a s ≤
      Real.exp (-s^2/2-(Q/V^2)*s^4)-
        Real.exp (-(R/V)*s^2)*
          ((((32/31)*a.D^2*N)/(2*V))*s^2+
           ((C*((32/31)*a.D*Real.sqrt N))/(6*V^2))*s^4+
           (C^2*(32/31)/(72*V^3))*s^6) := by
  have h2 := mul_le_mul_of_nonneg_right h.square (sq_nonneg s)
  have h4 := mul_le_mul_of_nonneg_right h.adverse (show 0≤s^4 by positivity)
  have h6 := mul_le_mul_of_nonneg_right h.cubic (show 0≤s^6 by positivity)
  have hq := mul_le_mul_of_nonneg_right h.quartic (show 0≤s^4 by positivity)
  have hd := mul_le_mul_of_nonneg_right h.damping (sq_nonneg s)
  have hq' : Real.exp (-s^2/2-a.q*s^4)≤Real.exp (-s^2/2-(Q/V^2)*s^4) :=
    Real.exp_le_exp.mpr (by linarith only [hq])
  have hd' : Real.exp (-(R/V)*s^2)≤Real.exp (-a.d*s^2) :=
    Real.exp_le_exp.mpr (by rw [neg_mul,neg_mul]; linarith only [hd])
  have hp : 0≤a.c2*s^2+a.c4*s^4+a.c6*s^6 := by
    exact add_nonneg (add_nonneg (mul_nonneg ha.c2_nonneg (sq_nonneg s))
      (mul_nonneg ha.c4_nonneg (by positivity))) (mul_nonneg ha.c6_nonneg (by positivity))
  have herr := (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h2 h4) h6)
    (Real.exp_pos (-(R/V)*s^2)).le).trans (mul_le_mul_of_nonneg_right hd' hp)
  exact sub_le_sub hq' herr

end
end Swarm.BBFM7.AdaptiveScalarGuard
#print axioms Swarm.BBFM7.AdaptiveScalarGuard.normalized_coefficients
#print axioms Swarm.BBFM7.AdaptiveScalarGuard.pointwise_transport
