import Swarm.Contributions.BBFM7AdaptiveScalarSoundness

/-! Continuous transport of the checked scalar coefficients from the
actual normalized moment/variance budgets. The only inputs left are the
literal deterministic bounds targeted by #524/#525 and #521, not scalar
acceptance or a bounded effective count. -/
namespace Swarm.BBFM7.AdaptiveScalar
open BellmanExactBreakpoints
noncomputable section

theorem real_count_le (j : Fin 10) (m : ℕ) (z : ℝ)
    (hm : 2048≤m) (hN : 49≤(m:ℝ)*z)
    (hl : (left j.val:ℝ)/288≤z) :
    realCount j≤(m:ℝ)*z := by
  have hl0 : 0≤(left j.val:ℝ)/288 := by positivity
  have hm' : (2048:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hL := mul_le_mul hm' hl hl0 (Nat.cast_nonneg m : 0≤(m:ℝ))
  have hb : (baseNum j.val:ℝ) = max (49*288:ℝ) (2048*(left j.val:ℝ)) := by
    unfold baseNum
    push_cast
    norm_num
  unfold realCount count
  push_cast
  rw [hb]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<288)).2
  apply max_le
  · linarith only [hN]
  · nlinarith only [hL]

theorem real_witness_eq (j : Fin 10) :
    realWitness j = (witness j.val:ℝ)/1000 := by
  unfold realWitness normWitness
  push_cast
  rfl

theorem real_caps (j : Fin 10) :
    (realData j).root=(rlo j 1:ℝ) ∧
    (realData j).child=(rlo j 4:ℝ) ∧
    (realData j).L≤(lowerSum j:ℝ) ∧
    (upperSum j:ℝ)≤(realData j).U ∧
    (cubicSum j:ℝ)≤(realData j).J ∧
    (quarticSum j:ℝ)≤(realData j).Q4 := by
  have h := caps_checked j
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change ((data j).root:ℝ)=(rlo j 1:ℝ)
    exact_mod_cast h.root_eq
  · change ((data j).child:ℝ)=(rlo j 4:ℝ)
    exact_mod_cast h.child_eq
  · change ((data j).L:ℝ)≤(lowerSum j:ℝ)
    exact_mod_cast h.lower
  · change (upperSum j:ℝ)≤((data j).U:ℝ)
    exact_mod_cast h.upper
  · change (cubicSum j:ℝ)≤((data j).J:ℝ)
    exact_mod_cast h.cubic
  · change (quarticSum j:ℝ)≤((data j).Q4:ℝ)
    exact_mod_cast h.quartic

structure Transported (c : Cell ℝ) (D N V C Q R root : ℝ) : Prop where
  V_pos : 0<V
  V_upper : V≤5*N
  V_floor : c.v0≤V
  rate : c.d≤R/V
  high : c.dh*V≤(9/10)*(root-1)
  quartic : Q/V^2≤c.qq
  second : ((32/31:ℝ)*D^2*N)/(2*V)≤c.c2
  fourth : (C*((32/31:ℝ)*D*Real.sqrt N))/(6*V^2)≤c.c4
  sixth : (C^2*(32/31:ℝ))/(72*V^3)≤c.c6

theorem transport (j : Fin 10) (N V C Q R root : ℝ)
    (hN : realCount j≤N)
    (hL : (realData j).L*N≤V) (hU : V≤(realData j).U*N)
    (hC0 : 0≤C) (hC : C≤(realData j).J*N)
    (hQ : Q≤(realData j).Q4*N)
    (hR : N*reserveRate (realData j)≤R)
    (hr : (realData j).root*N≤root) :
    Transported (realData j) (realWitness j) N V C Q R root := by
  let c := realData j
  let n := realCount j
  let D := realWitness j
  change n≤N at hN
  change c.L*N≤V at hL
  change V≤c.U*N at hU
  change C≤c.J*N at hC
  change Q≤c.Q4*N at hQ
  change N*reserveRate c≤R at hR
  change c.root*N≤root at hr
  change Transported c D N V C Q R root
  have h : PhysicalCert c n D := physical_real j
  have hn := h.n_pos
  have hD := h.D_nonneg
  have hLp := h.L_pos
  have hJ := h.J_nonneg
  have hq := h.q_nonneg
  have h2 := h.c2_nonneg
  have h4 := h.c4_nonneg
  have h6 := h.c6_nonneg
  have hd := h.d_pos
  have hdh := h.dh_pos
  have hsn := h.sn_nonneg
  have hNp := hn.trans_le hN
  have hv := (mul_pos hLp hNp).trans_le hL
  have hV0 := h.v0_bound.trans ((mul_le_mul_of_nonneg_left hN hLp.le).trans hL)
  have hpow2 := pow_le_pow_left₀ (mul_nonneg hLp.le hNp.le) hL 2
  have hpow3 := pow_le_pow_left₀ (mul_nonneg hLp.le hNp.le) hL 3
  have hns : 1≤N/n := (le_div_iff₀ hn).2 (by simpa using hN)
  have hsN : c.sn≤Real.sqrt N := by
    have ht := Real.sqrt_le_sqrt (h.sn_sq.trans hN)
    rwa [Real.sqrt_sq hsn] at ht
  refine ⟨hv,hU.trans (mul_le_mul_of_nonneg_right h.U_cap hNp.le),hV0,?_,?_,?_,?_,?_,?_⟩
  · apply (le_div_iff₀ hv).2
    calc
      c.d*V ≤ c.d*(c.U*N) := mul_le_mul_of_nonneg_left hU hd.le
      _ = (c.d*c.U)*N := by ring
      _ ≤ reserveRate c*N := mul_le_mul_of_nonneg_right h.reserve hNp.le
      _ = N*reserveRate c := by ring
      _ ≤ R := hR
  · calc
      c.dh*V ≤ c.dh*(c.U*N) := mul_le_mul_of_nonneg_left hU hdh.le
      _ = (c.dh*c.U)*N := by ring
      _ ≤ ((9/10)*(c.root-2/n))*N := mul_le_mul_of_nonneg_right h.high hNp.le
      _ = (9/10)*(c.root*N-2*(N/n)) := by ring
      _ ≤ _ := by linarith only [hr,hns]
  · apply (div_le_iff₀ (show 0<V^2 by positivity)).2
    calc
      Q ≤ c.Q4*N := hQ
      _ ≤ (c.qq*c.L^2*n)*N := mul_le_mul_of_nonneg_right h.quartic hNp.le
      _ ≤ (c.qq*c.L^2*N)*N :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hN (by positivity)) hNp.le
      _ = c.qq*(c.L*N)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow2 hq
  · apply (div_le_iff₀ (show 0<2*V by positivity)).2
    calc
      (32/31:ℝ)*D^2*N ≤ (c.c2*2*c.L)*N :=
        mul_le_mul_of_nonneg_right h.second hNp.le
      _ = (c.c2*2)*(c.L*N) := by ring
      _ ≤ (c.c2*2)*V := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by ring
  · apply (div_le_iff₀ (show 0<6*V^2 by positivity)).2
    have hsn' : c.c4*6*c.L^2*c.sn≤c.c4*6*c.L^2*Real.sqrt N :=
      mul_le_mul_of_nonneg_left hsN (by positivity)
    have hcoef := h.fourth.trans hsn'
    calc
      C*((32/31:ℝ)*D*Real.sqrt N) ≤
          (c.J*N)*((32/31:ℝ)*D*Real.sqrt N) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
      _ = ((32/31:ℝ)*D*c.J)*(N*Real.sqrt N) := by ring
      _ ≤ (c.c4*6*c.L^2*Real.sqrt N)*(N*Real.sqrt N) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = c.c4*6*c.L^2*N*(Real.sqrt N)^2 := by ring
      _ = (c.c4*6)*(c.L*N)^2 := by rw [Real.sq_sqrt hNp.le]; ring
      _ ≤ (c.c4*6)*V^2 := mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ = _ := by ring
  · apply (div_le_iff₀ (show 0<72*V^3 by positivity)).2
    have hCsq := pow_le_pow_left₀ hC0 hC 2
    calc
      C^2*(32/31:ℝ) ≤ (c.J*N)^2*(32/31:ℝ) :=
        mul_le_mul_of_nonneg_right hCsq (by norm_num)
      _ = ((32/31:ℝ)*c.J^2)*N^2 := by ring
      _ ≤ (c.c6*72*c.L^3*n)*N^2 :=
        mul_le_mul_of_nonneg_right h.sixth (sq_nonneg N)
      _ ≤ (c.c6*72*c.L^3*N)*N^2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hN (by positivity)) (sq_nonneg N)
      _ = (c.c6*72)*(c.L*N)^3 := by ring
      _ ≤ (c.c6*72)*V^3 := mul_le_mul_of_nonneg_left hpow3 (by positivity)
      _ = _ := by ring

/-- Consume #512's normalized signed comparison using the exact same
cell. This discharges all normalized coefficient comparisons and the
scalar/cutoff obligations once the actual deterministic inputs hold. -/
theorem normalized_phase_and_scalar (j : Fin 10) (N V C Q R root : ℝ)
    (hN : realCount j≤N)
    (hL : (realData j).L*N≤V) (hU : V≤(realData j).U*N)
    (hC0 : 0≤C) (hC : C≤(realData j).J*N)
    (hQ : Q≤(realData j).Q4*N)
    (hR : N*reserveRate (realData j)≤R)
    (hr : (realData j).root*N≤root) :
    let c := realData j
    let D := realWitness j
    0<V ∧ V≤5*N ∧ 0≤c.qq ∧ 0≤c.c2 ∧ 0≤c.c4 ∧ 0≤c.c6 ∧
    0<c.d ∧ 0<c.dh ∧ 0<c.s0 ∧ c.s0≤Real.sqrt V/4 ∧
    c.dh*V≤(9/10)*(root-1) ∧
    closedTail c.dh c.s0+1/50000≤lowBudget V c.qq c.c2 c.c4 c.c6 c.d c.s0 ∧
    ∀ s : ℝ, 0≤s →
      lowComparison c.qq c.c2 c.c4 c.c6 c.d s≤
        lowComparison (Q/V^2) ((32/31:ℝ)*D^2*N/(2*V))
          (C*((32/31:ℝ)*D*Real.sqrt N)/(6*V^2))
          (C^2*(32/31:ℝ)/(72*V^3)) (R/V) s := by
  let c := realData j
  let D := realWitness j
  have h := transport j N V C Q R root hN hL hU hC0 hC hQ hR hr
  have hp := physical_real j
  have hv := h.V_pos
  have hNp := hp.n_pos.trans_le hN
  have hD := hp.D_nonneg
  have hm := cell_margin j V h.V_floor
  have hmargin : closedTail c.dh c.s0+1/50000≤lowBudget V c.qq c.c2 c.c4 c.c6 c.d c.s0 := by
    change closedTail c.dh c.s0+1/50000+1/5≤_ at hm
    linarith only [hm]
  refine ⟨hv,h.V_upper,hp.q_nonneg,hp.c2_nonneg,hp.c4_nonneg,hp.c6_nonneg,
    hp.d_pos,hp.dh_pos,hp.s0_pos,cell_cutoff j V h.V_floor,h.high,hmargin,?_⟩
  intro s hs
  exact lowComparison_mono _ _ _ _ _ _ _ _ _ _ s hs (by positivity)
    (by positivity) (by positivity) h.quartic h.second h.fourth h.sixth h.rate

end
end Swarm.BBFM7.AdaptiveScalar

#print axioms Swarm.BBFM7.AdaptiveScalar.real_count_le
#print axioms Swarm.BBFM7.AdaptiveScalar.real_caps
#print axioms Swarm.BBFM7.AdaptiveScalar.transport
#print axioms Swarm.BBFM7.AdaptiveScalar.normalized_phase_and_scalar
