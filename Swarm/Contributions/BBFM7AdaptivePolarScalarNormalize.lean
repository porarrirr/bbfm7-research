import Swarm.Contributions.BBFM7AdaptivePolarScalarSound

/-! Normalize the actual physical costs, without assuming a scalar
margin or a separately chosen physical count. The only premises are
the bounds supplied by the same-cell source and reserve lemmas. -/
namespace Swarm.BBFM7.AdaptivePolarScalar
noncomputable section

structure Normalized (c : Cell) (N V J Q R rootRate : ℝ) : Prop where
  variance_pos : 0<V
  variance_upper : V≤5*N
  variance_floor : (c.v0:ℝ)≤V
  quartic : Q/V^2≤(c.q:ℝ)
  square : (32/31:ℝ)*(D c:ℝ)^2*N/(2*V)≤(c.c2:ℝ)
  mixed : J*((32/31:ℝ)*(D c:ℝ)*Real.sqrt N)/(6*V^2)≤(c.c4:ℝ)
  cubic : J^2*(32/31:ℝ)/(72*V^3)≤(c.c6:ℝ)
  damping : (c.d:ℝ)≤R/V
  middle : (c.dh:ℝ)*V≤(9/10:ℝ)*(rootRate-1)

/-- Uniform over the entire unbounded physical count halfline. -/
theorem normalized (i : Fin 10) (N V J Q R rootRate : ℝ)
    (hN : ((data i).n:ℝ)≤N)
    (hL : N*((data i).vl:ℝ)≤V)
    (hU : V≤N*((data i).vu:ℝ))
    (hJ0 : 0≤J) (hJ : J≤N*((data i).j3:ℝ))
    (hQ : Q≤N*((data i).q4:ℝ))
    (hR : N*((data i).r:ℝ)≤2*R)
    (hroot : N*((data i).root:ℝ)≤rootRate) :
    Normalized (data i) N V J Q R rootRate := by
  let c := data i
  change (c.n:ℝ)≤N at hN
  change N*(c.vl:ℝ)≤V at hL
  change V≤N*(c.vu:ℝ) at hU
  change J≤N*(c.j3:ℝ) at hJ
  change Q≤N*(c.q4:ℝ) at hQ
  change N*(c.r:ℝ)≤2*R at hR
  change N*(c.root:ℝ)≤rootRate at hroot
  change Normalized c N V J Q R rootRate
  have hc : Cert c := cert_all i
  have hn : 0<(c.n:ℝ) := by exact_mod_cast hc.n_pos
  have hNp : 0<N := hn.trans_le hN
  have hl : 0<(c.vl:ℝ) := by exact_mod_cast hc.vl_pos
  have hV : 0<V := (mul_pos hNp hl).trans_le hL
  have hD : 0≤(D c:ℝ) := by exact_mod_cast hc.D_nn
  have hq : 0≤(c.q:ℝ) := by exact_mod_cast hc.q_nn
  have h2 : 0≤(c.c2:ℝ) := by exact_mod_cast hc.c2_nn
  have h4 : 0≤(c.c4:ℝ) := by exact_mod_cast hc.c4_nn
  have h6 : 0≤(c.c6:ℝ) := by exact_mod_cast hc.c6_nn
  have hd : 0<(c.d:ℝ) := by exact_mod_cast hc.d_pos
  have hdh : 0<(c.dh:ℝ) := by exact_mod_cast hc.dh_pos
  have hVL2 : (N*(c.vl:ℝ))^2≤V^2 :=
    pow_le_pow_left₀ (mul_nonneg hNp.le hl.le) hL 2
  have hVL3 : (N*(c.vl:ℝ))^3≤V^3 :=
    pow_le_pow_left₀ (mul_nonneg hNp.le hl.le) hL 3
  refine ⟨hV, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hU.trans (by
      have h : (c.vu:ℝ)≤5 := by exact_mod_cast hc.vu_le
      simpa [mul_comm] using mul_le_mul_of_nonneg_left h hNp.le)
  · have hv0 : (c.v0:ℝ)≤(c.n:ℝ)*(c.vl:ℝ) := by exact_mod_cast hc.v0_bound
    exact hv0.trans ((mul_le_mul_of_nonneg_right hN hl.le).trans hL)
  · have hcoef : (c.q4:ℝ)≤(c.q:ℝ)*(c.vl:ℝ)^2*(c.n:ℝ) := by
      exact_mod_cast hc.q_bound
    have hcoef' := hcoef.trans (mul_le_mul_of_nonneg_left hN (by positivity :
      0≤(c.q:ℝ)*(c.vl:ℝ)^2))
    apply (div_le_iff₀ (by positivity : 0<V^2)).2
    calc
      Q ≤ N*(c.q4:ℝ) := hQ
      _ ≤ N*((c.q:ℝ)*(c.vl:ℝ)^2*N) :=
        mul_le_mul_of_nonneg_left hcoef' hNp.le
      _ = (c.q:ℝ)*(N*(c.vl:ℝ))^2 := by ring
      _ ≤ (c.q:ℝ)*V^2 := mul_le_mul_of_nonneg_left hVL2 hq
  · have hcoef : (32/31:ℝ)*(D c:ℝ)^2≤(c.c2:ℝ)*2*(c.vl:ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hc.c2_bound; push_cast at h; exact h
    apply (div_le_iff₀ (by positivity : 0<2*V)).2
    calc
      _ ≤ ((c.c2:ℝ)*2*(c.vl:ℝ))*N :=
        mul_le_mul_of_nonneg_right hcoef hNp.le
      _ = (2*(c.c2:ℝ))*(N*(c.vl:ℝ)) := by ring
      _ ≤ (2*(c.c2:ℝ))*V := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by ring
  · let T := Real.sqrt N
    have hT : 0≤T := Real.sqrt_nonneg _
    have hT2 : T^2=N := Real.sq_sqrt hNp.le
    have hns0 : 0≤(c.ns:ℝ) := by exact_mod_cast hc.ns_pos.le
    have hns2 : (c.ns:ℝ)^2≤(c.n:ℝ) := by exact_mod_cast hc.sqrt_n
    have hns : (c.ns:ℝ)≤T := by
      have h := Real.sqrt_le_sqrt (hns2.trans hN)
      rw [Real.sqrt_sq hns0] at h
      exact h
    have hcoef : (32/31:ℝ)*(D c:ℝ)*(c.j3:ℝ)≤
        (c.c4:ℝ)*6*(c.ns:ℝ)*(c.vl:ℝ)^2 := by have h := Rat.cast_le (K := ℝ).mpr hc.c4_bound; push_cast at h; exact h
    have hcoef' : (32/31:ℝ)*(D c:ℝ)*(c.j3:ℝ)≤
        (c.c4:ℝ)*6*T*(c.vl:ℝ)^2 := hcoef.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hns
        (by positivity : 0≤(c.c4:ℝ)*6)) (sq_nonneg _))
    apply (div_le_iff₀ (by positivity : 0<6*V^2)).2
    change J*((32/31:ℝ)*(D c:ℝ)*T)≤_
    calc
      _ ≤ (N*(c.j3:ℝ))*((32/31:ℝ)*(D c:ℝ)*T) :=
        mul_le_mul_of_nonneg_right hJ (by positivity)
      _ = ((32/31:ℝ)*(D c:ℝ)*(c.j3:ℝ))*(N*T) := by ring
      _ ≤ ((c.c4:ℝ)*6*T*(c.vl:ℝ)^2)*(N*T) :=
        mul_le_mul_of_nonneg_right hcoef' (mul_nonneg hNp.le hT)
      _ = (6*(c.c4:ℝ))*(N*T^2*(c.vl:ℝ)^2) := by ring
      _ = (6*(c.c4:ℝ))*(N*(c.vl:ℝ))^2 := by rw [hT2]; ring
      _ ≤ (6*(c.c4:ℝ))*V^2 := mul_le_mul_of_nonneg_left hVL2 (by positivity)
      _ = _ := by ring
  · have hJ2 : J^2≤(N*(c.j3:ℝ))^2 := pow_le_pow_left₀ hJ0 hJ 2
    have hcoef : (32/31:ℝ)*(c.j3:ℝ)^2≤
        (c.c6:ℝ)*72*(c.n:ℝ)*(c.vl:ℝ)^3 := by have h := Rat.cast_le (K := ℝ).mpr hc.c6_bound; push_cast at h; exact h
    have hcoef' : (32/31:ℝ)*(c.j3:ℝ)^2≤
        (c.c6:ℝ)*72*N*(c.vl:ℝ)^3 := hcoef.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN
        (by positivity : 0≤(c.c6:ℝ)*72)) (by positivity))
    apply (div_le_iff₀ (by positivity : 0<72*V^3)).2
    calc
      _ ≤ (N*(c.j3:ℝ))^2*(32/31:ℝ) :=
        mul_le_mul_of_nonneg_right hJ2 (by norm_num)
      _ = ((32/31:ℝ)*(c.j3:ℝ)^2)*N^2 := by ring
      _ ≤ ((c.c6:ℝ)*72*N*(c.vl:ℝ)^3)*N^2 :=
        mul_le_mul_of_nonneg_right hcoef' (sq_nonneg _)
      _ = (72*(c.c6:ℝ))*(N*(c.vl:ℝ))^3 := by ring
      _ ≤ (72*(c.c6:ℝ))*V^3 := mul_le_mul_of_nonneg_left hVL3 (by positivity)
      _ = _ := by ring
  · have hcoef : (c.d:ℝ)*(c.vu:ℝ)≤(c.r:ℝ)/2 := by exact_mod_cast hc.d_bound
    apply (le_div_iff₀ hV).2
    calc
      _ ≤ (c.d:ℝ)*(N*(c.vu:ℝ)) := mul_le_mul_of_nonneg_left hU hd.le
      _ = N*((c.d:ℝ)*(c.vu:ℝ)) := by ring
      _ ≤ N*((c.r:ℝ)/2) := mul_le_mul_of_nonneg_left hcoef hNp.le
      _ ≤ R := by linarith only [hR]
  · have hcoef : (c.dh:ℝ)*(c.vu:ℝ)≤
        (9/10:ℝ)*((c.root:ℝ)-2/(c.n:ℝ)) := by have h := Rat.cast_le (K := ℝ).mpr hc.dh_bound; push_cast at h; exact h
    have hdiv : 1≤N/(c.n:ℝ) := (le_div_iff₀ hn).2 (by simpa using hN)
    have hstep : N*((9/10:ℝ)*((c.root:ℝ)-2/(c.n:ℝ))) =
        (9/10:ℝ)*(N*(c.root:ℝ)-2*(N/(c.n:ℝ))) := by ring
    calc
      _ ≤ (c.dh:ℝ)*(N*(c.vu:ℝ)) := mul_le_mul_of_nonneg_left hU hdh.le
      _ = N*((c.dh:ℝ)*(c.vu:ℝ)) := by ring
      _ ≤ N*((9/10:ℝ)*((c.root:ℝ)-2/(c.n:ℝ))) :=
        mul_le_mul_of_nonneg_left hcoef hNp.le
      _ ≤ _ := by rw [hstep]; linarith only [hdiv,hroot]

def lowComparison (q c2 c4 c6 d s : ℝ) : ℝ :=
  Real.exp (-s^2/2-q*s^4) -
    Real.exp (-d*s^2)*(c2*s^2+c4*s^4+c6*s^6)

/-- Only the upper payment coefficients must be nonnegative. -/
theorem comparison_mono (q a b c d q' a' b' c' d' s : ℝ)
    (hq : q≤q') (ha : a≤a') (hb : b≤b') (hc : c≤c') (hd : d'≤d)
    (ha' : 0≤a') (hb' : 0≤b') (hc' : 0≤c') :
    lowComparison q' a' b' c' d' s≤lowComparison q a b c d s := by
  have hm : Real.exp (-s^2/2-q'*s^4)≤Real.exp (-s^2/2-q*s^4) :=
    Real.exp_le_exp.mpr (by linarith only [
      mul_le_mul_of_nonneg_right hq (show 0≤s^4 by positivity)])
  have hpoly : a*s^2+b*s^4+c*s^6≤a'*s^2+b'*s^4+c'*s^6 :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hb (by positivity)))
      (mul_le_mul_of_nonneg_right hc (by positivity))
  have he : Real.exp (-d*s^2)≤Real.exp (-d'*s^2) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg s)])
  have hp : Real.exp (-d*s^2)*(a*s^2+b*s^4+c*s^6)≤
      Real.exp (-d'*s^2)*(a'*s^2+b'*s^4+c'*s^6) :=
    (mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right he (by positivity))
  exact sub_le_sub hm hp

end
end Swarm.BBFM7.AdaptivePolarScalar

#print axioms Swarm.BBFM7.AdaptivePolarScalar.normalized
#print axioms Swarm.BBFM7.AdaptivePolarScalar.comparison_mono
