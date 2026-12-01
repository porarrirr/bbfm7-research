import Swarm.Contributions.BBFM7AdaptiveScalarCertificateSound

namespace Swarm.BBFM7.AdaptiveScalarCertificate
noncomputable section

/-- One reusable denominator-cancellation lemma. -/
private theorem div_bound (a A b B : ℝ)
    (ha : a≤A) (hA : 0≤A) (hB : 0<B) (hb : B≤b) :
    a/b≤A/B :=
  (div_le_div_of_nonneg_right ha (hB.le.trans hb)).trans
    (div_le_div_of_nonneg_left hA hB hb)

/-- Normalize the literal #512 moment and #524 deterministic coefficients.
All rational guards used below follow from cert_all, not a supplied scalar
acceptance hypothesis. The physical source transport is a separate module. -/
theorem normalized_coefficients (j : ℕ) (hj : j<10)
    (N V C Q R : ℝ)
    (hn : ((data j).n:ℝ)≤N)
    (hV : N*((data j).vl:ℝ)≤V)
    (hC0 : 0≤C) (hC : C≤N*((data j).jc:ℝ))
    (hQ : Q≤N*((data j).qc:ℝ))
    (hR : ((data j).d:ℝ)*V≤R) :
    let c := data j
    (c.v0:ℝ)≤V ∧
    Q/V^2≤(c.q:ℝ) ∧
    ((32/31:ℝ)*(c.D:ℝ)^2*N)/(2*V)≤(c.c2:ℝ) ∧
    C*((32/31:ℝ)*(c.D:ℝ)*Real.sqrt N)/(6*V^2)≤(c.c4:ℝ) ∧
    C^2*(32/31:ℝ)/(72*V^3)≤(c.c6:ℝ) ∧
    (c.d:ℝ)≤R/V := by
  let c := data j
  have H : Cert c := cert_all j hj
  have hn0 : 0<(c.n:ℝ) := by exact_mod_cast H.n_pos
  have hN : 0<N := hn0.trans_le hn
  have hl : 0<(c.vl:ℝ) := by exact_mod_cast H.vl_pos
  have hNV : 0<N*(c.vl:ℝ) := mul_pos hN hl
  have hVp := hNV.trans_le hV
  have hJ : 0≤(c.jc:ℝ) := by exact_mod_cast H.jc_nonneg
  have hQn : 0≤(c.qc:ℝ) := by exact_mod_cast H.qc_nonneg
  have hD : 0≤(c.D:ℝ) := by exact_mod_cast H.D_nonneg
  have hnr : 0<(c.nr:ℝ) := by exact_mod_cast H.nr_pos
  have hnr2 : (c.nr:ℝ)^2≤(c.n:ℝ) := by exact_mod_cast H.nr_sq
  have hsN : 0<Real.sqrt N := Real.sqrt_pos.2 hN
  have hsr : (c.nr:ℝ)≤Real.sqrt N := by
    have h := Real.sqrt_le_sqrt (hnr2.trans hn)
    simpa only [Real.sqrt_sq hnr.le] using h
  have h2 := pow_le_pow_left₀ hNV.le hV 2
  have h3 := pow_le_pow_left₀ hNV.le hV 3
  have hbase : (c.v0:ℝ)≤V := by
    have h : (c.v0:ℝ)≤(c.vl:ℝ)*(c.n:ℝ) := by exact_mod_cast H.v0_lower
    calc
      _ ≤ (c.vl:ℝ)*(c.n:ℝ) := h
      _ ≤ (c.vl:ℝ)*N := mul_le_mul_of_nonneg_left hn hl.le
      _ = N*(c.vl:ℝ) := mul_comm _ _
      _ ≤ V := hV
  refine ⟨hbase,?_,?_,?_,?_,(le_div_iff₀ hVp).2 hR⟩
  · have hg : (c.qc:ℝ)≤(c.q:ℝ)*((c.vl:ℝ)^2*(c.n:ℝ)) := by exact_mod_cast H.q_guard
    calc
      Q/V^2 ≤ (N*(c.qc:ℝ))/(N*(c.vl:ℝ))^2 :=
        div_bound _ _ _ _ hQ (mul_nonneg hN.le hQn) (by positivity) h2
      _ = (c.qc:ℝ)/((c.vl:ℝ)^2*N) := by
        field_simp [hN.ne',hl.ne']
        all_goals ring
      _ ≤ (c.qc:ℝ)/((c.vl:ℝ)^2*(c.n:ℝ)) :=
        div_le_div_of_nonneg_left hQn (by positivity) (mul_le_mul_of_nonneg_left hn (sq_nonneg _))
      _ ≤ (c.q:ℝ) := (div_le_iff₀ (by positivity)).2 hg
  · have hg : (32/31:ℝ)*(c.D:ℝ)^2≤(c.c2:ℝ)*(2*(c.vl:ℝ)) := by exact_mod_cast H.c2_guard
    calc
      ((32/31:ℝ)*(c.D:ℝ)^2*N)/(2*V) ≤
          ((32/31:ℝ)*(c.D:ℝ)^2*N)/(2*(N*(c.vl:ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hV (by norm_num))
      _ = ((32/31:ℝ)*(c.D:ℝ)^2)/(2*(c.vl:ℝ)) := by field_simp [hN.ne',hl.ne']
      _ ≤ (c.c2:ℝ) := (div_le_iff₀ (by positivity)).2 hg
  · have hg : (32/31:ℝ)*(c.D:ℝ)*(c.jc:ℝ)≤
        (c.c4:ℝ)*(6*(c.nr:ℝ)*(c.vl:ℝ)^2) := by exact_mod_cast H.c4_guard
    have hnume := mul_le_mul_of_nonneg_right hC
      (show 0≤(32/31:ℝ)*(c.D:ℝ)*Real.sqrt N by positivity)
    calc
      C*((32/31:ℝ)*(c.D:ℝ)*Real.sqrt N)/(6*V^2) ≤
          (N*(c.jc:ℝ))*((32/31:ℝ)*(c.D:ℝ)*Real.sqrt N)/(6*(N*(c.vl:ℝ))^2) :=
        div_bound _ _ _ _ hnume (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ = ((32/31:ℝ)*(c.D:ℝ)*(c.jc:ℝ))/(6*Real.sqrt N*(c.vl:ℝ)^2) := by
        have hsq := Real.sq_sqrt hN.le
        field_simp [hN.ne',hl.ne',hsN.ne']
        ring_nf
        nlinarith only [congrArg (fun x : ℝ => x*N*(c.jc:ℝ)*(c.D:ℝ)) hsq]
      _ ≤ ((32/31:ℝ)*(c.D:ℝ)*(c.jc:ℝ))/(6*(c.nr:ℝ)*(c.vl:ℝ)^2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsr (by norm_num)) (sq_nonneg _)
      _ ≤ (c.c4:ℝ) := (div_le_iff₀ (by positivity)).2 hg
  · have hg : (32/31:ℝ)*(c.jc:ℝ)^2≤(c.c6:ℝ)*(72*(c.n:ℝ)*(c.vl:ℝ)^3) :=
      by exact_mod_cast H.c6_guard
    have hc2 := pow_le_pow_left₀ hC0 hC 2
    calc
      C^2*(32/31:ℝ)/(72*V^3) ≤
          (N*(c.jc:ℝ))^2*(32/31:ℝ)/(72*(N*(c.vl:ℝ))^3) :=
        div_bound _ _ _ _ (mul_le_mul_of_nonneg_right hc2 (by norm_num))
          (by positivity) (by positivity) (mul_le_mul_of_nonneg_left h3 (by norm_num))
      _ = (32/31:ℝ)*(c.jc:ℝ)^2/(72*N*(c.vl:ℝ)^3) := by
        field_simp [hN.ne',hl.ne']
        all_goals ring
      _ ≤ (32/31:ℝ)*(c.jc:ℝ)^2/(72*(c.n:ℝ)*(c.vl:ℝ)^3) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (by positivity)
      _ ≤ (c.c6:ℝ) := (div_le_iff₀ (by positivity)).2 hg

/-- Same-cell high-arc rate, with the count correction paid on the entire
unbounded N≥n halfline. Here U is the literal m*unitVar(z). -/
theorem high_arc_rate (j : ℕ) (hj : j<10) (N V U : ℝ)
    (hn : ((data j).n:ℝ)≤N)
    (hV : V≤N*((data j).vu:ℝ))
    (hU : N*((data j).root:ℝ)≤U) :
    ((data j).dh:ℝ)*V≤(9/10:ℝ)*(U-1) := by
  let c := data j
  have H : Cert c := cert_all j hj
  have hn0 : 0<(c.n:ℝ) := by exact_mod_cast H.n_pos
  have hN := hn0.trans_le hn
  have hd : 0<(c.dh:ℝ) := by exact_mod_cast H.dh_pos
  have hg : (c.dh:ℝ)*(c.vu:ℝ)≤(9/10:ℝ)*((c.root:ℝ)-2/(c.n:ℝ)) :=
    by exact_mod_cast H.dh_guard
  have hcount : 1≤N/(c.n:ℝ) := (le_div_iff₀ hn0).2 (by simpa using hn)
  have hprod := mul_le_mul_of_nonneg_left hg hN.le
  calc
    _ ≤ (c.dh:ℝ)*(N*(c.vu:ℝ)) := mul_le_mul_of_nonneg_left hV hd.le
    _ = N*((c.dh:ℝ)*(c.vu:ℝ)) := by ring
    _ ≤ N*((9/10:ℝ)*((c.root:ℝ)-2/(c.n:ℝ))) := hprod
    _ = (9/10:ℝ)*(N*(c.root:ℝ)-2*(N/(c.n:ℝ))) := by ring
    _ ≤ _ := by linarith only [hU,hcount]

end
end Swarm.BBFM7.AdaptiveScalarCertificate

#print axioms Swarm.BBFM7.AdaptiveScalarCertificate.normalized_coefficients
#print axioms Swarm.BBFM7.AdaptiveScalarCertificate.high_arc_rate
