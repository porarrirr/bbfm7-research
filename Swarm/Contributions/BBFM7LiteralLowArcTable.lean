import Swarm.Contributions.BBFM7LiteralTableMoments

/-! Exact normalized signed low-arc error. The B3, B4 and lower
reference variance are the literal rational table expressions.
The actual retained product and adverse displacement remain under
the SAME joint expectation; no independent actual lags or assumed
source Fourier law. This theorem does not assert the remaining
integrated angular/deficit budget comparisons. -/

open Finset MeasureTheory Set
open scoped BigOperators Interval

namespace Swarm.BBFM7.LiteralLowArcTable

open ReferenceVariance RetainedFourier RetainedFourier.SignedError
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open OuterReferenceMoments OuterUnconditionalCurvature ActualSignedArc128
open DirectedScalarReplay LiteralRowTransport LiteralTableMoments

noncomputable section

/-- Exact lower reference variance using the ten guaranteed present
relative levels -3,...,6. This is the vl expression of the checker. -/
theorem actual_table_reference_lower (a b N0 : ℚ) (p m : ℕ) (lam u : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hau : (a:ℝ) ≤ u) (hub : u ≤ (b:ℝ))
    (hl : 0 < lam) (hp : 3 ≤ p) (hpiv : lam*(2:ℝ)^p=u)
    (_hu0 : 1/2 ≤ u) (hu1 : u ≤ 1)
    (hN0 : 128 ≤ N0) (hN : (N0:ℝ) ≤ (m:ℝ)*lam) :
    ((m:ℝ)*lam)*(VlowerTable a b N0:ℝ) ≤ lam^2*V m lam := by
  let N := (m:ℝ)*lam
  let d := Nat.log 2 m+1
  have hN0R : (128:ℝ) ≤ N0 := by exact_mod_cast hN0
  have hNpos : 0 < N := by dsimp [N]; linarith
  have hN0pos : (0:ℝ) < N0 := by linarith
  have hd : p+7 ≤ d := pivot_depth m p lam u hl (hN0R.trans hN) hpiv hu1
  let f : ℕ → ℝ := fun i =>
    lam^2*(2*(levelRow i m:ℝ)*((2:ℝ)^i)^2*
      variance (RetainedFourier.GoodPath.probability (levelTilt i (Real.exp (-lam)))))
  have hf0 (i : ℕ) : 0 ≤ f i := by
    dsimp [f]
    rw [(tilt_probability i lam).1]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (v_nonneg _ (by positivity)))
  have hterm (j : ℕ) (hj : j < 10) :
      N*(VlowerTerm a b N0 (9+j):ℝ) ≤ f (p-3+j) := by
    let i := p-3+j
    let r := row a b (9+j)
    let t := lam*(2:ℝ)^i
    have hrel : i+12-p=9+j := by dsimp [i]; omega
    have he := pivot_layer_eq lam u p i hpiv (by dsimp [i]; omega)
    rw [hrel] at he
    have hR := row_sound a b u (9+j) ha hau hub
    rw [← he] at hR
    have ht : 0 < t := by dsimp [t]; positivity
    have htl0 : 0 ≤ (r.tl:ℝ) := by
      change (0:ℝ) ≤ ((a*((2:ℚ)^(9+j)/4096):ℚ):ℝ)
      exact_mod_cast (show 0≤a*((2:ℚ)^(9+j)/4096) by positivity)
    have htu : (r.tu:ℝ) ≤ 64 := by
      change ((b*((2:ℚ)^(9+j)/4096):ℚ):ℝ) ≤ 64
      push_cast
      have hbR : (b:ℝ)≤1 := by exact_mod_cast hb
      have hpow : (2:ℝ)^(9+j)≤(2:ℝ)^18 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h := mul_le_mul_of_nonneg_right hbR (show 0≤(2:ℝ)^(9+j)/4096 by positivity)
      norm_num at hpow
      linarith only [h,hpow]
    have htuN : (r.tu:ℝ) ≤ N0 := by linarith
    have htu0 : 0 ≤ (r.tu:ℝ) := ht.le.trans hR.le_tu
    have hfac : 0 ≤ 1-(r.tu:ℝ)/(N0:ℝ) :=
      sub_nonneg.mpr ((div_le_one hN0pos).2 htuN)
    have h1 := mul_le_mul_of_nonneg_right hN (div_nonneg htu0 hN0pos.le)
    have he1 : (N0:ℝ)*((r.tu:ℝ)/(N0:ℝ))=(r.tu:ℝ) := by
      field_simp [hN0pos.ne']
    have h2 : N*(1-(r.tu:ℝ)/(N0:ℝ)) ≤ N-t := by
      dsimp [N]
      linarith only [h1,he1,hR.le_tu]
    have h3 := h2.trans (capacity_bounds m i lam hl).1
    have h4 : N*((r.tl:ℝ)*(1-(r.tu:ℝ)/(N0:ℝ))) ≤ (levelRow i m:ℝ)*t^2 := by
      have hh := mul_le_mul_of_nonneg_right hR.tl_le (mul_nonneg hNpos.le hfac)
      have hk := mul_le_mul_of_nonneg_left h3 ht.le
      nlinarith only [hh,hk]
    have hvl0 : (0:ℝ)≤r.vl := by exact_mod_cast hR.vl_nonneg
    have h5 := mul_le_mul h4 hR.vl_le hvl0 (show 0≤(levelRow i m:ℝ)*t^2 by positivity)
    unfold VlowerTerm
    change N*(down (2*r.tl*r.vl*(1-r.tu/N0)):ℝ) ≤ f i
    have hr := mul_le_mul_of_nonneg_left (rd (2*r.tl*r.vl*(1-r.tu/N0))) hNpos.le
    push_cast at hr
    dsimp [f]
    rw [(tilt_probability i lam).1]
    unfold variance v at *
    dsimp [t] at *
    nlinarith only [hr,h5]
  have hsum : N*(VlowerTable a b N0:ℝ) ≤ ∑ j ∈ range 10,f (p-3+j) := by
    unfold VlowerTable
    rw [sumQ_range,Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj => hterm j (mem_range.mp hj))
  have hsplit := split_sum f (p-3) 10
  have hcut : p-3+10=p+7 := by omega
  rw [hcut] at hsplit
  have hpos := Finset.sum_nonneg (s:=range (p-3)) (fun i _ => hf0 i)
  have hmid : (∑ j ∈ range 10,f (p-3+j)) ≤ ∑ i ∈ range (p+7),f i := by
    linarith only [hsplit,hpos]
  have hfull := sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hd)
    (fun i _ _ => hf0 i)
  have he : (∑ i ∈ range d,f i)=lam^2*V m lam := by
    rw [← refVariance_eq_V m lam]
    simp only [refVariance,Finset.mul_sum,f,d]
  exact hsum.trans (hmid.trans (hfull.trans_eq he))

def adverse (d _m : ℕ) (lam : ℝ) (l : ℕ→ℕ) : ℝ :=
  max 0 (lam*meanLoss d (Real.exp (-lam)) l-4)

def ret2 (d m : ℕ) (lam theta : ℝ) (l : ℕ→ℕ) : ℝ :=
  retained 2 (signedFactors (actualBits d m (Real.exp (-lam)) l) theta)

lemma sumI_cost (bs : List (ℝ×ℝ)) (theta : ℝ) (ht : 0≤theta) :
    sumI (signedFactors bs theta) =
      theta^3/6*bitSum (fun a => cubicCost a.1*|a.2|^3) bs := by
  induction bs with
  | nil => simp [signedFactors,sumI,bitSum]
  | cons a bs ih =>
    change variance a.1 * |1-2*a.1| * |a.2*theta| ^ 3 / 6+
      sumI (signedFactors bs theta) = _
    rw [ih,abs_mul,abs_of_nonneg ht,mul_pow]
    simp only [cubicCost]
    change _ = theta^3/6*(variance a.1 * |1-2*a.1| * |a.2| ^ 3+
      bitSum (fun a => cubicCost a.1*|a.2|^3) bs)
    have hf : (fun a : ℝ×ℝ => variance a.1*|1-2*a.1| *|a.2|^3) =
        (fun a => cubicCost a.1*|a.2|^3) := by
      funext x
      rfl
    rw [hf]
    ring

lemma sumE_cost (bs : List (ℝ×ℝ)) (theta : ℝ) :
    sumE (signedFactors bs theta) =
      theta^4/24*bitSum (fun a => fourthCost' a.1*|a.2|^4) bs := by
  induction bs with
  | nil => simp [signedFactors,sumE,bitSum]
  | cons a bs ih =>
    change fourthCost (variance a.1)*(a.2*theta)^4/24+
      sumE (signedFactors bs theta) = _
    rw [ih]
    change _ = theta^4/24*(fourthCost (variance a.1)*|a.2|^4+
      bitSum (fun a => fourthCost' a.1*|a.2|^4) bs)
    have habs : |a.2| ^ 4 = a.2 ^ 4 := by
      calc
        _ = (|a.2| ^ 2)^2 := by ring
        _ = (a.2 ^ 2)^2 := by rw [sq_abs]
        _ = _ := by ring
    rw [habs]
    ring

/-- Normalization without any stochastic comparison: s²=beta² lambda² V.
Use the real lower variance table to convert each original signed
Taylor cost into EXACTLY the powers used by the scalar certificate. -/
theorem normalized_costs (N N0 v0 beta s A3 A4 C3 C4 : ℝ)
    (hN0 : 0 < N0) (hN : N0≤N) (hv0 : 0<v0)
    (_hb : 0≤beta) (h3 : 0≤C3) (h4 : 0≤C4)
    (hC3 : C3≤N*A3) (hC4 : C4≤N*A4)
    (hs : N*v0*beta^2≤s^2) :
    C4*beta^4 ≤ A4*s^4/(N0*v0^2) ∧
    C3^2*beta^6 ≤ A3^2*s^6/(N0*v0^3) ∧
    C3*beta^4 ≤ A3*s^4/(N0*v0^2) := by
  have hNp := hN0.trans_le hN
  have hv := mul_pos hNp hv0
  have hA3 : 0≤A3 := by
    by_contra! hh
    have hh' := mul_neg_of_pos_of_neg hNp hh
    linarith only [h3,hC3,hh']
  have hA4 : 0≤A4 := by
    by_contra! hh
    have hh' := mul_neg_of_pos_of_neg hNp hh
    linarith only [h4,hC4,hh']
  have hx : beta^2 ≤ s^2/(N*v0) := by
    apply (le_div_iff₀ hv).2
    nlinarith only [hs]
  have hx2 := pow_le_pow_left₀ (sq_nonneg beta) hx 2
  have hx3 := pow_le_pow_left₀ (sq_nonneg beta) hx 3
  have hB4 : C4*beta^4 ≤ A4*s^4/(N*v0^2) := by
    have h := mul_le_mul_of_nonneg_right hC4 (by positivity : 0≤beta^4)
    have h' := mul_le_mul_of_nonneg_left hx2 (mul_nonneg hNp.le hA4)
    calc
      _ ≤ (N*A4)*beta^4 := h
      _ ≤ (N*A4)*(s^2/(N*v0))^2 := by nlinarith only [h']
      _ = _ := by field_simp [hNp.ne',hv0.ne']
  have hB3 : C3^2*beta^6 ≤ A3^2*s^6/(N*v0^3) := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h3 hC3 2) (by positivity : 0≤beta^6)
    have h' := mul_le_mul_of_nonneg_left hx3 (sq_nonneg (N*A3))
    calc
      _ ≤ (N*A3)^2*beta^6 := h
      _ ≤ (N*A3)^2*(s^2/(N*v0))^3 := by nlinarith only [h']
      _ = _ := by field_simp [hNp.ne',hv0.ne']
  have hBX : C3*beta^4 ≤ A3*s^4/(N*v0^2) := by
    have h := mul_le_mul_of_nonneg_right hC3 (by positivity : 0≤beta^4)
    have h' := mul_le_mul_of_nonneg_left hx2 (mul_nonneg hNp.le hA3)
    calc
      _ ≤ (N*A3)*beta^4 := h
      _ ≤ (N*A3)*(s^2/(N*v0))^2 := by nlinarith only [h']
      _ = _ := by field_simp [hNp.ne',hv0.ne']
  exact ⟨hB4.trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_right hN (sq_nonneg _))),
    hB3.trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_right hN (pow_nonneg hv0.le _))),
    hBX.trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_right hN (sq_nonneg _)))⟩

/-- Literal signed low-arc error controlled by the concrete row table.
The three cost coefficients match #422; no B3/B4 source bounds are
assumed. The only positive-vl premise is a checked rational guard.
The retained factor is still the actual product, not an assumed
damping envelope. -/
theorem actual_table_signed_error_count (a b N0 : ℚ) (p m : ℕ)
    (lam u theta C : ℝ) (l : ℕ→ℕ)
    (ha : 0≤a) (hb : b≤1) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ))
    (hl : 0<lam) (hp : 3≤p) (hpiv : lam*(2:ℝ)^p=u)
    (hu0 : 1/2≤u) (hu1 : u≤1)
    (hN0 : 128≤N0) (hN : (N0:ℝ)≤(m:ℝ)*lam)
    (hv0 : 0<VlowerTable a b N0) (hC : 0<C) (hCN : C≤(m:ℝ)*lam)
    (ht : 0≤theta) (ht1 : theta≤9*lam/32)
    (hcap : CapOK (Nat.log 2 m+1) m l) :
    let d := Nat.log 2 m+1
    let s := theta*Real.sqrt (V m lam)
    let v0 := (VlowerTable a b N0:ℝ)
    let A3 := (B3table a b:ℝ)
    let A4 := (B4table a b:ℝ)
    signedPathErrorS d m lam 4 theta l ≤
      ret2 d m lam theta l*
        (A4*s^4/(24*C*v0^2)+A3^2*s^6/(72*C*v0^3)+
          adverse d m lam l*A3*s^4/(6*C*v0^2)) := by
  dsimp only
  let d := Nat.log 2 m+1
  let z := Real.exp (-lam)
  let V0 := V m lam
  let s := theta*Real.sqrt V0
  let v0 := (VlowerTable a b N0:ℝ)
  let A3 := (B3table a b:ℝ)
  let A4 := (B4table a b:ℝ)
  let N := (m:ℝ)*lam
  let beta := theta/lam
  let bs := actualBits d m z l
  let fs := signedFactors bs theta
  let C3 := lam^3*sourceMoment 2 cubicCost d m z l
  let C4 := lam^4*sourceMoment 3 fourthCost' d m z l
  let X := adverse d m lam l
  let R := ret2 d m lam theta l
  have hN0R : 0<(N0:ℝ) := by exact_mod_cast (show 0<N0 by linarith)
  have hv0R : 0<v0 := by dsimp [v0]; exact_mod_cast hv0
  have hNd' : (128:ℝ)≤(m:ℝ)*lam := (show (128:ℝ)≤N0 by exact_mod_cast hN0).trans hN
  have hd := pivot_depth m p lam u hl hNd' hpiv hu1
  have hvl := actual_table_reference_lower a b N0 p m lam u ha hb hau hub hl hp hpiv hu0 hu1 hN0 hN
  have hV : 0<V0 := by
    have hpos := mul_pos (hN0R.trans_le hN) hv0R
    change N*v0≤lam^2*V0 at hvl
    by_contra! hneg
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg lam) hneg
    linarith only [hvl,hpos,hn]
  have hcost := actual_table_Taylor a b p d m lam u l ha hau hub hl hpiv hu0 hu1 hd hcap
  have hv : ∀ f ∈ fs, Valid f := fun f hf =>
    (actual_valid_signed (Nat.log 2 m) m lam theta l hl ht ht1 f hf).1
  have hraw := raw_nonneg fs hv
  have hC3non : 0≤C3 := by
    dsimp [C3,sourceMoment]
    apply mul_nonneg (pow_nonneg hl.le _)
    rw [actual_bitSum]
    apply Finset.sum_nonneg
    intro i _
    obtain ⟨h1,h2⟩ := tilt_probability i lam
    rw [h1,h2]
    have h3 : 0≤cubicCost (ReferenceVariance.p (lam*(2:ℝ)^i)) :=
      mul_nonneg (v_nonneg _ (by positivity)) (abs_nonneg _)
    have h4 : 0≤cubicCost (ReferenceVariance.p (2*(lam*(2:ℝ)^i))) :=
      mul_nonneg (v_nonneg _ (by positivity)) (abs_nonneg _)
    positivity
  have hC4non : 0≤C4 := by
    dsimp [C4,sourceMoment]
    apply mul_nonneg (pow_nonneg hl.le _)
    rw [actual_bitSum]
    apply Finset.sum_nonneg
    intro i _
    obtain ⟨h1,h2⟩ := tilt_probability i lam
    rw [h1,h2]
    have h3 : 0≤fourthCost' (ReferenceVariance.p (lam*(2:ℝ)^i)) := c4_nonneg' _
    have h4 : 0≤fourthCost' (ReferenceVariance.p (2*(lam*(2:ℝ)^i))) := c4_nonneg' _
    positivity
  have hs : N*v0*beta^2≤s^2 := by
    have hh := mul_le_mul_of_nonneg_right hvl (sq_nonneg beta)
    have he : lam^2*V0*beta^2=s^2 := by
      dsimp [beta,s]
      rw [mul_pow,Real.sq_sqrt hV.le]
      field_simp [hl.ne']
    exact hh.trans_eq he
  have hnorm := normalized_costs N C v0 beta s A3 A4 C3 C4 hC hCN hv0R
    (div_nonneg ht hl.le) hC3non hC4non hcost.1 hcost.2 hs
  have hI : sumI fs=beta^3*C3/6 := by
    dsimp [fs,C3,sourceMoment]
    rw [sumI_cost _ _ ht]
    dsimp [beta,bs]
    field_simp [hl.ne']
  have hE : sumE fs=beta^4*C4/24 := by
    dsimp [fs,C4,sourceMoment]
    rw [sumE_cost]
    dsimp [beta,bs]
    field_simp [hl.ne']
  have hR : 0≤R := retained_nonneg fs hv 2
  have hR1 : retained 1 fs≤R := retained_mono fs hv 1
  have hX : 0≤X := le_max_left _ _
  have h1 : sumE fs≤A4*s^4/(24*C*v0^2) := by
    rw [hE]
    calc
      _ = (C4*beta^4)/24 := by ring
      _ ≤ (A4*s^4/(C*v0^2))/24 := div_le_div_of_nonneg_right hnorm.1 (by norm_num)
      _ = _ := by rw [div_div, show C*v0^2*(24:ℝ)=24*C*v0^2 by ring]
  have h2 : pairI fs≤A3^2*s^6/(72*C*v0^3) := by
    have hh := pairI_le_square fs
    rw [hI] at hh
    calc
      _ ≤ (beta^3*C3/6)^2/2 := hh
      _ = (C3^2*beta^6)/72 := by ring
      _ ≤ (A3^2*s^6/(C*v0^3))/72 := div_le_div_of_nonneg_right hnorm.2.1 (by norm_num)
      _ = _ := by rw [div_div, show C*v0^3*(72:ℝ)=72*C*v0^3 by ring]
  have h3 : beta*X*sumI fs≤X*A3*s^4/(6*C*v0^2) := by
    rw [hI]
    have hh := mul_le_mul_of_nonneg_left hnorm.2.2 hX
    calc
      _ = X*(C3*beta^4)/6 := by ring
      _ ≤ X*(A3*s^4/(C*v0^2))/6 := div_le_div_of_nonneg_right hh (by norm_num)
      _ = _ := by rw [mul_div_assoc,div_div, show C*v0^2*(6:ℝ)=6*C*v0^2 by ring]; ring
  have he := mul_le_mul hR1 h1 hraw.2.1 hR
  have hp' := mul_le_mul_of_nonneg_left h2 hR
  have hi := mul_le_mul hR1 h3
    (mul_nonneg (mul_nonneg (div_nonneg ht hl.le) hX) hraw.1) hR
  change retained 1 fs*sumE fs+R*pairI fs+beta*X*(retained 1 fs*sumI fs) ≤ _
  nlinarith only [he,hp',hi]

theorem actual_table_signed_error (a b N0 : ℚ) (p m : ℕ)
    (lam u theta : ℝ) (l : ℕ→ℕ)
    (ha : 0≤a) (hb : b≤1) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ))
    (hl : 0<lam) (hp : 3≤p) (hpiv : lam*(2:ℝ)^p=u)
    (hu0 : 1/2≤u) (hu1 : u≤1)
    (hN0 : 128≤N0) (hN : (N0:ℝ)≤(m:ℝ)*lam)
    (hv0 : 0<VlowerTable a b N0)
    (ht : 0≤theta) (ht1 : theta≤9*lam/32)
    (hcap : CapOK (Nat.log 2 m+1) m l) :
    let d := Nat.log 2 m+1
    let s := theta*Real.sqrt (V m lam)
    let v0 := (VlowerTable a b N0:ℝ)
    let A3 := (B3table a b:ℝ)
    let A4 := (B4table a b:ℝ)
    signedPathErrorS d m lam 4 theta l ≤
      ret2 d m lam theta l*
        (A4*s^4/(24*(N0:ℝ)*v0^2)+A3^2*s^6/(72*(N0:ℝ)*v0^3)+
          adverse d m lam l*A3*s^4/(6*(N0:ℝ)*v0^2)) := by
  exact actual_table_signed_error_count a b N0 p m lam u theta (N0:ℝ) l
    ha hb hau hub hl hp hpiv hu0 hu1 hN0 hN hv0
    (by exact_mod_cast (show 0<N0 by linarith)) hN ht ht1 hcap

#print axioms actual_table_reference_lower
#print axioms actual_table_signed_error

end
end Swarm.BBFM7.LiteralLowArcTable
