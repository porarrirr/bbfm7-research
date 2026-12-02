import BBFM.Binary.Results
import Mathlib.Analysis.Real.Sqrt

/-!
A sharp quadratic mask threshold for the unshifted negative-binomial
profile. The recurrence below is the coefficient recurrence for
(1+X)^r/(1-X^2)^(p+1), with C=2*p+1-r.
This is a recurrence-level result, not yet a transfer theorem for
arbitrary shifted profiles or for numB.
-/

namespace Swarm.BBFM7.QuadraticMask

noncomputable def capRoot (r C t : ℝ) : ℝ :=
  (r + Real.sqrt (r^2+4*t*(t+C-1)))/(2*t)

theorem capRoot_spec (r C t : ℝ) (hr : 0<r) (hC : 1<C) (ht : 0<t) :
    0<capRoot r C t ∧ t*(capRoot r C t)^2=r*capRoot r C t+t+C-1 := by
  let s := Real.sqrt (r^2+4*t*(t+C-1))
  let u := capRoot r C t
  have hc : 0<t+C-1 := by linarith
  have hd : 0≤r^2+4*t*(t+C-1) := by positivity
  have hs : s^2=r^2+4*t*(t+C-1) := Real.sq_sqrt hd
  have hu0 : 0<u := by
    dsimp [u,capRoot]
    positivity
  have hu : 2*t*u=r+s := by
    dsimp [u,capRoot,s]
    field_simp [ne_of_gt ht]
  have hsq := congrArg (fun z : ℝ => z^2) hu
  have hlin := congrArg (fun z : ℝ => 2*r*z) hu
  have hh : 4*t*(t*u^2-r*u-t-C+1)=0 := by
    nlinarith only [hs,hsq,hlin]
  have he := (mul_eq_zero.mp hh).resolve_left (ne_of_gt (show 0<4*t by positivity))
  exact ⟨hu0,by linarith only [he]⟩

theorem root_slope_pos (r C t u : ℝ) (hC : 1<C) (ht : 0<t)
    (hu : 0<u) (he : t*u^2=r*u+t+C-1) : r<t*u := by
  by_contra! h
  have hm := mul_le_mul_of_nonneg_right h hu.le
  nlinarith only [hm,he,hC,ht]

theorem quad_nonneg_iff (r C t u x : ℝ) (hC : 1<C) (ht : 0<t)
    (hu : 0<u) (hx : 0≤x) (he : t*u^2=r*u+t+C-1) :
    r*x+t+C-1≤t*x^2 ↔ u≤x := by
  have hs : 0<t*(x+u)-r := by
    nlinarith only [root_slope_pos r C t u hC ht hu he,mul_nonneg ht.le hx]
  constructor
  · intro h
    by_contra! hh
    have hm := mul_neg_of_neg_of_pos (sub_neg.mpr hh) hs
    nlinarith only [hm,h,he]
  · intro h
    have hm := mul_nonneg (sub_nonneg.mpr h) hs.le
    nlinarith only [hm,he]

theorem quad_nonpos_iff (r C t u x : ℝ) (hC : 1<C) (ht : 0<t)
    (hu : 0<u) (hx : 0≤x) (he : t*u^2=r*u+t+C-1) :
    t*x^2≤r*x+t+C-1 ↔ x≤u := by
  have hs : 0<t*(x+u)-r := by
    nlinarith only [root_slope_pos r C t u hC ht hu he,mul_nonneg ht.le hx]
  constructor
  · intro h
    by_contra! hh
    have hm := mul_pos (sub_pos.mpr hh) hs
    nlinarith only [hm,h,he]
  · intro h
    have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hs.le
    nlinarith only [hm,he]

theorem capRoot_gt_one (r C t : ℝ) (hr : 0<r) (hC : 1<C) (ht : 0<t) :
    1<capRoot r C t := by
  obtain ⟨hu,he⟩ := capRoot_spec r C t hr hC ht
  by_contra! h
  have hh := (quad_nonneg_iff r C t (capRoot r C t) 1 hC ht hu (by norm_num) he).mpr h
  norm_num at hh
  linarith

/-- The two-step barrier: the lower bound on the ratio after a cap-root
attains the cap-root at the next relevant index. -/
theorem capRoot_step (r C t : ℝ) (hr : 3≤r) (hCr : r≤C-1)
    (hCcap : C+1≤r^2) (ht : 2≤t) :
    capRoot r C (t+2)≤(r+(t+C)/capRoot r C t)/(t+1) := by
  have hr0 : 0<r := by linarith
  have hC : 1<C := by linarith
  have ht0 : 0<t := by linarith
  let u := capRoot r C t
  let v := capRoot r C 2
  let z := (r+(t+C)/u)/(t+1)
  obtain ⟨hu,heu⟩ := capRoot_spec r C t hr0 hC ht0
  obtain ⟨hv,hev⟩ := capRoot_spec r C 2 hr0 hC (by norm_num)
  change 0<u at hu
  change t*u^2=r*u+t+C-1 at heu
  change 0<v at hv
  change 2*v^2=r*v+2+C-1 at hev
  have hu1 : 1<u := capRoot_gt_one r C t hr0 hC ht0
  have hv1 : 1<v := capRoot_gt_one r C 2 hr0 hC (by norm_num)
  have hv2 : 0≤v^2-1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hv1.le) (show 0≤v+1 by linarith)]
  have hu2 : 0≤u^2-1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hu1.le) (show 0≤u+1 by linarith)]
  have huv : u≤v := by
    apply (quad_nonneg_iff r C t u v hC ht0 hu hv.le heu).mp
    nlinarith only [hev,mul_nonneg (sub_nonneg.mpr ht) hv2]
  have hvr : v≤r := by
    apply (quad_nonneg_iff r C 2 v r hC (by norm_num) hv hr0.le hev).mp
    nlinarith only [hCcap]
  have hvr2 : 0≤2*v-r := by
    have h := root_slope_pos r C 2 v hC (by norm_num) hv hev
    linarith
  have hru : (t*(u-1)-r)*(u+1)=C-1-r := by nlinarith only [heu]
  have hrv : (2*(v-1)-r)*(v+1)=C-1-r := by nlinarith only [hev]
  have hrv0 : 0≤2*(v-1)-r := by
    by_contra! h
    have hh := mul_neg_of_neg_of_pos h (show 0<v+1 by linarith)
    linarith only [hh,hrv,hCr]
  have hlag : 2*(v-1)≤t*(u-1) := by
    have hm := mul_le_mul_of_nonneg_left (show u+1≤v+1 by linarith) hrv0
    rw [hrv,← hru] at hm
    have hh := (mul_le_mul_iff_left₀ (show 0<u+1 by linarith)).mp hm
    linarith
  have hr2 : 8≤r^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0≤r+3 by linarith)]
  have hvbudget : C+1≤2*(r*v-2) := by
    nlinarith only [hev,hr2,mul_nonneg hv.le (sub_nonneg.mpr hvr),mul_nonneg hr0.le hvr2]
  have hubudget : C+1≤t*(r*u-2) := by
    nlinarith only [hvbudget,mul_le_mul_of_nonneg_left hlag hr0.le,
      mul_nonneg (sub_nonneg.mpr ht) (show 0≤r-2 by linarith)]
  have htp : 0<t+1 := by linarith
  have htc : 0<t+C := by linarith
  have hz : 0<z := by dsimp [z]; positivity
  have hz0 : (t+1)*z=r+(t+C)/u := by
    dsimp [z]
    field_simp [ne_of_gt htp]
  have hzu : (t+1)*u*z=t*u^2+1 := by
    calc
      (t+1)*u*z=((t+1)*z)*u := by ring
      _=(r+(t+C)/u)*u := by rw [hz0]
      _=r*u+t+C := by
        rw [add_mul,div_mul_cancel₀ _ (ne_of_gt hu)]
        ring
      _=t*u^2+1 := by linarith only [heu]
  have hid : ((t+2)*z^2-r*z-(t+C+1))*((t+1)*u)^2 =
      (u^2-1)*(t*r*u-2*t-C-1) := by
    calc
      _=(t+2)*((t+1)*u*z)^2-r*((t+1)*u*z)*((t+1)*u)-
          (t+C+1)*((t+1)*u)^2 := by ring
      _=(t+2)*(t*u^2+1)^2-r*(t*u^2+1)*((t+1)*u)-
          (t+C+1)*((t+1)*u)^2 := by rw [hzu]
      _=_ := by rw [show C=t*u^2-r*u-t+1 by linarith only [heu]]; ring
  have hgain : 0≤(u^2-1)*(t*r*u-2*t-C-1) := by
    apply mul_nonneg hu2
    nlinarith only [hubudget]
  have hquad : r*z+(t+2)+C-1≤(t+2)*z^2 := by
    by_contra! hh
    have hneg : (t+2)*z^2-r*z-(t+C+1)<0 := by linarith
    have hp : 0<((t+1)*u)^2 := by positivity
    have hm := mul_neg_of_neg_of_pos hneg hp
    linarith only [hm,hid,hgain]
  obtain ⟨hw,hew⟩ := capRoot_spec r C (t+2) hr0 hC (by linarith)
  exact (quad_nonneg_iff r C (t+2) (capRoot r C (t+2)) z hC (by linarith) hw hz.le hew).mp hquad

/-- A decrease propagates two indices at a time, using the exact ratio
recurrence rather than a uniform pointwise ratio bound. -/
theorem ratio_two_step (r C t a b c d : ℝ) (hr : 3≤r) (hCr : r≤C-1)
    (hcap : C+1≤r^2) (ht : 2≤t) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hab : b≤a)
    (hB : t*b=r+(t+C-1)/a)
    (hD : (t+1)*c=r+(t+C)/b)
    (hE : (t+2)*d=r+(t+C+1)/c) : d≤c := by
  have hC : 1<C := by linarith
  have hr0 : 0<r := by linarith
  have ht0 : 0<t := by linarith
  let u := capRoot r C t
  obtain ⟨hu,heu⟩ := capRoot_spec r C t hr0 hC ht0
  change 0<u at hu
  change t*u^2=r*u+t+C-1 at heu
  have hq1 : (t+C-1)/a≤(t+C-1)/b :=
    (div_le_div_iff₀ ha hb).mpr (mul_le_mul_of_nonneg_left hab (by linarith))
  have hq2 : t*b≤r+(t+C-1)/b := by linarith only [hB,hq1]
  have hq3 := mul_le_mul_of_nonneg_right hq2 hb.le
  rw [add_mul,div_mul_cancel₀ _ (ne_of_gt hb)] at hq3
  have hbu : b≤u := (quad_nonpos_iff r C t u b hC ht0 hu hb.le heu).mp (by nlinarith only [hq3])
  have hq4 : (t+C)/u≤(t+C)/b :=
    (div_le_div_iff₀ hu hb).mpr (mul_le_mul_of_nonneg_left hbu (by linarith))
  have hq5 : (r+(t+C)/u)/(t+1)≤c := by
    apply (div_le_iff₀ (show 0<t+1 by linarith)).mpr
    linarith only [hD,hq4]
  have hroot : capRoot r C (t+2)≤c :=
    (capRoot_step r C t hr hCr hcap ht).trans hq5
  obtain ⟨hw,hew⟩ := capRoot_spec r C (t+2) hr0 hC (by linarith)
  have hq6 := (quad_nonneg_iff r C (t+2) (capRoot r C (t+2)) c hC (by linarith) hw hc.le hew).mpr hroot
  have hh0 := congrArg (fun x : ℝ => x*c) hE
  have hh : (t+2)*d*c = r*c+(t+C+1) := by
    calc
      (t+2)*d*c = (r+(t+C+1)/c)*c := hh0
      _ = r*c+(t+C+1) := by
        rw [add_mul,div_mul_cancel₀ _ (ne_of_gt hc)]
  apply (mul_le_mul_iff_right₀ (show 0<(t+2)*c by positivity)).mp
  nlinarith only [hh,hq6]

theorem first_two_ratios (r C b c : ℝ) (hr : 3≤r) (hcap : C+1≤r^2)
    (hb : 0<b) (hB : 2*b=r+(C+1)/r) (hD : 3*c=r+(C+2)/b) :
    b≤r ∧ c≤b := by
  have hr0 : 0<r := by linarith
  have hh := congrArg (fun x : ℝ => x*r) hB
  rw [add_mul,div_mul_cancel₀ _ (ne_of_gt hr0)] at hh
  have he : 2*r*b=r^2+C+1 := by nlinarith only [hh]
  constructor
  · apply (mul_le_mul_iff_right₀ hr0).mp
    nlinarith only [he,hcap]
  · have hs := congrArg (fun z : ℝ => z^2) he
    have hl := congrArg (fun z : ℝ => 2*r^2*z) he
    have hident : 4*r^2*(3*b^2-r*b-C-2)=r^4-4*r^2+3*(C+1)^2 := by
      nlinarith only [hs,hl]
    have hr2 : 4≤r^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0≤r+3 by linarith)]
    have hpos : 0≤r^4-4*r^2+3*(C+1)^2 := by
      nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr2),sq_nonneg (C+1)]
    have hquad : r*b+C+2≤3*b^2 := by
      by_contra! hbad
      have hh := mul_neg_of_pos_of_neg (show 0<4*r^2 by positivity)
        (show 3*b^2-r*b-C-2<0 by linarith)
      linarith only [hh,hident,hpos]
    have hh0 := congrArg (fun x : ℝ => x*b) hD
    have hh : 3*c*b = r*b+(C+2) := by
      calc
        3*c*b = (r+(C+2)/b)*b := hh0
        _ = r*b+(C+2) := by
          rw [add_mul,div_mul_cancel₀ _ (ne_of_gt hb)]
    apply (mul_le_mul_iff_right₀ (show 0<3*b by positivity)).mp
    nlinarith only [hh,hquad]

/-- All successive ratios decrease under the quadratic threshold.
R 0 is the ratio g_1/g_0; no finite cutoff is used. -/
theorem all_ratio_decrease (R : ℕ → ℝ) (r C : ℝ)
    (hr : 3≤r) (hCr : r≤C-1) (hcap : C+1≤r^2)
    (hpos : ∀ k, 0<R k) (h0 : R 0=r)
    (hrec : ∀ k : ℕ, ((k:ℝ)+2)*R (k+1)=r+((k:ℝ)+C+1)/R k) :
    ∀ k : ℕ, R (k+1)≤R k := by
  have hB := hrec 0
  have hD := hrec 1
  norm_num at hB hD
  rw [h0] at hB
  have hb : 2*R 1=r+(C+1)/r := by simpa using hB
  have hd : 3*R 2=r+(C+2)/R 1 := by
    convert hD using 1
    ring
  have hbase := first_two_ratios r C (R 1) (R 2) hr hcap (hpos 1) hb hd
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | k
    · rw [h0]
      exact hbase.1
    rcases k with _ | j
    · exact hbase.2
    · have hprev := ih j (by omega)
      have ht : 2≤(j:ℝ)+2 := by
        have hj : 0≤(j:ℝ) := by positivity
        linarith
      have hjB0 := hrec j
      have hjB : ((j:ℝ)+2)*R (j+1)=r+((j:ℝ)+2+C-1)/R j := by
        ring_nf at hjB0 ⊢
        exact hjB0
      have hjD0 := hrec (j+1)
      have hjD : ((j:ℝ)+2+1)*R (j+2)=r+((j:ℝ)+2+C)/R (j+1) := by
        push_cast at hjD0
        ring_nf at hjD0 ⊢
        exact hjD0
      have hjE0 := hrec (j+2)
      have hjE : ((j:ℝ)+2+2)*R (j+3)=r+((j:ℝ)+2+C+1)/R (j+2) := by
        push_cast at hjE0
        ring_nf at hjE0 ⊢
        exact hjE0
      exact ratio_two_step r C ((j:ℝ)+2) (R j) (R (j+1)) (R (j+2)) (R (j+3))
        hr hCr hcap ht (hpos j) (hpos _) (hpos _) hprev hjB hjD hjE

/-- A recurrence-level coefficient theorem. In particular, if g is the
positive coefficient sequence of the unshifted profile, the quadratic
threshold gives log-concavity without any finite-index restriction. -/
theorem coefficient_lc_of_recurrence (g : ℕ → ℝ) (r C : ℝ)
    (hr : 3≤r) (hCr : r≤C-1) (hcap : C+1≤r^2)
    (hg : ∀ k, 0<g k) (hinit : g 1=r*g 0)
    (hrec : ∀ k : ℕ, ((k:ℝ)+2)*g (k+2)=r*g (k+1)+((k:ℝ)+C+1)*g k) :
    ∀ k : ℕ, g k*g (k+2)≤(g (k+1))^2 := by
  let R : ℕ → ℝ := fun k => g (k+1)/g k
  have hR : ∀ k, 0<R k := fun k => div_pos (hg _) (hg _)
  have hR0 : R 0=r := by
    change g 1/g 0=r
    exact (div_eq_iff (ne_of_gt (hg 0))).mpr hinit
  have hRrec : ∀ k : ℕ, ((k:ℝ)+2)*R (k+1)=r+((k:ℝ)+C+1)/R k := by
    intro k
    dsimp [R]
    have h := hrec k
    field_simp [ne_of_gt (hg k),ne_of_gt (hg (k+1))]
    nlinarith only [h]
  intro k
  have h := all_ratio_decrease R r C hr hCr hcap hR hR0 hRrec k
  change g (k+2)/g (k+1)≤g (k+1)/g k at h
  have hh := (div_le_div_iff₀ (hg (k+1)) (hg k)).mp h
  nlinarith only [hh]

/-- Conversely, the very first nontrivial minor forces the threshold. -/
theorem threshold_necessary (g0 g1 g2 r C : ℝ) (h0 : 0<g0)
    (hinit : g1=r*g0) (hrec : 2*g2=r*g1+(C+1)*g0)
    (hlc : g0*g2≤g1^2) : C+1≤r^2 := by
  have hprod := congrArg (fun x : ℝ => x*g0) hrec
  rw [hinit] at hprod hlc
  have h : (C+1)*g0^2≤r^2*g0^2 := by nlinarith only [hprod,hlc]
  exact (mul_le_mul_iff_left₀ (show 0<g0^2 by positivity)).mp h

#print axioms all_ratio_decrease
#print axioms coefficient_lc_of_recurrence
#print axioms threshold_necessary

end Swarm.BBFM7.QuadraticMask
