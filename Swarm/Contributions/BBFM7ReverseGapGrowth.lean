import Swarm.Contributions.BBFM7ReverseBernoulli

/-!
# Reverse-Bernoulli forcing growth
The absolute-variation obstruction is discharged on any initial segment
where the forcing sequence is nonnegative and at least doubles. The
local estimates below give quantitative sufficient conditions on actual
adjacent input ratios and a Turan margin.
-/

open Polynomial Finset BinaryResearch
namespace Swarm.BBFM7.ReverseGapGrowth
open Swarm.BBFM7.ReverseBernoulli

noncomputable section
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

def localGap (p a b c : ℝ) : ℝ :=
  b - envelope p a b - envelope p b c

def penalty (n u : ℝ) : ℝ :=
  u*(1-u)^2/(2*n*(1+u)^3)

lemma penalty_bounds (n u : ℝ) (hn : 0<n) (hu : 0≤u) :
    penalty n u ≤ u/(2*n) ∧ penalty n u ≤ 1/(2*n) := by
  have hs : (1-u)^2 ≤ (1+u)^2 := by nlinarith only [hu]
  have hs' := mul_le_mul_of_nonneg_left hs hu
  have hsum : 0<1+u := by linarith
  have hd : 0<2*n*(1+u)^3 := by positivity
  have h₀ : penalty n u ≤ u/(2*n*(1+u)) := by
    unfold penalty
    calc
      _ ≤ u*(1+u)^2/(2*n*(1+u)^3) :=
        div_le_div_of_nonneg_right hs' hd.le
      _ = _ := by
        field_simp [ne_of_gt hn,ne_of_gt hsum] <;> ring
  constructor
  · apply h₀.trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg hn.le (sq_nonneg u)]
  · apply h₀.trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith

lemma envelope_scale (p u v t : ℝ) (hp : 2<p)
    (huv : 0<u+v) (ht : 0<t) :
    envelope p (t*u) (t*v) = t*envelope p u v := by
  have hsum : 0<t*u+t*v := by rw [←mul_add]; positivity
  unfold envelope
  field_simp [ne_of_gt (sub_pos.mpr hp),ne_of_gt huv,
    ne_of_gt hsum,ne_of_gt ht] <;> ring

lemma localGap_scale (n a b c : ℝ) (hn : 0<n)
    (ha : 0≤a) (hb : 0<b) (hc : 0≤c) :
    localGap (2*n+2) a b c =
      b*localGap (2*n+2) (a/b) 1 (c/b) := by
  have hu : 0≤a/b := div_nonneg ha hb.le
  have hv : 0≤c/b := div_nonneg hc hb.le
  have h1 := envelope_scale (2*n+2) (a/b) 1 b (by linarith) (by linarith) hb
  have h2 := envelope_scale (2*n+2) 1 (c/b) b (by linarith) (by linarith) hb
  have ea : b*(a/b)=a := by field_simp [ne_of_gt hb] <;> ring
  have ec : b*(c/b)=c := by field_simp [ne_of_gt hb] <;> ring
  rw [ea,mul_one] at h1
  rw [ec,mul_one] at h2
  unfold localGap
  rw [h1,h2]
  ring

lemma localGap_unit (n u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    localGap (2*n+2) u 1 v =
      (1-u*v)/((1+u)*(1+v))-penalty n u-penalty n v := by
  have h1 : envelope (2*n+2) u 1 = u/(1+u)+penalty n u := by
    unfold envelope penalty
    rw [show 2*n+2-2=2*n by ring,show u+1=1+u by ring]
    ring
  have h2 : envelope (2*n+2) 1 v = v/(1+v)+penalty n v := by
    unfold envelope penalty
    rw [show 2*n+2-2=2*n by ring]
    ring
  have he : 1-u/(1+u)-v/(1+v) =
      (1-u*v)/((1+u)*(1+v)) := by
    field_simp [show 1+u≠0 by linarith,show 1+v≠0 by linarith] <;> ring
  unfold localGap
  rw [h1,h2]
  linarith only [he]

/-- A uniform margin at a normalized triple. The constants are deliberately
loose; the result is useful when the source coefficient is in the edge
region with a strongly growing adjacent ratio. -/
theorem localGap_unit_lower (n K u v : ℝ)
    (hn : 0<n) (hK : 3≤K) (hu : 0≤u) (hv : 0≤v)
    (hu64 : u≤1/64) (hvbound : 1+v≤(33/32)*n/(K-1))
    (hmarg : 15/(16*K)≤1-u*v) :
    1/(16*n) ≤ localGap (2*n+2) u 1 v := by
  have hK1 : 0<K-1 := by linarith
  have hK0 : 0<K := by linarith
  have hden : 0<(1+u)*(1+v) := mul_pos (by linarith) (by linarith)
  have hden_le : (1+u)*(1+v)≤(17/16)*n/(K-1) := by
    have h := mul_le_mul (show 1+u≤65/64 by linarith) hvbound
      (show 0≤1+v by linarith) (by norm_num : (0:ℝ)≤65/64)
    have hN : 0≤n/(K-1) := div_nonneg hn.le hK1.le
    have hcoef : 65/64*(33/32*n/(K-1)) ≤ 17/16*n/(K-1) := by
      rw [show 65/64*(33/32*n/(K-1)) = (2145/2048)*(n/(K-1)) by ring,
        show 17/16*n/(K-1) = (17/16)*(n/(K-1)) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) hN
    exact h.trans hcoef
  have hsmall : 5/(8*(K-1))≤15/(16*K) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hK]
  have hbase : 10/(17*n)≤(1-u*v)/((1+u)*(1+v)) := by
    apply (le_div_iff₀ hden).mpr
    calc
      _ ≤ (10/(17*n))*((17/16)*n/(K-1)) :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = 5/(8*(K-1)) := by
        field_simp [ne_of_gt hn,ne_of_gt hK1] <;> ring
      _ ≤ 15/(16*K) := hsmall
      _ ≤ _ := hmarg
  have hp₁ := (penalty_bounds n u hn hu).1
  have hp₂ := (penalty_bounds n v hn hv).2
  have hpu : penalty n u≤(1/64)/(2*n) :=
    hp₁.trans (div_le_div_of_nonneg_right hu64 (by positivity))
  have he : 1/(16*n)≤10/(17*n)-(1/64)/(2*n)-1/(2*n) := by
    have h : 0≤1/n := by positivity
    rw [show 1/(16*n)=(1/16)*(1/n) by field_simp [ne_of_gt hn] <;> ring,
      show 10/(17*n)=(10/17)*(1/n) by field_simp [ne_of_gt hn] <;> ring,
      show (1/64)/(2*n)=(1/128)*(1/n) by field_simp [ne_of_gt hn] <;> ring,
      show 1/(2*n)=(1/2)*(1/n) by field_simp [ne_of_gt hn] <;> ring]
    linarith only [h]
  rw [localGap_unit n u v hu hv]
  linarith only [hbase,hpu,hp₂,he]

lemma localGap_upper (n a b c : ℝ) (hn : 0<n)
    (ha : 0≤a) (hb : 0<b) (hc : 0<c) :
    localGap (2*n+2) a b c ≤ b^2/c := by
  have h₁ : 0≤envelope (2*n+2) a b := by
    unfold envelope
    rw [show 2*n+2-2=2*n by ring]
    positivity
  have h₂ : b*c/(b+c)≤envelope (2*n+2) b c := by
    unfold envelope
    rw [show 2*n+2-2=2*n by ring]
    have h : 0≤b*c*(b-c)^2/(2*n*(b+c)^3) := by positivity
    linarith
  have hsum : 0<b+c := by positivity
  have he : b-b*c/(b+c)=b^2/(b+c) := by
    field_simp [ne_of_gt hsum] <;> ring
  calc
    _ ≤ b-b*c/(b+c) := by unfold localGap; linarith only [h₁,h₂]
    _ = _ := he
    _ ≤ b^2/c := by
      apply (div_le_div_iff₀ hsum hc).mpr
      nlinarith only [mul_nonneg (sq_nonneg b) hb.le]

/-- Reverse-Bernoulli gap growth from three adjacent input ratios. -/
theorem localGap_doubles (n K w a b c : ℝ)
    (hn : 0<n) (hK : 3≤K) (hlarge : 128*K^2≤n)
    (hw : 0≤w) (ha : 0<a) (hb : 0<b) (hc : 0≤c)
    (hu : a/b≤2*K/n) (hu64 : a/b≤1/64)
    (hv : 1+c/b≤(33/32)*n/(K-1))
    (hmarg : 15/(16*K)≤1-(a/b)*(c/b)) :
    2*localGap (2*n+2) w a b≤localGap (2*n+2) a b c := by
  have hK0 : 0≤K := by linarith
  have hu0 : 0≤a/b := by positivity
  have hv0 : 0≤c/b := by positivity
  have hlower := localGap_unit_lower n K (a/b) (c/b)
    hn hK hu0 hv0 hu64 hv hmarg
  have hupper := localGap_upper n w a b hn hw ha hb
  have hscale := localGap_scale n a b c hn ha.le hb hc
  have hsquare : (a/b)^2≤(2*K/n)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0≤2*K/n+a/b by positivity)]
  have hbudget : 2*(2*K/n)^2≤1/(16*n) := by
    rw [show 2*(2*K/n)^2=8*K^2/n^2 by ring]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hlarge hn.le]
  have he : a^2/b=b*(a/b)^2 := by
    field_simp [ne_of_gt hb] <;> ring
  calc
    _ ≤ 2*(a^2/b) := by linarith only [hupper]
    _ = b*(2*(a/b)^2) := by rw [he]; ring
    _ ≤ b*(2*(2*K/n)^2) := by
      apply mul_le_mul_of_nonneg_left _ hb.le
      linarith only [hsquare]
    _ ≤ b*(1/(16*n)) := mul_le_mul_of_nonneg_left hbudget hb.le
    _ ≤ b*localGap (2*n+2) (a/b) 1 (c/b) :=
      mul_le_mul_of_nonneg_left hlower hb.le
    _ = _ := hscale.symm

lemma localGap_zero_nonneg (n b c : ℝ) (hn : 1≤n)
    (hb : 0<b) (hc : 0≤c) (hstep : c≤n*b) :
    0≤localGap (2*n+2) 0 b c := by
  have hn0 : 0<n := by linarith
  have hv : 0≤c/b := by positivity
  have hratio : c/b≤n := (div_le_iff₀ hb).mpr hstep
  have hbase : 1/(2*n)≤1/(1+c/b) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  have hpen := (penalty_bounds n (c/b) hn0 hv).2
  rw [localGap_scale n 0 b c hn0 (by norm_num) hb hc,zero_div]
  apply mul_nonneg hb.le
  rw [localGap_unit n 0 (c/b) (by norm_num) hv]
  simp only [zero_mul,sub_zero,add_zero,zero_add,one_mul]
  have hz : penalty n 0=0 := by simp [penalty]
  rw [hz,sub_zero]
  linarith only [hbase,hpen]

lemma gap_as_local (p : ℝ) (r : ℕ→ℝ) (k : ℕ) :
    gap p r k=localGap p (back r k) (r k) (r (k+1)) := by
  cases k with
  | zero => simp [gap,envSeq,back,localGap,envelope]
  | succ k =>
    simp only [gap,envSeq,back,localGap]
    ring

lemma variation_eq_diff_of_convex (f : ℕ→ℝ) (k : ℕ)
    (h : ∀ j≤k,0≤diff (diff f) j) :
    variation f k=diff f k := by
  induction k with
  | zero =>
    unfold variation
    rw [Finset.sum_range_one,abs_of_nonneg (h 0 (by omega))]
    simp [diff,back]
  | succ k ih =>
    have hprev := ih (fun j hj => h j (by omega))
    unfold variation
    rw [Finset.sum_range_succ]
    change variation f k+|diff (diff f) (k+1)|=diff f (k+1)
    rw [hprev,abs_of_nonneg (h _ le_rfl)]
    simp only [diff,back]
    ring

/-- Exact positive-curvature certificate for the variation budget:
no summation over rational second differences is needed. -/
theorem variation_le_of_doubling (f : ℕ→ℝ) (k : ℕ)
    (h0 : 0≤f 0) (hd : ∀ j<k,2*f j≤f (j+1)) :
    variation f k≤2*f k+diff f k := by
  have hpos : ∀ j≤k,0≤f j := by
    intro j
    induction j with
    | zero => intro _; exact h0
    | succ j ih =>
      intro hj
      have h₁ := ih (by omega)
      have h₂ := hd j (by omega)
      linarith
  have hback : ∀ j≤k,0≤back f j := by
    intro j hj
    cases j with
    | zero => simp [back]
    | succ j => exact hpos j (by omega)
  have hconv : ∀ j≤k,0≤diff (diff f) j := by
    intro j hj
    cases j with
    | zero => simpa [diff,back] using h0
    | succ j =>
      have h₁ := hd j (by omega)
      have h₂ := hback j (by omega)
      change 0≤(f (j+1)-f j)-(f j-back f j)
      linarith only [h₁,h₂]
  rw [variation_eq_diff_of_convex f k hconv]
  linarith only [hpos k le_rfl]

#print axioms localGap_doubles
#print axioms variation_le_of_doubling
end
end Swarm.BBFM7.ReverseGapGrowth
