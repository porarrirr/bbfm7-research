import BBFM.Binary.Results
import Mathlib.Tactic

/-!
Finite quadratic payment for the central three-uniform transport.
All weights are explicit finite real weights. No independence of path lags
is used. The literal path, mask and certificate identification is separate.
-/

open scoped BigOperators
namespace Swarm.BBFM7.CentralMomentPayment

noncomputable def wavg {I : Type*} (s : Finset I) (w f : I → ℝ) : ℝ :=
  ∑ i ∈ s, w i * f i

lemma avg_congr {I : Type*} (s : Finset I) (w f g : I → ℝ)
    (h : ∀ i ∈ s, f i = g i) : wavg s w f = wavg s w g := by
  unfold wavg
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i hi]

lemma avg_mono {I : Type*} (s : Finset I) (w f g : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, f i ≤ g i) :
    wavg s w f ≤ wavg s w g := by
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi))

lemma avg_nonneg {I : Type*} (s : Finset I) (w f : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ wavg s w f :=
  Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hf i hi))

lemma avg_add {I : Type*} (s : Finset I) (w f g : I → ℝ) :
    wavg s w (fun i => f i + g i) = wavg s w f + wavg s w g := by
  simp only [wavg, mul_add, Finset.sum_add_distrib]

lemma avg_smul {I : Type*} (s : Finset I) (w f : I → ℝ) (c : ℝ) :
    wavg s w (fun i => c * f i) = c * wavg s w f := by
  simp only [wavg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma avg_const {I : Type*} (s : Finset I) (w : I → ℝ) (c : ℝ) :
    wavg s w (fun _ => c) = (∑ i ∈ s, w i) * c := by
  simp only [wavg, Finset.sum_mul]

lemma avg_swap {I J : Type*} (s : Finset I) (t : Finset J)
    (w : I → ℝ) (v : J → ℝ) (f : I → J → ℝ) :
    wavg s w (fun i => wavg t v (f i)) =
      wavg t v (fun j => wavg s w (fun i => f i j)) := by
  simp only [wavg, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma avg_shift_square {I : Type*} (s : Finset I) (w x : I → ℝ) (c : ℝ) :
    wavg s w (fun i => (x i + c)^2) =
      wavg s w (fun i => (x i)^2) + 2*c*wavg s w x +
      (∑ i ∈ s, w i)*c^2 := by
  calc
    _ = wavg s w (fun i => (x i)^2 + (2*c)*x i + c^2) := by
      apply avg_congr
      intro i _
      ring
    _ = _ := by rw [avg_add, avg_add, avg_smul, avg_const]

/-- Weighted square bound, valid for zero or subprobability mass. -/
theorem square_avg_le {I : Type*} (s : Finset I) (w x : I → ℝ) (A : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hA : 0 < A)
    (hm : (∑ i ∈ s, w i) ≤ A) :
    (wavg s w x)^2 ≤ A*wavg s w (fun i => (x i)^2) := by
  let S := wavg s w x
  have hn := avg_nonneg s w (fun i => (A*x i + (-S))^2) hw
    (fun i _ => sq_nonneg _)
  rw [avg_shift_square] at hn
  have hsq : wavg s w (fun i => (A*x i)^2) =
      A^2 * wavg s w (fun i => (x i)^2) := by
    rw [← avg_smul]
    apply avg_congr
    intro i _
    ring
  rw [hsq, avg_smul] at hn
  have hmass := mul_le_mul_of_nonneg_right hm (sq_nonneg S)
  have hscaled : A*S^2 ≤ A*(A*wavg s w (fun i => (x i)^2)) := by
    change 0 ≤ A^2 * wavg s w (fun i => (x i)^2) + 2*(-S)*(A*S) +
      (∑ i ∈ s, w i)*(-S)^2 at hn
    nlinarith only [hn, hmass]
  by_contra! h
  change A*wavg s w (fun i => (x i)^2) < S^2 at h
  exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left h hA)

/-- Finite Minkowski, proved directly by a quadratic identity. -/
theorem square_add_le {I : Type*} (s : Finset I) (w x y : I → ℝ) (A B : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hA : 0 < A) (hB : 0 < B)
    (hx : wavg s w (fun i => (x i)^2) ≤ A^2)
    (hy : wavg s w (fun i => (y i)^2) ≤ B^2) :
    wavg s w (fun i => (x i + y i)^2) ≤ (A+B)^2 := by
  have hp := avg_mono s w (fun i => (A*B)*(x i+y i)^2)
    (fun i => (A+B)*(B*(x i)^2+A*(y i)^2)) hw (by
      intro i _
      nlinarith only [sq_nonneg (B*x i - A*y i)])
  rw [avg_smul, avg_smul, avg_add, avg_smul, avg_smul] at hp
  have h1 := mul_le_mul_of_nonneg_left hx hB.le
  have h2 := mul_le_mul_of_nonneg_left hy hA.le
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (add_nonneg hA.le hB.le)
  have hscaled : A*B*wavg s w (fun i => (x i+y i)^2) ≤ A*B*(A+B)^2 := by
    nlinarith only [hp, h3]
  by_contra! h
  exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left h (mul_pos hA hB))

theorem square_add_const_le {I : Type*} (s : Finset I) (w x : I → ℝ)
    (A C : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hA : 0 < A) (hC : 0 ≤ C)
    (hm : (∑ i ∈ s, w i) ≤ 1)
    (hx : wavg s w (fun i => (x i)^2) ≤ A^2) :
    wavg s w (fun i => (x i+C)^2) ≤ (A+C)^2 := by
  by_cases hc : C = 0
  · simpa [hc] using hx
  · apply square_add_le s w x (fun _ => C) A C hw hA (lt_of_le_of_ne hC (Ne.symm hc)) hx
    rw [avg_const]
    nlinarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg C)]

/-- The actual mean-deficit budget in #162/#186: the deterministic fine
scale coefficients have sum at most 1/6, and all marginal lag second
moments are at most 9. No cross-scale independence is assumed. -/
theorem fine_deficit {I J : Type*} (s : Finset I) (t : Finset J)
    (w : I → ℝ) (a : J → ℝ) (lag : I → J → ℝ) (q : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ j ∈ t, 0 ≤ a j)
    (hm : (∑ i ∈ s, w i) ≤ 1)
    (ha6 : (∑ j ∈ t, a j) ≤ 1/6)
    (hq0 : 0 ≤ q) (hq : q ≤ 1/2)
    (hl : ∀ j ∈ t, wavg s w (fun i => (lag i j)^2) ≤ 9) :
    wavg s w (fun i => (wavg t a (lag i)+q)^2) ≤ 1 := by
  have hp := avg_mono s w (fun i => (wavg t a (lag i))^2)
    (fun i => (1/6:ℝ)*wavg t a (fun j => (lag i j)^2)) hw
    (fun i _ => square_avg_le t a (lag i) (1/6) ha (by norm_num) ha6)
  rw [avg_smul, avg_swap] at hp
  have h9 := avg_mono t a (fun j => wavg s w (fun i => (lag i j)^2))
    (fun _ => 9) ha hl
  rw [avg_const] at h9
  have hhalf : wavg s w (fun i => (wavg t a (lag i))^2) ≤ (1/2:ℝ)^2 := by
    linarith only [hp, h9, ha6]
  have hq2 : q^2 ≤ (1/2:ℝ)^2 := by nlinarith only
    [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 1/2+q by linarith)]
  have hc : wavg s w (fun _ => q^2) ≤ (1/2:ℝ)^2 := by
    rw [avg_const]
    nlinarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg q), hq2]
  have h := square_add_le s w (fun i => wavg t a (lag i)) (fun _ => q)
    (1/2) (1/2) hw (by norm_num) (by norm_num) hhalf hc
  norm_num at h
  exact h

/-- A finite conditional centered uniform can be replaced by its mean
in a squared error, including after conditioning on a successful label. -/
theorem centered_removal {J : Type*} (t : Finset J) (v u : J → ℝ) (x : ℝ)
    (hv : ∀ j ∈ t, 0 ≤ v j)
    (hm : (∑ j ∈ t, v j) = 1) (hmean : wavg t v u = 0) :
    x^2 ≤ wavg t v (fun j => (u j+x)^2) := by
  rw [avg_shift_square, hm, hmean]
  have h := avg_nonneg t v (fun j => (u j)^2) hv (fun j _ => sq_nonneg _)
  linarith

/-- Restrict to a good event depending only on path and label, not on the
subsequently sampled pure uniform. Its squared residual error is paid by
the full conditional fine-sum error. The bad labels may have arbitrary
nonnegative squared errors and need not admit a pure-mask decomposition. -/
theorem good_label_payment {I J K L : Type*} (s : Finset I) (t : Finset J)
    (r : Finset K) (u : Finset L)
    (w : I → ℝ) (p g full : I → J → ℝ)
    (v : I → J → K → ℝ) (a z : I → J → L → ℝ)
    (x : I → J → K → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ p i j)
    (hg : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ g i j ∧ g i j ≤ 1)
    (hf : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ full i j)
    (hv : ∀ i ∈ s, ∀ j ∈ t, ∀ k ∈ r, 0 ≤ v i j k)
    (ha : ∀ i ∈ s, ∀ j ∈ t, ∀ l ∈ u, 0 ≤ a i j l)
    (hgood : ∀ i ∈ s, ∀ j ∈ t, 0 < g i j →
      (∑ l ∈ u, a i j l) = 1 ∧ wavg u (a i j) (z i j) = 0 ∧
      full i j = wavg r (v i j) (fun k =>
        wavg u (a i j) (fun l => (z i j l+x i j k)^2))) :
    wavg s w (fun i => wavg t (p i) (fun j =>
      g i j * wavg r (v i j) (fun k => (x i j k)^2))) ≤
    wavg s w (fun i => wavg t (p i) (full i)) := by
  apply avg_mono s w _ _ hw
  intro i hi
  apply avg_mono t (p i) _ _ (hp i hi)
  intro j hj
  by_cases h : g i j = 0
  · simpa [h] using hf i hi j hj
  · obtain ⟨hm, hc, he⟩ := hgood i hi j hj
      (lt_of_le_of_ne (hg i hi j hj).1 (Ne.symm h))
    have hn := avg_nonneg r (v i j) (fun k => (x i j k)^2) (hv i hi j hj)
      (fun k _ => sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right (hg i hi j hj).2 hn
    rw [one_mul] at h1
    refine h1.trans ?_
    rw [he]
    exact avg_mono r (v i j) _ _ (hv i hi j hj) (fun k _ =>
      centered_removal u (a i j) (z i j) (x i j k) (ha i hi j hj) hm hc)

/-- Variance plus squared coarse-mode displacement, with the improved
joint lag bound from #186. The sign of the mode displacement is not assumed. -/
theorem coarse_offset_payment {I : Type*} (s : Finset I)
    (w d lag offset V : I → ℝ) (Dminus Dplus gamma Vmax : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : (∑ i ∈ s, w i) ≤ 1)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hl : ∀ i ∈ s, 0 ≤ lag i)
    (hDm : 0 ≤ Dminus) (hg : 0 ≤ gamma)
    (hlo : ∀ i ∈ s, -Dminus ≤ offset i)
    (hhi : ∀ i ∈ s, offset i ≤ lag i/2+Dplus+1/2)
    (hd2 : wavg s w (fun i => (d i)^2) ≤ 1)
    (hl2 : wavg s w (fun i => (lag i)^2) ≤ 9)
    (hV : wavg s w V ≤ Vmax) :
    wavg s w (fun i => V i+(d i+offset i-gamma)^2) ≤
      Vmax+(Dminus+gamma)^2+
        (5/2+max 0 (Dplus+1/2-gamma))^2 := by
  let U := max 0 (Dplus+1/2-gamma)
  have hU : 0 ≤ U := le_max_left _ _
  have hU' : Dplus+1/2-gamma ≤ U := le_max_right _ _
  have hp := avg_mono s w (fun i => (d i+offset i-gamma)^2)
    (fun i => (Dminus+gamma)^2+(d i+lag i/2+U)^2) hw (by
      intro i hi
      by_cases h : 0 ≤ d i+offset i-gamma
      · have hbound : d i+offset i-gamma ≤ d i+lag i/2+U := by
          linarith only [hhi i hi, hU']
        have hsum : 0 ≤ d i+lag i/2+U+(d i+offset i-gamma) := by
          linarith only [hd i hi, hl i hi, hU, h]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hbound) hsum,
          sq_nonneg (Dminus+gamma)]
      · have hbound : -(d i+offset i-gamma) ≤ Dminus+gamma := by
          linarith only [hd i hi, hlo i hi]
        have hsum : 0 ≤ Dminus+gamma-(d i+offset i-gamma) := by
          linarith only [hDm, hg, h]
        nlinarith only [mul_nonneg
          (show 0 ≤ Dminus+gamma+(d i+offset i-gamma) by linarith only [hbound]) hsum,
          sq_nonneg (d i+lag i/2+U)])
  rw [avg_add, avg_const] at hp
  have hc := mul_le_mul_of_nonneg_right hm (sq_nonneg (Dminus+gamma))
  have hlhalf : wavg s w (fun i => (lag i/2)^2) ≤ (3/2:ℝ)^2 := by
    have he : wavg s w (fun i => (lag i/2)^2) =
        (1/4:ℝ)*wavg s w (fun i => (lag i)^2) := by
      rw [← avg_smul]
      apply avg_congr
      intro i _
      ring
    rw [he]
    linarith only [hl2]
  have hbase := square_add_le s w d (fun i => lag i/2) 1 (3/2) hw
    (by norm_num) (by norm_num) (by simpa using hd2) hlhalf
  have hbase' : wavg s w (fun i => (d i+lag i/2)^2) ≤ (5/2:ℝ)^2 := by
    convert hbase using 1 <;> norm_num
  have hlast := square_add_const_le s w (fun i => d i+lag i/2) (5/2) U hw
    (by norm_num) hU hm hbase'
  rw [avg_add]
  change wavg s w V + wavg s w (fun i => (d i+offset i-gamma)^2) ≤
    Vmax+(Dminus+gamma)^2+(5/2+U)^2
  linarith only [hV, hp, hc, hlast]

/-- The exact certificate slack improvement is seven, not just a
heuristic improvement of a square root. -/
theorem nine_units_slack (U Sold Snew A B h R : ℝ)
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 ≤ h)
    (hgap : Snew + 2+(7/2+U)^2 ≤ Sold + 1+(5/2+U)^2)
    (ha : A^2 = Sold) (hb : B^2 = Snew)
    (hc : (A+h+1/2)^2 ≤ R-2) :
    (B+h+1/2)^2 ≤ R-9 := by
  have h7 : Snew+7 ≤ Sold := by nlinarith only [hgap, hU]
  have hab : B ≤ A := by
    by_contra! hbad
    have hp := mul_pos (sub_pos.mpr hbad) (show 0 < B+A by linarith)
    nlinarith only [hp, ha, hb, h7]
  have hp := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 2*h+1 by linarith)
  nlinarith only [hp, ha, hb, h7, hc]

/-- A gap of nine in the transported quadratic moment, together with the
actual small bad-path charge, gives strictly more than eight times B. -/
theorem strict_curvature_budget (B R good moment loss delta : ℝ)
    (hB : 0 < B) (hR : 0 ≤ R)
    (hmiss : R*(1-good) < 1/2) (hloss : loss < B/2)
    (hmom : moment ≤ R-9)
    (hdelta : B*(R*good-moment)-loss ≤ delta) :
    8*B < delta := by
  have hp := mul_lt_mul_of_pos_left hmiss hB
  have hm := mul_le_mul_of_nonneg_left hmom hB.le
  -- The nonnegative radius is used explicitly in the scalar budget.
  have hz := mul_nonneg hR hB.le
  nlinarith only [hp, hm, hloss, hdelta, hz]

/-- Concrete bad-event budgets from #162, with the strict inequalities
needed by the previous theorem. -/
theorem outer_loss_budget (B R good loss : ℝ)
    (hB : (2:ℝ)^(-38:ℤ) ≤ B) (hR0 : 0 ≤ R) (hR : R < 10^9)
    (hg : 1-10^(-13:ℤ) ≤ good) (hl : loss < 10^(-12:ℤ)) :
    R*(1-good) < 1/2 ∧ loss < B/2 := by
  norm_num at hB hg hl
  constructor
  · have h := mul_le_mul_of_nonneg_left (show 1-good ≤ 1/10000000000000 by linarith) hR0
    linarith
  · linarith

theorem inner_loss_budget (B R good loss : ℝ)
    (hB : (2:ℝ)^(-44:ℤ) ≤ B) (hR0 : 0 ≤ R) (hR : R < 10^9)
    (hg : 1-10^(-15:ℤ) ≤ good) (hl : loss < 10^(-14:ℤ)) :
    R*(1-good) < 1/2 ∧ loss < B/2 := by
  norm_num at hB hg hl
  constructor
  · have h := mul_le_mul_of_nonneg_left (show 1-good ≤ 1/1000000000000000 by linarith) hR0
    linarith
  · linarith

/-- Exact final relative Turan budget, on the actual normalized tilted
triple. The coefficient bound is expressed without division by W. -/
theorem central_turan (a b c W m : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hW : 0 < W)
    (hm : 256*W ≤ m) (hdens : W*b ≤ 3)
    (hcurv : (8:ℝ)/2^44 < W^3*(2*b-a-c)) :
    0 < b ∧ b^2 < (2:ℝ)^28*m^2*(b^2-a*c) := by
  let d := 2*b-a-c
  have hd : 0 < d := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hW.le 3) h
    change (8:ℝ)/2^44 < W^3*d at hcurv
    linarith
  have hb : 0 < b := by dsimp [d] at hd; linarith
  have hAM : 2*b*d ≤ 4*(b^2-a*c) := by
    dsimp [d]
    nlinarith only [sq_nonneg (a-c), mul_nonneg (show 0 ≤ 2*b-a-c from hd.le)
      (add_nonneg ha hc)]
  have hm0 : 0 < m := by linarith
  have hmsq : (256*W)^2 ≤ m^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m+256*W by linarith)]
  let N : ℝ := (2:ℝ)^28*m^2
  have hN : 0 < N := by dsimp [N]; positivity
  have hs := mul_lt_mul_of_pos_left hcurv hN
  have hlow : 8*W^2 ≤ N*((8:ℝ)/2^44) := by
    dsimp [N]
    norm_num at *
    linarith only [hmsq]
  have htop := mul_le_mul_of_nonneg_right hdens (sq_nonneg W)
  have hscaled : W^3*(2*b) < W^3*(N*d) := by
    change N*((8:ℝ)/2^44) < N*(W^3*d) at hs
    nlinarith only [hs, hlow, htop, sq_nonneg W]
  have hrel : 2*b < N*d := by
    by_contra! h
    exact (not_le_of_gt hscaled) (mul_le_mul_of_nonneg_left h (pow_nonneg hW.le 3))
  have h1 := mul_lt_mul_of_pos_right hrel (show 0 < 2*b by linarith)
  have h2 := mul_le_mul_of_nonneg_left hAM hN.le
  exact ⟨hb, by change b^2 < N*(b^2-a*c); nlinarith only [h1, h2]⟩


/-- Exact finite dyadic square sum, in reverse scale order. -/
theorem dyadic_square_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, (1/4:ℝ)^(i+1)) ≤ 1/3 := by
  have he : (∑ i ∈ Finset.range n, (1/4:ℝ)^(i+1)) =
      (1-(1/4:ℝ)^n)/3 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [he]
  linarith only [pow_nonneg (show 0 ≤ (1/4:ℝ) by norm_num) n]

/-- The retained variance budget is a finite average of literal lag
marginals, not a bound on the variance of a hypothetical independent path. -/
theorem fine_variance {I J : Type*} (s : Finset I) (t : Finset J)
    (w : I → ℝ) (a : J → ℝ) (lag : I → J → ℝ)
    (V : I → ℝ) (Vref : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ j ∈ t, 0 ≤ a j)
    (hm : (∑ i ∈ s, w i) ≤ 1) (href : 0 ≤ Vref)
    (ha3 : (∑ j ∈ t, a j) ≤ 1/3)
    (hl : ∀ j ∈ t, wavg s w (fun i => (lag i j)^2) ≤ 9)
    (hV : ∀ i ∈ s, V i ≤ Vref+wavg t a (lag i)) :
    wavg s w V ≤ Vref+1 := by
  have hmean : ∀ j ∈ t, wavg s w (fun i => lag i j) ≤ 3 := by
    intro j hj
    have hh := square_avg_le s w (fun i => lag i j) 1 hw (by norm_num) hm
    by_contra! hbad
    have hp := mul_pos (sub_pos.mpr hbad)
      (show 0 < wavg s w (fun i => lag i j)+3 by linarith)
    nlinarith only [hp, hh, hl j hj]
  have hp := avg_mono s w V (fun i => Vref+wavg t a (lag i)) hw hV
  rw [avg_add, avg_const, avg_swap] at hp
  have h3 := avg_mono t a (fun j => wavg s w (fun i => lag i j)) (fun _ => 3) ha hmean
  rw [avg_const] at h3
  have hmass := mul_le_mul_of_nonneg_right hm href
  linarith only [hp, h3, hmass, ha3]

/-- The actual residual integer index is a bounded perturbation of the
centered coarse coordinate. No probability bound is lost when the
good subprobability has mass below one. -/
theorem index_rounding_payment {I : Type*} (s : Finset I)
    (w x e : I → ℝ) (A h shift : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : (∑ i ∈ s, w i) ≤ 1)
    (hA : 0 < A) (hh : 1/2 ≤ h)
    (hs : -h ≤ shift ∧ shift ≤ h)
    (hx : wavg s w (fun i => (x i)^2) ≤ A^2)
    (he : ∀ i ∈ s, -(1/2:ℝ) ≤ e i ∧ e i ≤ 1/2) :
    wavg s w (fun i => (x i+shift+e i)^2) ≤ (A+h+1/2)^2 := by
  have hs2 : shift^2 ≤ h^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2)
      (show 0 ≤ h+shift by linarith only [hs.1])]
  have hcs : wavg s w (fun _ => shift^2) ≤ h^2 := by
    rw [avg_const]
    nlinarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg shift), hs2]
  have hxs := square_add_le s w x (fun _ => shift) A h hw hA
    (by linarith only [hh]) hx hcs
  have he2 := avg_mono s w (fun i => (e i)^2) (fun _ => (1/2:ℝ)^2) hw (by
    intro i hi
    nlinarith only [mul_nonneg (sub_nonneg.mpr (he i hi).2)
      (show 0 ≤ 1/2+e i by linarith only [(he i hi).1])])
  rw [avg_const] at he2
  have he3 : wavg s w (fun i => (e i)^2) ≤ (1/2:ℝ)^2 := by
    linarith only [he2, hm]
  exact square_add_le s w (fun i => x i+shift) e (A+h) (1/2) hw
    (by linarith only [hA, hh]) (by norm_num) hxs he3

/-- Complete final finite-weight step. The good-index moment has already
been paid, and the bad curvature is charged by the actual mask width. -/
theorem central_weighted_curvature {I : Type*} (s : Finset I)
    (w x curv : I → ℝ) (B R loss delta : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hB : 0 < B) (hR : 0 ≤ R)
    (hmiss : R*(1-(∑ i ∈ s, w i)) < 1/2)
    (hloss : loss < B/2)
    (hm : wavg s w (fun i => (x i)^2) ≤ R-9)
    (he : ∀ i ∈ s, B*(R-(x i)^2) ≤ curv i)
    (hdelta : wavg s w curv-loss ≤ delta) :
    8*B < delta := by
  have hp := avg_mono s w (fun i => B*(R-(x i)^2)) curv hw he
  have heq : wavg s w (fun i => B*(R-(x i)^2)) =
      B*(R*(∑ i ∈ s, w i)-wavg s w (fun i => (x i)^2)) := by
    calc
      _ = wavg s w (fun i => B*(R+(-1)*(x i)^2)) := by
        apply avg_congr
        intro i _
        ring
      _ = _ := by rw [avg_smul, avg_add, avg_const, avg_smul]; ring
  rw [heq] at hp
  exact strict_curvature_budget B R (∑ i ∈ s, w i)
    (wavg s w (fun i => (x i)^2)) loss delta hB hR hmiss hloss hm
    (by linarith only [hp, hdelta])


/-- Conditional variance decomposition for the literal fine sum. The
centering constant and the scale W can be incorporated into f and mu;
there is no independent-path approximation. -/
theorem conditional_variance_identity {I : Type*} (s : Finset I)
    (w f : I → ℝ) (mu shift : ℝ)
    (hm : (∑ i ∈ s, w i) = 1) (hmean : wavg s w f = mu) :
    wavg s w (fun i => (f i-mu+shift)^2) =
      wavg s w (fun i => (f i-mu)^2)+shift^2 := by
  have hzero : wavg s w (fun i => f i-mu) = 0 := by
    calc
      _ = wavg s w (fun i => f i+(-mu)) := by
        apply avg_congr
        intro i _
        ring
      _ = _ := by rw [avg_add, avg_const, hm, hmean]; ring
  rw [avg_shift_square, hm, hzero]
  ring

/-- Transfer the finite variance decomposition through the actual path
weights; the per-path distribution can depend on the path. -/
theorem conditional_variance_average {I J : Type*} (s : Finset I)
    (t : Finset J) (w : I → ℝ) (p f : I → J → ℝ)
    (mu shift : I → ℝ)
    (hm : ∀ i ∈ s, (∑ j ∈ t, p i j) = 1)
    (hmean : ∀ i ∈ s, wavg t (p i) (f i) = mu i) :
    wavg s w (fun i => wavg t (p i) (fun j => (f i j-mu i+shift i)^2)) =
      wavg s w (fun i =>
        wavg t (p i) (fun j => (f i j-mu i)^2)+(shift i)^2) := by
  apply avg_congr
  intro i hi
  exact conditional_variance_identity t (p i) (f i) (mu i) (shift i)
    (hm i hi) (hmean i hi)

end Swarm.BBFM7.CentralMomentPayment
