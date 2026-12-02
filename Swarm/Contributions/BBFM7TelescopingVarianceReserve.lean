import Swarm.Contributions.BBFM7ActualGaussianIntegral

/-! The deterministic 16/25 variance reserve is not a many-box
curvature computation. Dyadic group loss is positive variation of
one adjacent-scale sequence. Only sixteen fixed rational pivot
intervals are needed for the lower bound on the total variance. -/

open Finset MeasureTheory Set
open scoped BigOperators
namespace Swarm.BBFM7.ActualGaussianIntegral.TelescopingReserve
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath

noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def w (x : ℝ) : ℝ := x/(1+x)^2

lemma w_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ w x := by
  unfold w
  positivity

lemma w_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    w x ≤ w y := by
  have hy0 := hx.trans hxy
  have hxy1 : x*y ≤ 1 := by
    calc
      _ ≤ 1*y := mul_le_mul_of_nonneg_right (hxy.trans hy) hy0
      _ ≤ 1 := by simpa using hy
  unfold w
  apply (div_le_div_iff₀ (by positivity : 0 < (1+x)^2)
    (by positivity : 0 < (1+y)^2)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hxy1)]

lemma v_eq (x : ℝ) (hx : 0 ≤ x) : variance (probability x) = w x := by
  unfold variance probability w
  field_simp [show 1+x ≠ 0 by positivity] <;> ring

lemma fine_increases (x : ℝ) (hx : 4/11 ≤ x) (hhi : x ≤ 1) :
    w x ≤ 2*w (x^2) := by
  have h0 : 0 ≤ x := by linarith
  have h4 : x^4 ≤ x^3 := by
    nlinarith only [mul_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr hhi)]
  have h2 : (4/11:ℝ)^2 ≤ x^2 :=
    pow_le_pow_left₀ (by norm_num) hx 2
  have h3 : (4/11:ℝ)^3 ≤ x^3 :=
    pow_le_pow_left₀ (by norm_num) hx 3
  have hp : (1+x^2)^2 ≤ 2*x*(1+x)^2 := by
    nlinarith only [h4,h2,h3,hx]
  unfold w
  rw [show 2*(x^2/(1+x^2)^2) = (2*x^2)/(1+x^2)^2 by ring]
  apply (div_le_div_iff₀ (by positivity : 0 < (1+x)^2)
    (by positivity : 0 < (1+x^2)^2)).2
  nlinarith only [mul_le_mul_of_nonneg_left hp h0]

lemma coarse_decreases (x : ℝ) (hx : 0 ≤ x) (hhi : x ≤ 1/4) :
    2*w (x^2) ≤ w x := by
  have h2 : (1+x)^2 ≤ (5/4:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hp : 2*x*(1+x)^2 ≤ (1+x^2)^2 := by
    have h := mul_le_mul (show 2*x ≤ (1/2:ℝ) by linarith) h2
      (sq_nonneg _) (by norm_num : 0 ≤ (1/2:ℝ))
    nlinarith only [h,sq_nonneg x,pow_nonneg hx 4]
  unfold w
  rw [show 2*(x^2/(1+x^2)^2) = (2*x^2)/(1+x^2)^2 by ring]
  apply (div_le_div_iff₀ (by positivity : 0 < (1+x^2)^2)
    (by positivity : 0 < (1+x)^2)).2
  nlinarith only [mul_le_mul_of_nonneg_left hp hx]

def scaleWeight (j : ℕ) : ℝ := (2:ℝ)^j*(1-(2:ℝ)^j/512)

def six (q : ℝ) : ℝ :=
  ∑ j ∈ range 6, scaleWeight j*w (q^(2^j:ℕ))

lemma scaleWeight_nonneg (j : ℕ) (hj : j < 6) : 0 ≤ scaleWeight j := by
  interval_cases j <;> norm_num [scaleWeight]

lemma six_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    six x ≤ six y := by
  unfold six
  apply sum_le_sum
  intro j hj
  have hx' := pow_nonneg hx (2^j:ℕ)
  have hxy' := pow_le_pow_left₀ hx hxy (2^j:ℕ)
  have hy' : y^(2^j:ℕ) ≤ 1 := by
    simpa using pow_le_pow_left₀ (hx.trans hxy) hy (2^j:ℕ)
  exact mul_le_mul_of_nonneg_left (w_mono hx' hxy' hy')
    (scaleWeight_nonneg j (mem_range.mp hj))

private lemma cell (a b q : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1)
    (haq : a ≤ q) (hqb : q ≤ b)
    (h1 : (25/9:ℝ)*(8*w (b^8)) ≤ six a)
    (h2 : (25/9:ℝ)*(16*w (b^16)) ≤ six a) :
    (25/9:ℝ)*max (8*w (q^8)) (16*w (q^16)) ≤ six q := by
  have hq := ha.trans haq
  have hq1 := hqb.trans hb
  have hb0 := hq.trans hqb
  have h8 := w_mono (pow_nonneg hq 8) (pow_le_pow_left₀ hq hqb 8)
    (show b^8 ≤ 1 by simpa using pow_le_pow_left₀ hb0 hb 8)
  have h16 := w_mono (pow_nonneg hq 16) (pow_le_pow_left₀ hq hqb 16)
    (show b^16 ≤ 1 by simpa using pow_le_pow_left₀ hb0 hb 16)
  have hs := six_mono ha haq hq1
  rcases le_total (8*w (q^8)) (16*w (q^16)) with h | h
  · rw [max_eq_right h]
    linarith only [h16,h2,hs]
  · rw [max_eq_left h]
    linarith only [h8,h1,hs]

/-- The only numerical calculation: a fixed rational pivot partition.
All comparisons are closed ordinary-kernel norm_num goals. -/
theorem six_lower (q : ℝ) (hlo : 7/9 ≤ q) (hhi : q ≤ 8/9) :
    (25/9:ℝ)*max (8*w (q^8)) (16*w (q^16)) ≤ six q := by

  by_cases h0 : q ≤ (113/144:ℝ)
  · exact cell (112/144:ℝ) (113/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [hlo]) h0 (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])
  ·
    by_cases h1 : q ≤ (114/144:ℝ)
    · exact cell (113/144:ℝ) (114/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [h0]) h1 (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])
    ·
      by_cases h2 : q ≤ (115/144:ℝ)
      · exact cell (114/144:ℝ) (115/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [h1]) h2 (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])
      ·
        by_cases h3 : q ≤ (116/144:ℝ)
        · exact cell (115/144:ℝ) (116/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [h2]) h3 (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])
        ·
          by_cases h4 : q ≤ (117/144:ℝ)
          · exact cell (116/144:ℝ) (117/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [h3]) h4 (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])
          ·
            by_cases h5 : q ≤ (118/144:ℝ)
            · exact cell (117/144:ℝ) (118/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [h4]) h5 (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])
            ·
              by_cases h6 : q ≤ (119/144:ℝ)
              · exact cell (118/144:ℝ) (119/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [h5]) h6 (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])
              ·
                by_cases h7 : q ≤ (120/144:ℝ)
                · exact cell (119/144:ℝ) (120/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [h6]) h7 (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])
                ·
                  by_cases h8 : q ≤ (121/144:ℝ)
                  · exact cell (120/144:ℝ) (121/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [h7]) h8 (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])
                  ·
                    by_cases h9 : q ≤ (122/144:ℝ)
                    · exact cell (121/144:ℝ) (122/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [h8]) h9 (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])
                    ·
                      by_cases h10 : q ≤ (123/144:ℝ)
                      · exact cell (122/144:ℝ) (123/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [h9]) h10 (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])
                      ·
                        by_cases h11 : q ≤ (124/144:ℝ)
                        · exact cell (123/144:ℝ) (124/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [h10]) h11 (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])
                        ·
                          by_cases h12 : q ≤ (125/144:ℝ)
                          · exact cell (124/144:ℝ) (125/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [h11]) h12 (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])
                          ·
                            by_cases h13 : q ≤ (126/144:ℝ)
                            · exact cell (125/144:ℝ) (126/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [h12]) h13 (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])
                            ·
                              by_cases h14 : q ≤ (127/144:ℝ)
                              · exact cell (126/144:ℝ) (127/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [h13]) h14 (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])
                              ·
                                exact cell (127/144:ℝ) (128/144:ℝ) q (by norm_num) (by norm_num) (by linarith only [h14]) (by linarith only [hhi]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ]) (by norm_num [six,scaleWeight,w,Finset.sum_range_succ])

def tilt (z : ℝ) (i : ℕ) : ℝ := z^(2^i:ℕ)

def F (z : ℝ) (i : ℕ) : ℝ := (2:ℝ)^i*w (tilt z i)

def cap (m i : ℕ) : ℝ := ((m/2^i:ℕ):ℝ)*(2:ℝ)^i

lemma tilt_succ (z : ℝ) (i : ℕ) : tilt z (i+1) = (tilt z i)^2 := by
  unfold tilt
  rw [pow_succ, pow_mul]

lemma F_succ (z : ℝ) (i : ℕ) :
    F z (i+1) = (2:ℝ)^i*(2*w ((tilt z i)^2)) := by
  unfold F
  rw [tilt_succ,pow_succ]
  ring

lemma tilt_exp (l : ℝ) (i : ℕ) :
    tilt (Real.exp (-l)) i = Real.exp (-(l*(2:ℝ)^i)) := by
  unfold tilt
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma F_nonneg (z : ℝ) (hz : 0 ≤ z) (i : ℕ) : 0 ≤ F z i :=
  mul_nonneg (by positivity) (w_nonneg _ (pow_nonneg hz _))

lemma cap_bounds (m i : ℕ) :
    0 ≤ cap m i ∧ cap m i ≤ (m:ℝ) ∧ (m:ℝ)-(2:ℝ)^i ≤ cap m i := by
  let n : ℕ := 2^i
  have hn : 0 < n := by dsimp [n]; positivity
  have he : (m/n)*n + m%n = m := by
    simpa [Nat.mul_comm] using Nat.div_add_mod m n
  have hm := Nat.mod_lt m hn
  have heR : ((m/n:ℕ):ℝ)*(n:ℝ) + ((m%n:ℕ):ℝ) = (m:ℝ) := by
    exact_mod_cast he
  have hmR : ((m%n:ℕ):ℝ) < (n:ℝ) := by exact_mod_cast hm
  change _ ∧ _ ∧ _
  have hcap : cap m i = ((m/n:ℕ):ℝ)*(n:ℝ) := by
    simp [cap,n,Nat.cast_pow]
  have hnR : (n:ℝ) = (2:ℝ)^i := by simp [n,Nat.cast_pow]
  rw [hcap,← hnR]
  have hmodnonneg : 0 ≤ ((m%n:ℕ):ℝ) := Nat.cast_nonneg _
  exact ⟨by positivity, by linarith, by linarith⟩

lemma sum_drop (g : ℕ → ℝ) (d : ℕ) :
    (∑ i ∈ range d, (g i-g (i+1))) = g 0-g d := by
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ,ih]; ring

/-- A dyadic sequence increases before p, decreases after p+1.
The positive variation costs at most the larger of the two
adjacent pivot values, irrespective of the number of levels. -/
theorem loss_le_peak (d m p : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hbefore : ∀ i < p, F z i ≤ F z (i+1))
    (hafter : ∀ i, p < i → F z (i+1) ≤ F z i) :
    (∑ i ∈ range d, cap m i*(F z i-min (F z i) (F z (i+1)))) ≤
      (m:ℝ)*max (F z p) (F z (p+1)) := by
  let P := max (F z p) (F z (p+1))
  let G := fun i : ℕ => if i ≤ p then P else F z i
  have hG (i : ℕ) : 0 ≤ G i := by
    unfold G
    split
    · exact (F_nonneg z hz p).trans (le_max_left _ _)
    · exact F_nonneg z hz i
  have hpoint (i : ℕ) : F z i-min (F z i) (F z (i+1)) ≤ G i-G (i+1) := by
    rcases lt_trichotomy i p with hi | hi | hi
    · rw [min_eq_left (hbefore i hi)]
      simp [G,hi.le,show i+1 ≤ p by omega]
    · subst i
      simp only [G,le_refl,ite_true,show ¬ p+1 ≤ p by omega,ite_false]
      rcases le_total (F z p) (F z (p+1)) with h | h
      · rw [min_eq_left h]
        change F z p-F z p ≤ max (F z p) (F z (p+1))-F z (p+1)
        simp [max_eq_right h]
      · rw [min_eq_right h]
        change _ ≤ max (F z p) (F z (p+1))-F z (p+1)
        rw [max_eq_left h]
    · rw [min_eq_right (hafter i hi)]
      simp [G,show ¬ i ≤ p by omega,show ¬ i+1 ≤ p by omega]
  calc
    _ ≤ ∑ i ∈ range d, (m:ℝ)*(G i-G (i+1)) := by
      apply sum_le_sum
      intro i _
      have hn := sub_nonneg.mpr (min_le_left (F z i) (F z (i+1)))
      exact (mul_le_mul_of_nonneg_right (cap_bounds m i).2.1 hn).trans
        (mul_le_mul_of_nonneg_left (hpoint i) (Nat.cast_nonneg m))
    _ = (m:ℝ)*(G 0-G d) := by rw [← mul_sum,sum_drop]
    _ ≤ (m:ℝ)*P := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
      change P-G d ≤ P
      linarith only [hG d]

lemma F_add (z : ℝ) (r j : ℕ) :
    F z (r+j) = (2:ℝ)^r*((2:ℝ)^j*w ((tilt z r)^(2^j:ℕ))) := by
  unfold F tilt
  rw [pow_add (2:ℝ),pow_add (2:ℕ),pow_mul]
  ring

/-- Lower bound from the six actual levels around the pivot. The
floor error is paid directly by the exact integer capacities. -/
theorem total_ge_six (d m r : ℕ) (l : ℝ) (hl : 0 < l)
    (hN : 128 ≤ (m:ℝ)*l) (hr : l*(2:ℝ)^r ≤ 1/4)
    (hd : r+6 ≤ d) :
    (m:ℝ)*(2:ℝ)^r*six (tilt (Real.exp (-l)) r) ≤
      ∑ i ∈ range d, cap m i*F (Real.exp (-l)) i := by
  let z := Real.exp (-l)
  have hz := Real.exp_pos (-l)
  let H := fun i => cap m i*F z i
  have hH (i : ℕ) : 0 ≤ H i :=
    mul_nonneg (cap_bounds m i).1 (F_nonneg z hz.le i)
  have hcell (j : ℕ) (hj : j ∈ range 6) :
      (m:ℝ)*(2:ℝ)^r*(scaleWeight j*w ((tilt z r)^(2^j:ℕ))) ≤ H (r+j) := by
    have hj1 : 0 ≤ (2:ℝ)^j := by positivity
    have hc := mul_le_mul_of_nonneg_right hr hj1
    have hN' := mul_le_mul_of_nonneg_right hN (show 0 ≤ (2:ℝ)^j/512 by positivity)
    have hc' : (2:ℝ)^(r+j) ≤ (m:ℝ)*(2:ℝ)^j/512 := by
      apply le_of_mul_le_mul_left _ hl
      rw [pow_add]
      nlinarith only [hc,hN']
    have hmcap : (m:ℝ)*(1-(2:ℝ)^j/512) ≤ cap m (r+j) := by
      nlinarith only [hc',(cap_bounds m (r+j)).2.2]
    have hw := w_nonneg ((tilt z r)^(2^j:ℕ))
      (pow_nonneg (pow_nonneg hz.le _) _)
    rw [show H (r+j) = cap m (r+j)*F z (r+j) by rfl,F_add,scaleWeight]
    have hmul := mul_le_mul_of_nonneg_right hmcap
      (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^r) (mul_nonneg hj1 hw))
    nlinarith only [hmul]
  change _ ≤ ∑ i ∈ range d, H i
  calc
    _ = ∑ j ∈ range 6, (m:ℝ)*(2:ℝ)^r*
        (scaleWeight j*w ((tilt z r)^(2^j:ℕ))) := by rw [six,mul_sum]
    _ ≤ ∑ j ∈ range 6, H (r+j) := sum_le_sum hcell
    _ ≤ ∑ i ∈ range (r+6), H i := by
      rw [Finset.sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg (fun i _ => hH i))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hd)
      (fun i _ _ => hH i)

lemma ref_eq (d m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    refVariance d m z = 2*(∑ i ∈ range d, cap m i*F z i) := by
  rw [refVariance,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [levelRow_div,levelTilt_pow,v_eq _ (pow_nonneg hz _)]
  unfold cap F tilt
  ring

lemma reserve_eq (d m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    varianceReserve d m z = 2*(∑ i ∈ range d, cap m i*min (F z i) (F z (i+1))) := by
  rw [varianceReserve,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [levelRow_div,levelTilt_pow,v_eq _ (pow_nonneg hz _),v_eq _ (sq_nonneg _),F_succ]
  change ((m/2^i:ℕ):ℝ)*((2:ℝ)^i)^2*
    min (2*w (tilt z i)) (4*w ((tilt z i)^2)) =
      2*(cap m i*min (F z i) ((2:ℝ)^i*(2*w ((tilt z i)^2))))
  change _ = 2*(cap m i*min ((2:ℝ)^i*w (tilt z i)) ((2:ℝ)^i*(2*w ((tilt z i)^2))))
  rcases le_total (w (tilt z i)) (2*w ((tilt z i)^2)) with h | h
  · rw [min_eq_left (show 2*w (tilt z i) ≤ 4*w ((tilt z i)^2) by linarith only [h]),
      min_eq_left (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^i))]
    unfold cap
    ring
  · rw [min_eq_right (show 4*w ((tilt z i)^2) ≤ 2*w (tilt z i) by linarith only [h]),
      min_eq_right (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^i))]
    unfold cap
    ring

private lemma exp_one_upper : Real.exp 1 ≤ 11/4 := by
  have h := Real.exp_bound' (x := (1:ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private lemma exp_two_lower : (4:ℝ) ≤ Real.exp 2 := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 2
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh ⊢
  exact hh

/-- Actual finite reference reserve, for all small tilts and all
effective counts N>=128, no free variance or path assumption. -/
theorem actual_reserve (d m : ℕ) (l : ℝ) (hd : m < 2^d)
    (hl : 0 < l) (hl1 : l ≤ 1/8) (hN : 128 ≤ (m:ℝ)*l) :
    (16/25:ℝ)*refVariance d m (Real.exp (-l)) ≤ varianceReserve d m (Real.exp (-l)) := by
  classical
  let z := Real.exp (-l)
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hdR : (m:ℝ) < (2:ℝ)^d := by exact_mod_cast hd
  have hex : ∃ i : ℕ, 1 ≤ l*(2:ℝ)^i := ⟨d, by
    have h := mul_le_mul_of_nonneg_left hdR.le hl.le
    nlinarith only [h,hN]⟩
  let p := Nat.find hex
  have hp : 1 ≤ l*(2:ℝ)^p := Nat.find_spec hex
  have hbeforeT (i : ℕ) (hi : i < p) : l*(2:ℝ)^i < 1 :=
    lt_of_not_ge (Nat.find_min hex hi)
  have hp3 : 3 ≤ p := by
    by_contra! h
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show p ≤ 2 by omega)
    norm_num at hpow
    have hm := mul_le_mul_of_nonneg_left hpow hl.le
    nlinarith only [hp,hm,hl1]
  let r := p-3
  have hpr : r+3=p := by omega
  have hprev := hbeforeT (p-1) (by omega)
  have hpow : (2:ℝ)^p = 2*(2:ℝ)^(p-1) := by
    conv_lhs => rw [show p = (p-1)+1 by omega,pow_succ]
    ring
  have hp2 : l*(2:ℝ)^p ≤ 2 := by rw [hpow]; nlinarith only [hprev]
  have hprpow : (2:ℝ)^p = (2:ℝ)^r*8 := by
    rw [← hpr,pow_add]
    norm_num
  have hprmul : l*(2:ℝ)^p = 8*(l*(2:ℝ)^r) := by
    rw [hprpow]
    ring
  have hrlo : 1/8 ≤ l*(2:ℝ)^r := by nlinarith only [hp,hprmul]
  have hrhi : l*(2:ℝ)^r ≤ 1/4 := by nlinarith only [hp2,hprmul]
  have hr6 : r+6 ≤ d := by
    by_contra! h
    have hpow' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show d ≤ r+5 by omega)
    rw [pow_add] at hpow'
    norm_num at hpow'
    have hprod := mul_le_mul_of_nonneg_left hpow' hl.le
    have hmd := mul_le_mul_of_nonneg_left hdR.le hl.le
    nlinarith only [hprod,hmd,hrhi,hN]
  let q := tilt z r
  have hqlo : 7/9 ≤ q := by
    change 7/9 ≤ tilt (Real.exp (-l)) r
    rw [tilt_exp,Real.exp_neg,← one_div]
    have h := (Real.exp_lt_two_add_div_two_sub (x := (1/4:ℝ))
      (by norm_num) (by norm_num)).le
    norm_num at h
    have hh := (Real.exp_le_exp.mpr hrhi).trans h
    apply (le_div_iff₀ (Real.exp_pos _)).2
    nlinarith only [hh]
  have hqhi : q ≤ 8/9 := by
    change tilt (Real.exp (-l)) r ≤ 8/9
    rw [tilt_exp,Real.exp_neg,← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    linarith only [Real.add_one_le_exp (l*(2:ℝ)^r),hrlo]
  have hbefore (i : ℕ) (hi : i < p) : F z i ≤ F z (i+1) := by
    have hx : 4/11 ≤ tilt z i := by
      change 4/11 ≤ tilt (Real.exp (-l)) i
      rw [tilt_exp,Real.exp_neg,← one_div]
      apply (le_div_iff₀ (Real.exp_pos _)).2
      have h := (Real.exp_le_exp.mpr (hbeforeT i hi).le).trans exp_one_upper
      linarith only [h]
    have hx1 : tilt z i ≤ 1 := by
      unfold tilt
      simpa using pow_le_pow_left₀ hz.le hz1 (2^i:ℕ)
    rw [F_succ]
    exact mul_le_mul_of_nonneg_left (fine_increases _ hx hx1) (by positivity)
  have hafter (i : ℕ) (hi : p < i) : F z (i+1) ≤ F z i := by
    have hpow' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show p+1 ≤ i by omega)
    rw [pow_succ] at hpow'
    have hprod := mul_le_mul_of_nonneg_left hpow' hl.le
    have ht : 2 ≤ l*(2:ℝ)^i := by nlinarith only [hp,hprod]
    have hx : tilt z i ≤ 1/4 := by
      change tilt (Real.exp (-l)) i ≤ 1/4
      rw [tilt_exp,Real.exp_neg,← one_div]
      apply (div_le_iff₀ (Real.exp_pos _)).2
      linarith only [exp_two_lower.trans (Real.exp_le_exp.mpr ht)]
    rw [F_succ]
    exact mul_le_mul_of_nonneg_left (coarse_decreases _ (pow_nonneg hz.le _) hx) (by positivity)
  have hsum := total_ge_six d m r l hl hN hrhi hr6
  have hs := six_lower q hqlo hqhi
  have hpeak : max (F z p) (F z (p+1)) =
      (2:ℝ)^r*max (8*w (q^8)) (16*w (q^16)) := by
    rw [← hpr,show r+3+1 = r+4 by omega,F_add,F_add]
    norm_num
    rcases le_total (8*w (q^8)) (16*w (q^16)) with h | h
    · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^r))]
    · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^r))]
  let T := ∑ i ∈ range d, cap m i*F z i
  let U := ∑ i ∈ range d, cap m i*min (F z i) (F z (i+1))
  have htotal : (25/9:ℝ)*(m:ℝ)*max (F z p) (F z (p+1)) ≤ T := by
    rw [hpeak]
    have hm := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ (m:ℝ)*(2:ℝ)^r by positivity)
    change (m:ℝ)*(2:ℝ)^r*six q ≤ T at hsum
    nlinarith only [hm,hsum]
  have hdrop := loss_le_peak d m p z hz.le hbefore hafter
  simp only [mul_sub,sum_sub_distrib] at hdrop
  change T-U ≤ _ at hdrop
  rw [ref_eq d m z hz.le,reserve_eq d m z hz.le]
  change (16/25:ℝ)*(2*T) ≤ 2*U
  linarith only [htotal,hdrop]

/-- #354's explicit variance premise is discharged, for the entire
small-tilt range including unbounded effective count. -/
theorem actual_gaussian_integral_small (d m : ℕ) (l : ℝ) (k : ℕ)
    (hd : m < 2^d) (hl : 0 < l) (hl1 : l ≤ 1/8)
    (hN : 128 ≤ (m:ℝ)*l) :
    let z := Real.exp (-l)
    let V := refVariance d m z
    Real.sqrt (Real.pi/2)*gaussianScore d m z V k ≤
      ∫ s : ℝ in Ioi 0, normalizedCurve d m z V k s := by
  dsimp only
  let z := Real.exp (-l)
  have hz : 0 < z := Real.exp_pos _
  have hm : 0 < (m:ℝ) := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h hl.le
    linarith only [hh,hN]
  have hd0 : 0 < d := by
    by_contra! h
    have he : d=0 := by omega
    subst d
    norm_num at hd
    have he : m=0 := by omega
    subst m
    norm_num at hm
  have hV : 0 < refVariance d m z := by
    rw [ref_eq d m z hz.le]
    have h0 : 0 < cap m 0*F z 0 := by
      simp [cap,F,tilt,w]
      positivity
    have hs := single_le_sum (f := fun i => cap m i*F z i)
      (fun i _ => mul_nonneg (cap_bounds m i).1 (F_nonneg z hz.le i))
      (mem_range.mpr hd0)
    linarith only [hs,h0]
  exact actual_gaussian_integral_lower d m z (refVariance d m z) k hz.le hV rfl
    (actual_reserve d m l hd hl hl1 hN)

#print axioms six_lower
#print axioms actual_reserve
#print axioms actual_gaussian_integral_small

end
end Swarm.BBFM7.ActualGaussianIntegral.TelescopingReserve
