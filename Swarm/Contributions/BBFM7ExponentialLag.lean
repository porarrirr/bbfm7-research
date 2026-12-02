import Swarm.Contributions.BBFM7JointLagMoments

/-! Two-step generating functions for the literal dyadic lag law.
No independent-lag premise: all expectations are finite source transitions.
The proof uses the extra suffix factor in the two-step comparison. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.SourcePathKernel.JointMoments.Exponential

lemma pow_ge_one (v : ℝ) (hv : 1 ≤ v) (i : ℕ) : 1 ≤ v^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    exact ih.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hv (show 0 ≤ v^i by linarith))

lemma pow_index_mono (v : ℝ) (hv : 1 ≤ v) {i j : ℕ} (h : i ≤ j) :
    v^i ≤ v^j := by
  have h' : j = i+(j-i) := by omega
  calc
    v^i = v^i*1 := by ring
    _ ≤ v^i*v^(j-i) := mul_le_mul_of_nonneg_left (pow_ge_one v hv _) (by
      have hh := pow_ge_one v hv i
      linarith)
    _ = v^j := by rw [← pow_add, ← h']

lemma power_test (v : ℝ) (i : ℕ) :
    v^i-1 = (v-1)*shifted 1 (fun _ => 1) i +
      (v^2-v)*shifted 2 (fun _ => 1) i +
      v^2*shifted 2 (fun j => v^j-1) i := by
  by_cases hi : i < 2
  · interval_cases i <;> norm_num [shifted]
  · have h1 : 1 ≤ i := by omega
    have h2 : 2 ≤ i := by omega
    have he : i-2+2 = i := by omega
    simp only [shifted, ite_eq_left h1, ite_eq_left h2]
    have hp : v^i = v^(i-2)*v^2 := by rw [← pow_add, he]
    rw [hp]
    ring

/-- A two-step finite generating-function estimate, including zero tails. -/
theorem two_step_mgf (w : ℕ → ℝ) (n : ℕ) (r s v : ℝ)
    (hv : 1 ≤ v) (hz : ∀ i, n ≤ i → w i = 0)
    (h1 : ∀ i, w (i+1) ≤ r*w i)
    (h2 : ∀ i, w (i+2) ≤ s*w i) :
    (1-s*v^2)*weighted w (fun i => v^i) n ≤
      (1+(v-1)*r-v*s)*weighted w (fun _ => 1) n := by
  have ha := shift_le w (fun _ => 1) n 1 r (fun _ => by norm_num) h1
  have hb := shift_le w (fun _ => 1) n 2 s (fun _ => by norm_num) h2
  have hc := shift_le w (fun i => v^i-1) n 2 s
    (fun i => sub_nonneg.mpr (pow_ge_one v hv i)) h2
  have hA := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hv)
  have hB := mul_le_mul_of_nonneg_left hb (show 0 ≤ v^2-v by
    nlinarith only [mul_nonneg (show 0 ≤ v by linarith) (sub_nonneg.mpr hv)])
  have hC := mul_le_mul_of_nonneg_left hc (sq_nonneg v)
  have hid :
      weighted w (fun i => v^i-1) n =
        (v-1)*weighted (fun i => w (i+1)) (fun _ => 1) n +
        (v^2-v)*weighted (fun i => w (i+2)) (fun _ => 1) n +
        v^2*weighted (fun i => w (i+2)) (fun j => v^j-1) n := by
    calc
      _ = weighted w (fun i => (v-1)*shifted 1 (fun _ => 1) i +
            (v^2-v)*shifted 2 (fun _ => 1) i +
            v^2*shifted 2 (fun j => v^j-1) i) n :=
        congrArg (fun f => weighted w f n) (funext (power_test v))
      _ = _ := by simp only [weighted_add, weighted_scale, shift_test w n hz]
  simp only [weighted_sub] at hid hC
  nlinarith only [hid, hA, hB, hC]

lemma rho_sharp (z : ℝ) (hlo : 3/5 ≤ z) (hhi : z ≤ 1) :
    rho z ≤ 17/32 := by
  unfold rho
  apply (div_le_iff₀ (show 0 < (1+z)^2 by positivity)).2
  have hh := mul_nonneg (show 0 ≤ 5*z-3 by linarith) (show 0 ≤ 5-3*z by linarith)
  nlinarith only [hh]

lemma conditional_mgf_bound (m a b : ℕ) (ha : a ≤ m) (z v G : ℝ)
    (hlo : 3/5 ≤ z) (hhi : z ≤ 1) (hc : 3/8 ≤ z^2)
    (hv : 1 ≤ v) (hd : 0 < 1-(4672/27225:ℝ)*v^2)
    (hG : 1+(v-1)*(17/32:ℝ)-v*(4672/27225:ℝ) ≤
      (1-(4672/27225:ℝ)*v^2)*G) :
    conditional m a b z (fun l => v^l) ≤ v^(m-a)*G := by
  let w := excessWeight m a b z
  let n := a-b+1
  let W := weighted w (fun _ => 1) n
  have hp : 0 < z := by linarith
  have hW : 0 < W := normalizer_pos m a b ha z hp.le
  have hraw := two_step_mgf w n (17/32) (4672/27225) v hv
    (by intro i hi; simp [w, excessWeight, show ¬ i ≤ a-b by omega])
    (by
      intro i
      exact (excessWeight_step m a b ha z hp i).trans
        (mul_le_mul_of_nonneg_right (rho_sharp z hlo hhi)
          (excessWeight_nonneg m a b z hp.le i)))
    (fun i => actual_fine_two_step m a b i ha z hlo hhi hc)
  change (1-(4672/27225:ℝ)*v^2)*weighted w (fun i => v^i) n ≤
    (1+(v-1)*(17/32:ℝ)-v*(4672/27225:ℝ))*W at hraw
  have hprod := mul_le_mul_of_nonneg_right hG hW.le
  have hM : weighted w (fun i => v^i) n ≤ G*W := by
    by_contra! hn
    have hh := mul_pos hd (sub_pos.mpr hn)
    nlinarith only [hraw, hprod, hh]
  have hnorm : weighted w (fun i => v^i) n / W ≤ G :=
    (div_le_iff₀ hW).2 hM
  change weighted w (fun i => v^(m-a+i)) n / W ≤ _
  simp only [pow_add, weighted_scale, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hnorm (by
    have h := pow_ge_one v hv (m-a)
    linarith)

/-- Sharp affine envelope for the dyadic ceiling at 3/2. The odd
cases p=1,3 attain equality; all larger p follow by factorization. -/
lemma ceiling_affine (p : ℕ) :
    (3/2:ℝ)^((p+1)/2) ≤ 9/10+(2/5)*(3/2:ℝ)^p := by
  let j := p/2
  by_cases h : p%2 = 0
  · have hp : p = j*2 := by dsimp [j]; omega
    have hc : (p+1)/2 = j := by dsimp [j]; omega
    rw [hc, hp, pow_mul]
    nlinarith only [sq_nonneg ((3/2:ℝ)^j-5/4)]
  · have hp : p = j*2+1 := by dsimp [j]; omega
    have hc : (p+1)/2 = j+1 := by dsimp [j]; omega
    rw [hc, hp, pow_succ, pow_succ, pow_mul]
    by_cases hj : j = 0
    · norm_num [hj]
    · have hx : (3/2:ℝ) ≤ (3/2:ℝ)^j := by
        simpa using pow_index_mono (3/2:ℝ) (by norm_num) (show 1 ≤ j by omega)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx)
        (show 0 ≤ (3/2:ℝ)^j-1 by linarith)]

lemma ceiling_square (p : ℕ) :
    (9/4:ℝ)^((p+1)/2) ≤ (3/2)*(3/2:ℝ)^p := by
  calc
    _ = ((3/2:ℝ)^2)^((p+1)/2) := by norm_num
    _ = (3/2:ℝ)^(2*((p+1)/2)) := by rw [pow_mul]
    _ ≤ (3/2:ℝ)^(p+1) :=
      pow_index_mono _ (by norm_num) (by omega)
    _ = _ := by rw [pow_succ]; ring

lemma child_small (M p : ℕ) (hp : p ≤ M) (z : ℝ)
    (hlo : 3/5 ≤ z) (hhi : z ≤ 1) (hc : 3/8 ≤ z^2) :
    conditional (M/2) ((M-p)/2) 0 z (fun l => (3/2:ℝ)^l) ≤
      (2053/1250)*(9/10+(2/5)*(3/2:ℝ)^p) := by
  have h := conditional_mgf_bound (M/2) ((M-p)/2) 0 (by omega) z
    (3/2) (2053/1250) hlo hhi hc (by norm_num) (by norm_num) (by norm_num)
  have hh : M/2-(M-p)/2 ≤ (p+1)/2 := by omega
  have h' := (pow_index_mono (3/2:ℝ) (by norm_num) hh).trans (ceiling_affine p)
  calc
    _ ≤ (3/2:ℝ)^(M/2-(M-p)/2)*(2053/1250) := h
    _ ≤ _ := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right h'
        (show 0 ≤ (2053/1250:ℝ) by norm_num)

lemma child_large (M p : ℕ) (hp : p ≤ M) (z : ℝ)
    (hlo : 3/5 ≤ z) (hhi : z ≤ 1) (hc : 3/8 ≤ z^2) :
    conditional (M/2) ((M-p)/2) 0 z (fun l => (9/4:ℝ)^l) ≤
      (974/100)*(3/2)*(3/2:ℝ)^p := by
  have h := conditional_mgf_bound (M/2) ((M-p)/2) 0 (by omega) z
    (9/4) (974/100) hlo hhi hc (by norm_num) (by norm_num) (by norm_num)
  have hh : M/2-(M-p)/2 ≤ (p+1)/2 := by omega
  have h' := (pow_index_mono (9/4:ℝ) (by norm_num) hh).trans (ceiling_square p)
  calc
    _ ≤ (9/4:ℝ)^(M/2-(M-p)/2)*(974/100) := h
    _ ≤ _ := by
      have h'' := mul_le_mul_of_nonneg_right h' (show 0 ≤ (974/100:ℝ) by norm_num)
      nlinarith only [h'']

lemma tilt_next (d : ℕ) (z : ℝ) : levelTilt (d+1) z = (levelTilt d z)^2 := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih => exact ih (z^2)

/-- Uniform actual exponential moments, proved together at arbitrary depth.
The smaller base supplies the affine invariant; the larger base then
follows by one more conditional transition, not by an independence claim. -/
theorem actual_exponential_lag (d m b : ℕ) (z : ℝ)
    (hf : ∀ i ≤ d, 3/5 ≤ levelTilt i z ∧ levelTilt i z ≤ 1 ∧
      3/8 ≤ (levelTilt i z)^2) :
    pathExpect d m m b z (fun l => (3/2:ℝ)^l) ≤ 431/100 ∧
    pathExpect d m m b z (fun l => (9/4:ℝ)^l) ≤ 63 := by
  have hz0 := hf 0 (Nat.zero_le d)
  change 3/5 ≤ z ∧ z ≤ 1 ∧ 3/8 ≤ z^2 at hz0
  have hz : 0 ≤ z := by linarith only [hz0.1]
  induction d with
  | zero =>
    have h1 := conditional_mgf_bound m m b le_rfl z (3/2) (2053/1250)
      hz0.1 hz0.2.1 hz0.2.2 (by norm_num) (by norm_num) (by norm_num)
    have h2 := conditional_mgf_bound m m b le_rfl z (9/4) (974/100)
      hz0.1 hz0.2.1 hz0.2.2 (by norm_num) (by norm_num) (by norm_num)
    simp only [Nat.sub_self, pow_zero, one_mul] at h1 h2
    exact ⟨by change conditional m m b z _ ≤ _; linarith only [h1],
      by change conditional m m b z _ ≤ _; linarith only [h2]⟩
  | succ d ih =>
    have hprev := ih (fun i hi => hf i (by omega))
    have ht := hf (d+1) le_rfl
    rw [tilt_next] at ht
    constructor
    · rw [path_append]
      have h := path_mono d m m b le_rfl z hz
        (fun l => conditional (levelRow d m/2) ((levelRow d m-l)/2) 0
          ((levelTilt d z)^2) (fun x => (3/2:ℝ)^x))
        (fun l => 0*(3/2:ℝ)^l+(2053/1250*(2/5))*(3/2:ℝ)^l+
          2053/1250*(9/10)) (by
          intro l hl
          have h := child_small (levelRow d m) l hl _ ht.1 ht.2.1 ht.2.2
          linarith only [h])
      rw [path_linear d m m b le_rfl z hz (fun l => (3/2:ℝ)^l)
        (fun l => (3/2:ℝ)^l) 0 (2053/1250*(2/5)) (2053/1250*(9/10))] at h
      linarith only [h, hprev.1]
    · rw [path_append]
      have h := path_mono d m m b le_rfl z hz
        (fun l => conditional (levelRow d m/2) ((levelRow d m-l)/2) 0
          ((levelTilt d z)^2) (fun x => (9/4:ℝ)^x))
        (fun l => 0*(3/2:ℝ)^l+(974/100*(3/2))*(3/2:ℝ)^l+0) (by
          intro l hl
          have h := child_large (levelRow d m) l hl _ ht.1 ht.2.1 ht.2.2
          linarith only [h])
      rw [path_linear d m m b le_rfl z hz (fun l => (3/2:ℝ)^l)
        (fun l => (3/2:ℝ)^l) 0 (974/100*(3/2)) 0] at h
      linarith only [h, hprev.1]

/-- The pointwise scaled indicator form avoids any infinite probability law. -/
theorem actual_exponential_tail (d m b h : ℕ) (z : ℝ)
    (hf : ∀ i ≤ d, 3/5 ≤ levelTilt i z ∧ levelTilt i z ≤ 1 ∧
      3/8 ≤ (levelTilt i z)^2) :
    (9/4:ℝ)^h * pathExpect d m m b z (fun l => if h ≤ l then 1 else 0) ≤ 63 := by
  have hz0 := (hf 0 (Nat.zero_le d)).1
  change 3/5 ≤ z at hz0
  have hz : 0 ≤ z := by linarith
  have hm := path_mono d m m b le_rfl z hz
    (fun l => 0*(9/4:ℝ)^l+(9/4:ℝ)^h*(if h ≤ l then 1 else 0)+0)
    (fun l => (9/4:ℝ)^l) (by
      intro l _
      simp only [zero_mul, zero_add, add_zero]
      split_ifs with hle
      · simpa using pow_index_mono (9/4:ℝ) (by norm_num) hle
      · have hh := pow_ge_one (9/4:ℝ) (by norm_num) l
        linarith)
  rw [path_linear d m m b le_rfl z hz (fun l => (9/4:ℝ)^l)
    (fun l => if h ≤ l then 1 else 0) 0 ((9/4:ℝ)^h) 0] at hm
  simp only [zero_mul, zero_add, add_zero] at hm
  exact hm.trans (actual_exponential_lag d m b z hf).2

/-- Actual normalized source-path probability, not an independent law. -/
theorem tail_probability_le (d m b h : ℕ) (z : ℝ)
    (hf : ∀ i ≤ d, 3/5 ≤ levelTilt i z ∧ levelTilt i z ≤ 1 ∧
      3/8 ≤ (levelTilt i z)^2) :
    pathExpect d m m b z (fun l => if h ≤ l then 1 else 0) ≤
      63*(4/9:ℝ)^h := by
  have hp : 0 < (9/4:ℝ)^h := by positivity
  calc
    _ ≤ 63/(9/4:ℝ)^h := (le_div_iff₀ hp).2 (by
      simpa only [mul_comm] using actual_exponential_tail d m b h z hf)
    _ = _ := by rw [div_eq_mul_inv, ← inv_pow]; norm_num

lemma pow_index_antitone (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {i j : ℕ} (h : i ≤ j) : r^j ≤ r^i := by
  have hle (k : ℕ) : r^k ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih hr).trans (by simpa using hr1)
  have he : j = i+(j-i) := by omega
  calc
    r^j = r^i*r^(j-i) := by rw [← pow_add, ← he]
    _ ≤ r^i*1 := mul_le_mul_of_nonneg_left (hle _) (pow_nonneg hr _)
    _ = _ := by ring

/-- The cutoff event a < M-32 is contained in l >= 65. -/
theorem cutoff_probability_le (d m b : ℕ) (z : ℝ)
    (hf : ∀ i ≤ d, 3/5 ≤ levelTilt i z ∧ levelTilt i z ≤ 1 ∧
      3/8 ≤ (levelTilt i z)^2) :
    pathExpect d m m b z (fun l => if 65 ≤ l then 1 else 0) ≤ 1/10^21 := by
  exact (tail_probability_le d m b 65 z hf).trans (by norm_num)

noncomputable def deficiencyTerm (M u : ℕ) : ℝ :=
  (8:ℝ)^(u+1)*63*(4/9:ℝ)^(2^u*M+1)

lemma deficiency_nonneg (M u : ℕ) : 0 ≤ deficiencyTerm M u := by
  unfold deficiencyTerm
  positivity

lemma deficiency_decay (M u : ℕ) (hM : 256 ≤ M) :
    deficiencyTerm M (u+1) ≤ deficiencyTerm M u / 2 := by
  have hp : 1 ≤ (2:ℕ)^u := Nat.one_le_pow u 2 (by decide)
  have hcap : 256 ≤ 2^u*M := by
    calc
      256 ≤ M := hM
      _ = 1*M := by simp
      _ ≤ _ := Nat.mul_le_mul_right M hp
  have he : 2^(u+1)*M+1 = (2^u*M+1)+2^u*M := by
    rw [pow_succ]
    ring
  have hb : (8:ℝ)*(4/9:ℝ)^(2^u*M) ≤ 1/2 := by
    calc
      _ ≤ (8:ℝ)*(4/9:ℝ)^256 :=
        mul_le_mul_of_nonneg_left
          (pow_index_antitone _ (by norm_num) (by norm_num) hcap) (by norm_num)
      _ ≤ _ := by norm_num
  calc
    deficiencyTerm M (u+1) =
        deficiencyTerm M u*((8:ℝ)*(4/9:ℝ)^(2^u*M)) := by
      unfold deficiencyTerm
      rw [he, pow_add (4/9:ℝ) (2^u*M+1) (2^u*M), pow_succ (8:ℝ) (u+1)]
      ring
    _ ≤ deficiencyTerm M u*(1/2) :=
      mul_le_mul_of_nonneg_left hb (deficiency_nonneg M u)
    _ = _ := by ring

/-- Uniform finite sum of all scale-weighted first-deficiency bounds.
The range length is unrestricted, so this is not a finite-row scan. -/
theorem deficiency_budget (M n : ℕ) (hM : 256 ≤ M) :
    (∑ u ∈ range n, deficiencyTerm M u) ≤
      16*63*(4/9:ℝ)^257 := by
  have hsum : (∑ u ∈ range n, deficiencyTerm M u) ≤
      2*deficiencyTerm M 0-2*deficiencyTerm M n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hd := deficiency_decay M n hM
      linarith only [ih, hd]
  have h0 : deficiencyTerm M 0 ≤ 8*63*(4/9:ℝ)^257 := by
    unfold deficiencyTerm
    simp only [pow_zero, one_mul, zero_add, pow_one]
    exact mul_le_mul_of_nonneg_left
      (pow_index_antitone _ (by norm_num) (by norm_num) (show 257 ≤ M+1 by omega))
      (by norm_num)
  calc
    _ ≤ 2*deficiencyTerm M 0-2*deficiencyTerm M n := hsum
    _ ≤ 2*deficiencyTerm M 0 := by
      have hh : 0 ≤ 2*deficiencyTerm M n :=
        mul_nonneg (by norm_num) (deficiency_nonneg M n)
      linarith only [hh]
    _ ≤ 2*(8*63*(4/9:ℝ)^257) :=
      mul_le_mul_of_nonneg_left h0 (by norm_num)
    _ = 16*63*(4/9:ℝ)^257 := by
      rw [← mul_assoc]
      norm_num

#print axioms tail_probability_le
#print axioms deficiency_budget

#print axioms actual_exponential_lag
#print axioms actual_exponential_tail

end Swarm.BBFM7.SourcePathKernel.JointMoments.Exponential
