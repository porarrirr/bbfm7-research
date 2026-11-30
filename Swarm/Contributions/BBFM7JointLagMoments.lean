import Swarm.Contributions.BBFM7SourcePathMultiscale

/-! Exact finite two-step moment payment for the literal conditional source law.
The normalized expectation below is computed from the actual source blocks.
No independence or lower-row log-concavity is used. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.SourcePathKernel.JointMoments

noncomputable def shifted (h : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  if h ≤ i then f (i-h) else 0

lemma shift_one (w f : ℕ → ℝ) (n : ℕ)
    (hz : ∀ i, n ≤ i → w i = 0) (hf : f 0 = 0) :
    weighted w f n = weighted (fun i => w (i+1)) (fun i => f (i+1)) n := by
  cases n with
  | zero => simp [weighted]
  | succ n =>
    unfold weighted
    rw [Finset.sum_range_succ' (fun i => w i*f i) n,
        Finset.sum_range_succ (fun i => w (i+1)*f (i+1)) n]
    simp [hf, hz (n+1) (le_refl _)]

lemma shift_test (w : ℕ → ℝ) (n : ℕ)
    (hz : ∀ i, n ≤ i → w i = 0) (h : ℕ) (f : ℕ → ℝ) :
    weighted w (shifted h f) n = weighted (fun i => w (i+h)) f n := by
  induction h generalizing w with
  | zero => simp [shifted, weighted]
  | succ h ih =>
    calc
      _ = weighted (fun i => w (i+1)) (shifted h f) n := by
        rw [shift_one w (shifted (h+1) f) n hz (by simp [shifted])]
        unfold weighted
        apply Finset.sum_congr rfl
        intro i _
        have hl : h+1 ≤ i+1 ↔ h ≤ i := by omega
        have hs : i+1-(h+1) = i-h := by omega
        simp only [shifted, hl, hs]
      _ = _ := by
        exact ih (fun i => w (i+1)) (fun i hi => hz (i+1) (by omega))

lemma first_test (i : ℕ) :
    (i:ℝ) = shifted 1 (fun _ => 1) i + shifted 2 (fun _ => 1) i +
      shifted 2 (fun j => (j:ℝ)) i := by
  by_cases hi : i < 2
  · interval_cases i <;> norm_num [shifted]
  · have h1 : 1 ≤ i := by omega
    have h2 : 2 ≤ i := by omega
    simp only [shifted, ite_eq_left h1, ite_eq_left h2, Nat.cast_sub h2, Nat.cast_ofNat]
    ring

lemma second_test (i : ℕ) :
    (i:ℝ)^2 = shifted 1 (fun _ => 1) i + 3*shifted 2 (fun _ => 1) i +
      shifted 2 (fun j => (j:ℝ)^2) i + 4*shifted 2 (fun j => (j:ℝ)) i := by
  by_cases hi : i < 2
  · interval_cases i <;> norm_num [shifted]
  · have h1 : 1 ≤ i := by omega
    have h2 : 2 ≤ i := by omega
    simp only [shifted, ite_eq_left h1, ite_eq_left h2, Nat.cast_sub h2, Nat.cast_ofNat]
    ring

lemma shift_le (w f : ℕ → ℝ) (n h : ℕ) (c : ℝ)
    (hf : ∀ i, 0 ≤ f i) (hs : ∀ i, w (i+h) ≤ c*w i) :
    weighted (fun i => w (i+h)) f n ≤ c*weighted w f n := by
  unfold weighted
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ (c*w i)*f i := mul_le_mul_of_nonneg_right (hs i) (hf i)
    _ = _ := by ring

/-- Finite two-step moments, including all endpoint weights. -/
theorem two_step_moments (w : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, n ≤ i → w i = 0)
    (h1 : ∀ i, w (i+1) ≤ (8/15)*w i)
    (h2 : ∀ i, w (i+2) ≤ (4672/27225)*w i) :
    weighted w (fun i => (i:ℝ)) n ≤ (851/1000)*weighted w (fun _ => 1) n ∧
    weighted w (fun i => (i:ℝ)^2) n ≤ (1971/1000)*weighted w (fun _ => 1) n := by
  have ht1 := shift_le w (fun _ => 1) n 1 (8/15) (fun _ => by norm_num) h1
  have ht2 := shift_le w (fun _ => 1) n 2 (4672/27225) (fun _ => by norm_num) h2
  have hm1 := shift_le w (fun i => (i:ℝ)) n 2 (4672/27225)
    (fun i => by positivity) h2
  have hm2 := shift_le w (fun i => (i:ℝ)^2) n 2 (4672/27225)
    (fun _ => sq_nonneg _) h2
  have hid1 :
      weighted w (fun i => (i:ℝ)) n =
        weighted (fun i => w (i+1)) (fun _ => 1) n +
        weighted (fun i => w (i+2)) (fun _ => 1) n +
        weighted (fun i => w (i+2)) (fun i => (i:ℝ)) n := by
    calc
      _ = weighted w (fun i => shifted 1 (fun _ => 1) i +
          shifted 2 (fun _ => 1) i + shifted 2 (fun j => (j:ℝ)) i) n := by
        exact congrArg (fun f => weighted w f n) (funext first_test)
      _ = _ := by simp only [weighted_add, shift_test w n hz]
  have hid2 :
      weighted w (fun i => (i:ℝ)^2) n =
        weighted (fun i => w (i+1)) (fun _ => 1) n +
        3*weighted (fun i => w (i+2)) (fun _ => 1) n +
        weighted (fun i => w (i+2)) (fun i => (i:ℝ)^2) n +
        4*weighted (fun i => w (i+2)) (fun i => (i:ℝ)) n := by
    calc
      _ = weighted w (fun i => shifted 1 (fun _ => 1) i +
          3*shifted 2 (fun _ => 1) i + shifted 2 (fun j => (j:ℝ)^2) i +
          4*shifted 2 (fun j => (j:ℝ)) i) n := by
        exact congrArg (fun f => weighted w f n) (funext second_test)
      _ = _ := by simp only [weighted_add, weighted_scale, shift_test w n hz]
  have hW : 0 ≤ weighted w (fun _ => 1) n := by
    unfold weighted
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (by norm_num))
  have hM : weighted w (fun i => (i:ℝ)) n ≤
      (19192/22553)*weighted w (fun _ => 1) n := by
    linarith only [hid1, ht1, ht2, hm1]
  constructor
  · linarith only [hM, hW]
  · linarith only [hid2, ht1, ht2, hm1, hm2, hM, hW]

theorem actual_two_step_moments (m a b : ℕ) (ha : a ≤ m) (z : ℝ)
    (hlo : 3/5 ≤ z) (hhi : z ≤ 1) (hc : 3/8 ≤ z^2) :
    weighted (excessWeight m a b z) (fun i => (i:ℝ)) (a-b+1) ≤
      (851/1000)*weighted (excessWeight m a b z) (fun _ => 1) (a-b+1) ∧
    weighted (excessWeight m a b z) (fun i => (i:ℝ)^2) (a-b+1) ≤
      (1971/1000)*weighted (excessWeight m a b z) (fun _ => 1) (a-b+1) := by
  have hp : 0 < z := by linarith
  apply two_step_moments _ _ (excessWeight_nonneg m a b z hp.le)
  · intro i hi
    simp [excessWeight, show ¬ i ≤ a-b by omega]
  · intro i
    exact (excessWeight_step m a b ha z hp i).trans
      (mul_le_mul_of_nonneg_right (rho_fine_upper z hlo hhi)
        (excessWeight_nonneg m a b z hp.le i))
  · intro i
    exact actual_fine_two_step m a b i ha z hlo hhi hc

noncomputable def conditional (m a b : ℕ) (z : ℝ) (f : ℕ → ℝ) : ℝ :=
  weighted (excessWeight m a b z) (fun i => f (m-a+i)) (a-b+1) /
    weighted (excessWeight m a b z) (fun _ => 1) (a-b+1)

lemma normalizer_pos (m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z) :
    0 < weighted (excessWeight m a b z) (fun _ => 1) (a-b+1) := by
  simpa [weighted] using excess_total_positive m a b ha z hz

lemma weighted_const (w : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    weighted w (fun _ => c) n = c * weighted w (fun _ => 1) n := by
  simpa only [mul_one] using weighted_scale w (fun _ => 1) c n

lemma conditional_mono (m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : ℕ → ℝ) (h : ∀ l ≤ m, f l ≤ g l) :
    conditional m a b z f ≤ conditional m a b z g := by
  unfold conditional
  apply div_le_div_of_nonneg_right _ (normalizer_pos m a b ha z hz).le
  unfold weighted
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (h (m-a+i) (by omega))
    (excessWeight_nonneg m a b z hz i)

lemma conditional_linear (m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : ℕ → ℝ) (A B C : ℝ) :
    conditional m a b z (fun i => A*f i+B*g i+C) =
      A*conditional m a b z f+B*conditional m a b z g+C := by
  unfold conditional
  simp only [weighted_add, weighted_scale]
  rw [weighted_const (excessWeight m a b z) (a-b+1) C]
  simp only [add_div, mul_div_assoc,
    div_self (ne_of_gt (normalizer_pos m a b ha z hz)), mul_one]

theorem conditional_moments (m a b : ℕ) (ha : a ≤ m) (z : ℝ)
    (hlo : 3/5 ≤ z) (hhi : z ≤ 1) (hc : 3/8 ≤ z^2) :
    conditional m a b z (fun l => (l:ℝ)) ≤ ((m-a:ℕ):ℝ)+851/1000 ∧
    conditional m a b z (fun l => (l:ℝ)^2) ≤
      ((m-a:ℕ):ℝ)^2+2*((m-a:ℕ):ℝ)*(851/1000)+1971/1000 := by
  let w := excessWeight m a b z
  let n := a-b+1
  let W := weighted w (fun _ => 1) n
  have hW : 0 < W := normalizer_pos m a b ha z (by linarith)
  have h := actual_two_step_moments m a b ha z hlo hhi hc
  change weighted w (fun i => (i:ℝ)) n ≤ (851/1000)*W ∧
    weighted w (fun i => (i:ℝ)^2) n ≤ (1971/1000)*W at h
  constructor
  · change weighted w (fun i => ((m-a+i:ℕ):ℝ)) n / W ≤ _
    apply (div_le_iff₀ hW).2
    simp only [Nat.cast_add, weighted_add]
    rw [weighted_const w n ((m-a:ℕ):ℝ)]
    change ((m-a:ℕ):ℝ)*W+weighted w (fun i => (i:ℝ)) n ≤ _
    linarith only [h.1]
  · change weighted w (fun i => ((m-a+i:ℕ):ℝ)^2) n / W ≤ _
    apply (div_le_iff₀ hW).2
    have hid : (fun i : ℕ => ((m-a+i:ℕ):ℝ)^2) =
        (fun i : ℕ => ((m-a:ℕ):ℝ)^2+2*((m-a:ℕ):ℝ)*(i:ℝ)+(i:ℝ)^2) := by
      funext i
      push_cast
      ring
    rw [hid]
    simp only [weighted_add, weighted_scale]
    rw [weighted_const w n (((m-a:ℕ):ℝ)^2)]
    change ((m-a:ℕ):ℝ)^2*W+
      (2*((m-a:ℕ):ℝ))*weighted w (fun i => (i:ℝ)) n+
      weighted w (fun i => (i:ℝ)^2) n ≤ _
    have hp := mul_le_mul_of_nonneg_left h.1
      (show 0 ≤ 2*((m-a:ℕ):ℝ) by positivity)
    linarith only [hp, h.2]

/-- The next literal prefix cap is floor((M-p)/2). This sharper
quadratic bound retains the CONDITIONAL first moment in the cross term. -/
theorem child_moments (M p : ℕ) (hp : p ≤ M) (z : ℝ)
    (hlo : 3/5 ≤ z) (hhi : z ≤ 1) (hc : 3/8 ≤ z^2) :
    conditional (M/2) ((M-p)/2) 0 z (fun l => (l:ℝ)) ≤ (p:ℝ)/2+1351/1000 ∧
    conditional (M/2) ((M-p)/2) 0 z (fun l => (l:ℝ)^2) ≤
      (p:ℝ)^2/4+(1351/1000)*(p:ℝ)+384/125 := by
  have h := conditional_moments (M/2) ((M-p)/2) 0 (by omega) z hlo hhi hc
  have hnat : 2*(M/2-(M-p)/2) ≤ p+1 := by omega
  have hcast : 2*((M/2-(M-p)/2:ℕ):ℝ) ≤ (p:ℝ)+1 := by exact_mod_cast hnat
  have hmin : ((M/2-(M-p)/2:ℕ):ℝ) ≤ ((p:ℝ)+1)/2 := by linarith
  have hs := mul_nonneg (sub_nonneg.mpr hmin)
    (show 0 ≤ ((p:ℝ)+1)/2+((M/2-(M-p)/2:ℕ):ℝ) by positivity)
  constructor
  · linarith only [h.1, hmin]
  · nlinarith only [h.2, hs, hmin]

def levelRow : ℕ → ℕ → ℕ
  | 0, m => m
  | d+1, m => levelRow d (m/2)

noncomputable def levelTilt : ℕ → ℝ → ℝ
  | 0, z => z
  | d+1, z => levelTilt d (z^2)

/-- Finite iterated conditional expectation of the lag at depth d.
The factors are precisely the source-block normalization in #176. -/
noncomputable def pathExpect : ℕ → ℕ → ℕ → ℕ → ℝ → (ℕ → ℝ) → ℝ
  | 0, m, a, b, z, f => conditional m a b z f
  | d+1, m, a, b, z, f =>
    conditional m a b z (fun l => pathExpect d (m/2) ((m-l)/2) 0 (z^2) f)

lemma path_append (d m a b : ℕ) (z : ℝ) (f : ℕ → ℝ) :
    pathExpect (d+1) m a b z f = pathExpect d m a b z
      (fun l => conditional (levelRow d m/2) ((levelRow d m-l)/2) 0
        ((levelTilt d z)^2) f) := by
  induction d generalizing m a b z with
  | zero => rfl
  | succ d ih =>
    simp only [pathExpect, levelRow, levelTilt]
    apply congrArg (conditional m a b z)
    funext l
    exact ih (m/2) ((m-l)/2) 0 (z^2)

lemma path_mono (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : ℕ → ℝ) (h : ∀ l ≤ levelRow d m, f l ≤ g l) :
    pathExpect d m a b z f ≤ pathExpect d m a b z g := by
  induction d generalizing m a b z with
  | zero => exact conditional_mono m a b ha z hz f g h
  | succ d ih =>
    simp only [pathExpect]
    apply conditional_mono m a b ha z hz
    intro l _
    exact ih (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z) h

lemma path_linear (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : ℕ → ℝ) (A B C : ℝ) :
    pathExpect d m a b z (fun i => A*f i+B*g i+C) =
      A*pathExpect d m a b z f+B*pathExpect d m a b z g+C := by
  induction d generalizing m a b z with
  | zero => exact conditional_linear m a b ha z hz f g A B C
  | succ d ih =>
    simp only [pathExpect]
    have he : (fun l => pathExpect d (m/2) ((m-l)/2) 0 (z^2)
        (fun i => A*f i+B*g i+C)) =
        (fun l => A*pathExpect d (m/2) ((m-l)/2) 0 (z^2) f+
          B*pathExpect d (m/2) ((m-l)/2) 0 (z^2) g+C) := by
      funext l
      exact ih (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z)
    rw [he, conditional_linear m a b ha z hz]

/-- Uniform actual joint lag moments, with no prior moment hypotheses.
For the source use b=0, for its positive core use b=1 and m>=1.
The hypotheses are just the deterministic fine-stride tilt range. -/
theorem actual_joint_lag_moments (d m b : ℕ) (z : ℝ)
    (hf : ∀ i ≤ d, 3/5 ≤ levelTilt i z ∧ levelTilt i z ≤ 1 ∧
      3/8 ≤ (levelTilt i z)^2) :
    pathExpect d m m b z (fun l => (l:ℝ)) ≤ 1351/500 ∧
    pathExpect d m m b z (fun l => (l:ℝ)^2) ≤ 9 := by
  have hz : 0 ≤ z := by
    have h := (hf 0 (Nat.zero_le d)).1
    change 3/5 ≤ z at h
    linarith
  induction d with
  | zero =>
    have ht := hf 0 le_rfl
    have h := conditional_moments m m b le_rfl z ht.1 ht.2.1 ht.2.2
    norm_num at h
    change conditional m m b z (fun l => (l:ℝ)) ≤ _ ∧
      conditional m m b z (fun l => (l:ℝ)^2) ≤ _
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  | succ d ih =>
    have hprev := ih (fun i hi => hf i (by omega))
    have ht := hf (d+1) le_rfl
    have ht1 : 3/5 ≤ (levelTilt d z)^2 := by
      -- levelTilt can equivalently square at the end; prove that identity below
      have he : ∀ j (x : ℝ), levelTilt (j+1) x = (levelTilt j x)^2 := by
        intro j
        induction j with
        | zero => intro x; rfl
        | succ j hj => intro x; exact hj (x^2)
      rw [← he d z]
      exact ht.1
    have he : ∀ j (x : ℝ), levelTilt (j+1) x = (levelTilt j x)^2 := by
      intro j
      induction j with
      | zero => intro x; rfl
      | succ j hj => intro x; exact hj (x^2)
    have ht2 : (levelTilt d z)^2 ≤ 1 := by rw [← he d z]; exact ht.2.1
    have ht3 : 3/8 ≤ ((levelTilt d z)^2)^2 := by rw [← he d z]; exact ht.2.2
    constructor
    · rw [path_append]
      have h := path_mono d m m b le_rfl z hz
        (fun l => conditional (levelRow d m/2) ((levelRow d m-l)/2) 0
          ((levelTilt d z)^2) (fun x => (x:ℝ)))
        (fun l => 0*(l:ℝ)^2+(1/2)*(l:ℝ)+1351/1000) (by
          intro l hl
          have hchild := (child_moments (levelRow d m) l hl _ ht1 ht2 ht3).1
          linarith only [hchild])
      rw [path_linear d m m b le_rfl z hz (fun l => (l:ℝ)^2)
        (fun l => (l:ℝ)) 0 (1/2) (1351/1000)] at h
      linarith only [h, hprev.1]
    · rw [path_append]
      have h := path_mono d m m b le_rfl z hz
        (fun l => conditional (levelRow d m/2) ((levelRow d m-l)/2) 0
          ((levelTilt d z)^2) (fun x => (x:ℝ)^2))
        (fun l => (1/4)*(l:ℝ)^2+(1351/1000)*(l:ℝ)+384/125) (by
          intro l hl
          have h := (child_moments (levelRow d m) l hl _ ht1 ht2 ht3).2
          linarith only [h])
      rw [path_linear d m m b le_rfl z hz (fun l => (l:ℝ)^2)
        (fun l => (l:ℝ)) (1/4) (1351/1000) (384/125)] at h
      linarith only [h, hprev.1, hprev.2]

#print axioms actual_two_step_moments
#print axioms actual_joint_lag_moments

end Swarm.BBFM7.SourcePathKernel.JointMoments
