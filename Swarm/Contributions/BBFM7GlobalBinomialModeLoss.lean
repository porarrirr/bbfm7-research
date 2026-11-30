import Swarm.Contributions.BBFM7DiscreteBinomialCurvature

/-!
# Zero-extended biased binomial curvature
The actual mode-loss in the Fourier-free argument of PR #172, derived
by adjacent-ratio induction rather than assumed as an analytic premise.
All indices are integers, including both zero-extended tails.
-/

open Finset
open Swarm.BBFM7.DiscreteBinomialCurvature (bin score_envelope)

namespace Swarm.BBFM7.GlobalBinomialModeLoss

noncomputable def mass (n : ℕ) (p : ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ j then bin n j.toNat p else 0

theorem mass_nonneg (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (j : ℤ) : 0 ≤ mass n p j := by
  unfold mass
  split
  · unfold bin
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hp _))
      (pow_nonneg (sub_nonneg.mpr hp1) _)
  · exact le_rfl

private theorem up_nat (n k : ℕ) (p : ℝ) :
    ((n : ℝ)+1)*p*bin n k p =
      ((k : ℝ)+1)*bin (n+1) (k+1) p := by
  have hc : ((n : ℝ)+1)*(n.choose k : ℝ) =
      ((n+1).choose (k+1) : ℝ)*((k : ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  unfold bin
  rw [show n+1-(k+1) = n-k by omega, pow_succ p k]
  linear_combination (p^k*p*(1-p)^(n-k))*hc

private theorem down_nat (n k : ℕ) (p : ℝ) :
    ((n : ℝ)+1)*(1-p)*bin n k p =
      ((n : ℝ)+1-(k : ℝ))*bin (n+1) k p := by
  by_cases hk : k ≤ n
  · have hc : (n.choose k : ℝ)*((n : ℝ)+1) =
        ((n+1).choose k : ℝ)*((n+1-k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n k
    rw [Nat.cast_sub (by omega : k ≤ n+1), Nat.cast_add, Nat.cast_one] at hc
    unfold bin
    rw [show n+1-k = n-k+1 by omega, pow_succ (1-p) (n-k)]
    linear_combination (p^k*(1-p)^(n-k)*(1-p))*hc
  · by_cases he : k = n+1
    · subst k
      simp [bin, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    · have h0 : n < k := by omega
      have h1 : n+1 < k := by omega
      simp [bin, Nat.choose_eq_zero_of_lt h0, Nat.choose_eq_zero_of_lt h1]

/-- Adding one Bernoulli trial, with no restriction on the index. -/
theorem up (n : ℕ) (p : ℝ) (j : ℤ) :
    ((n : ℝ)+1)*p*mass n p j =
      ((j : ℝ)+1)*mass (n+1) p (j+1) := by
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj
    simpa [mass, ← Int.natCast_succ] using up_nat n j p
  · by_cases he : j = -1
    · subst j
      norm_num [mass]
    · have h : ¬ 0 ≤ j+1 := by omega
      simp [mass, hj, h]

/-- The complementary Bernoulli trial identity, also on all integers. -/
theorem down (n : ℕ) (p : ℝ) (j : ℤ) :
    ((n : ℝ)+1)*(1-p)*mass n p j =
      ((n : ℝ)+1-(j : ℝ))*mass (n+1) p j := by
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj
    simpa [mass] using down_nat n j p
  · simp [mass, hj]

/-- The exact adjacent ratio, in cross-multiplied form (no division
by a possibly zero mass). -/
theorem adjacent (K : ℕ) (p : ℝ) (j : ℤ) :
    ((j : ℝ)+1)*(1-p)*mass K p (j+1) =
      ((K : ℝ)-(j : ℝ))*p*mass K p j := by
  cases K with
  | zero =>
    by_cases hj : j = -1
    · subst j
      norm_num [mass]
    · by_cases hk : j = 0
      · subst j
        norm_num [mass, bin]
      · by_cases hn : 0 ≤ j
        · lift j to ℕ using hn
          have h0 : 0 < j := by omega
          have h1 : 0 < j+1 := by omega
          simp [mass, ← Int.natCast_succ, bin, Nat.choose_eq_zero_of_lt h0,
            Nat.choose_eq_zero_of_lt h1]
        · have h : ¬ 0 ≤ j+1 := by omega
          simp [mass, hn, h]
  | succ n =>
    have hU := up n p j
    have hD := down n p j
    push_cast
    linear_combination p*hD-(1-p)*hU

/-- A single adjacent step pays at most its linear score, using the
lower bound on the actual denominator. -/
private theorem paid_step (A den r M x y : ℝ)
    (hA : 0 < A) (hden : A ≤ den) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hxM : x ≤ M)
    (hrel : den*(x-y) = r*x) :
    y ≤ x ∧ A*(x-y) ≤ M*r := by
  have hxy : y ≤ x := by
    by_contra! h
    have hn := mul_neg_of_pos_of_neg (hA.trans_le hden) (sub_neg.mpr h)
    linarith only [hn, hrel, mul_nonneg hr hx]
  refine ⟨hxy, ?_⟩
  calc
    A*(x-y) ≤ den*(x-y) := mul_le_mul_of_nonneg_right hden (sub_nonneg.mpr hxy)
    _ = r*x := hrel
    _ ≤ M*r := by
      rw [mul_comm M r]
      exact mul_le_mul_of_nonneg_left hxM hr

/-- Global maximum and global quadratic mode-loss for the *actual*
zero-extended binomial mass. The only condition on a is that it
brackets the explicit real number (K+1)p; no mode assumption is made. -/
theorem mode_loss (K : ℕ) (hK : 0 < K) (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (a : ℤ)
    (ha : (a : ℝ) ≤ ((K : ℝ)+1)*p)
    (ha' : ((K : ℝ)+1)*p ≤ (a : ℝ)+1) (t : ℤ) :
    let s := ((K : ℝ)+1)*p
    let A := (K : ℝ)*p*(1-p)
    let M := mass K p a
    mass K p t ≤ M ∧ M*(1-((t : ℝ)-s+1/2)^2/(2*A)) ≤ mass K p t := by
  let s : ℝ := ((K : ℝ)+1)*p
  let A : ℝ := (K : ℝ)*p*(1-p)
  let B : ℤ → ℝ := mass K p
  let M : ℝ := B a
  change B t ≤ M ∧ M*(1-((t : ℝ)-s+1/2)^2/(2*A)) ≤ B t
  have hq : 0 < 1-p := sub_pos.mpr hp1
  have hK0 : 0 < (K : ℝ) := by exact_mod_cast hK
  have hA : 0 < A := mul_pos (mul_pos hK0 hp) hq
  have hM : 0 ≤ M := mass_nonneg K p hp.le hp1.le a
  have haL : (a : ℝ) ≤ s := ha
  have haR : s ≤ (a : ℝ)+1 := ha'
  have rightStep (j : ℤ) (hj : s ≤ (j : ℝ)+1) (hx : B j ≤ M) :
      B (j+1) ≤ B j ∧ A*(B j-B (j+1)) ≤ M*((j : ℝ)+1-s) := by
    have hj' : ((K : ℝ)+1)*p ≤ (j : ℝ)+1 := hj
    have hd : A ≤ ((j : ℝ)+1)*(1-p) := by
      dsimp only [A]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hj') hq.le, mul_nonneg hp.le hq.le]
    have hrel : ((j : ℝ)+1)*(1-p)*(B j-B (j+1)) =
        ((j : ℝ)+1-s)*B j := by
      dsimp only [B, s]
      nlinarith only [adjacent K p j]
    exact paid_step A _ _ M _ _ hA hd (sub_nonneg.mpr hj)
      (mass_nonneg K p hp.le hp1.le j) hx hrel
  have leftStep (j : ℤ) (hj : (j : ℝ) ≤ s) (hx : B j ≤ M) :
      B (j-1) ≤ B j ∧ A*(B j-B (j-1)) ≤ M*(s-(j : ℝ)) := by
    have hj' : (j : ℝ) ≤ ((K : ℝ)+1)*p := hj
    have hd : A ≤ ((K : ℝ)+1-(j : ℝ))*p := by
      dsimp only [A]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hj') hp.le, mul_nonneg hp.le hq.le]
    have hrel : ((K : ℝ)+1-(j : ℝ))*p*(B j-B (j-1)) =
        (s-(j : ℝ))*B j := by
      have h := adjacent K p (j-1)
      rw [sub_add_cancel] at h
      push_cast at h
      dsimp only [B, s]
      nlinarith only [h]
    exact paid_step A _ _ M _ _ hA hd (sub_nonneg.mpr hj)
      (mass_nonneg K p hp.le hp1.le j) hx hrel
  have goRight : ∀ d : ℕ, B (a+(d : ℤ)) ≤ M ∧
      2*A*(M-B (a+(d : ℤ))) ≤ M*(((a+(d : ℤ) : ℤ) : ℝ)-s+1/2)^2 := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      change B a ≤ B a ∧ 2*A*(B a-B a) ≤ M*((a : ℝ)-s+1/2)^2
      rw [sub_self, mul_zero]
      exact ⟨le_rfl, mul_nonneg hM (sq_nonneg _)⟩
    | succ d ih =>
      let j : ℤ := a+(d : ℤ)
      have hd : 0 ≤ (d : ℝ) := by positivity
      have hj : s ≤ (j : ℝ)+1 := by
        dsimp only [j]
        push_cast
        linarith only [haR, hd]
      have hprev : 2*A*(M-B j) ≤ M*((j : ℝ)-s+1/2)^2 := ih.2
      have hstep := rightStep j hj ih.1
      have he : a+((d+1 : ℕ) : ℤ) = j+1 := by
        dsimp only [j]
        omega
      change B (a+((d+1 : ℕ) : ℤ)) ≤ M ∧
        2*A*(M-B (a+((d+1 : ℕ) : ℤ))) ≤
          M*(((a+((d+1 : ℕ) : ℤ) : ℤ) : ℝ)-s+1/2)^2
      rw [he]
      refine ⟨hstep.1.trans ih.1, ?_⟩
      push_cast
      nlinarith only [hprev, hstep.2]
  have goLeft : ∀ d : ℕ, B (a-(d : ℤ)) ≤ M ∧
      2*A*(M-B (a-(d : ℤ))) ≤ M*(((a-(d : ℤ) : ℤ) : ℝ)-s+1/2)^2 := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.cast_zero, sub_zero]
      change B a ≤ B a ∧ 2*A*(B a-B a) ≤ M*((a : ℝ)-s+1/2)^2
      rw [sub_self, mul_zero]
      exact ⟨le_rfl, mul_nonneg hM (sq_nonneg _)⟩
    | succ d ih =>
      let j : ℤ := a-(d : ℤ)
      have hd : 0 ≤ (d : ℝ) := by positivity
      have hj : (j : ℝ) ≤ s := by
        dsimp only [j]
        push_cast
        linarith only [haL, hd]
      have hprev : 2*A*(M-B j) ≤ M*((j : ℝ)-s+1/2)^2 := ih.2
      have hstep := leftStep j hj ih.1
      have he : a-((d+1 : ℕ) : ℤ) = j-1 := by
        dsimp only [j]
        omega
      change B (a-((d+1 : ℕ) : ℤ)) ≤ M ∧
        2*A*(M-B (a-((d+1 : ℕ) : ℤ))) ≤
          M*(((a-((d+1 : ℕ) : ℤ) : ℤ) : ℝ)-s+1/2)^2
      rw [he]
      refine ⟨hstep.1.trans ih.1, ?_⟩
      push_cast
      nlinarith only [hprev, hstep.2]
  have ht : B t ≤ M ∧ 2*A*(M-B t) ≤ M*((t : ℝ)-s+1/2)^2 := by
    by_cases h : a ≤ t
    · have he : a+((t-a).toNat : ℤ) = t := by omega
      simpa only [he] using goRight (t-a).toNat
    · have he : a-((a-t).toNat : ℤ) = t := by omega
      simpa only [he] using goLeft (a-t).toNat
  have hdiv : M-B t ≤ M*((t : ℝ)-s+1/2)^2/(2*A) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*A)).2
    nlinarith only [ht.2]
  refine ⟨ht.1, ?_⟩
  calc
    M*(1-((t : ℝ)-s+1/2)^2/(2*A)) =
        M-M*((t : ℝ)-s+1/2)^2/(2*A) := by ring
    _ ≤ B t := by linarith only [hdiv]

/-- In particular the floor is an actual mode, with the global loss bound. -/
theorem floor_mode_loss (K : ℕ) (hK : 0 < K) (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (t : ℤ) :
    let s := ((K : ℝ)+1)*p
    let A := (K : ℝ)*p*(1-p)
    let M := mass K p ⌊s⌋
    mass K p t ≤ M ∧ M*(1-((t : ℝ)-s+1/2)^2/(2*A)) ≤ mass K p t := by
  exact mode_loss K hK p hp hp1 _ (Int.floor_le _) (Int.lt_floor_add_one _).le t

/-- Exact signed curvature identity, now on the entire integer line.
The two one-trial identities avoid all truncated-index cancellations. -/
theorem exact_score_all (n : ℕ) (p : ℝ) (j : ℤ) :
    ((n : ℝ)+2)*((n : ℝ)+1)*p^2*(1-p)^2 *
        (2*mass n p j-mass n p (j-1)-mass n p (j+1)) =
      mass (n+2) p (j+1) *
        (((n : ℝ)+2)*p*(1-p)+(1-2*p)^2/4 -
          (((j : ℝ)+1)-(((n : ℝ)+1)*p+1/2))^2) := by
  have hu0 := up n p (j-1)
  rw [sub_add_cancel] at hu0
  have hu1 := up (n+1) p j
  have hu2 := up n p j
  have hd1 := down (n+1) p (j+1)
  have hd2 := down n p (j+1)
  push_cast at hu0 hu1 hd1 hd2
  have hl : ((n : ℝ)+2)*((n : ℝ)+1)*p^2*mass n p (j-1) =
      ((j : ℝ)+1)*(j : ℝ)*mass (n+2) p (j+1) := by
    linear_combination (((n : ℝ)+2)*p)*hu0+(j : ℝ)*hu1
  have hc : ((n : ℝ)+2)*((n : ℝ)+1)*p*(1-p)*mass n p j =
      ((j : ℝ)+1)*((n : ℝ)+1-(j : ℝ))*mass (n+2) p (j+1) := by
    linear_combination (((n : ℝ)+2)*(1-p))*hu2+((j : ℝ)+1)*hd1
  have hr : ((n : ℝ)+2)*((n : ℝ)+1)*(1-p)^2*mass n p (j+1) =
      ((n : ℝ)-(j : ℝ))*((n : ℝ)+1-(j : ℝ))*mass (n+2) p (j+1) := by
    linear_combination (((n : ℝ)+2)*(1-p))*hd2+((n : ℝ)-(j : ℝ))*hd1
  linear_combination -(1-p)^2*hl+2*p*(1-p)*hc-p^2*hr

/-- The missing global binomial envelope in #172, for the actual
distribution rather than an assumed abstract mode-loss hypothesis. -/
theorem global_signed_score (n : ℕ) (p : ℝ) (hp : 0 < p)
    (hp1 : p ≤ 1/2) (hA : 4 ≤ ((n : ℝ)+2)*p*(1-p)) (j : ℤ) :
    let A := ((n : ℝ)+2)*p*(1-p)
    let a := 1-2*p
    let u := ((j : ℝ)+1)-(((n : ℝ)+1)*p+1/2)
    let M := mass (n+2) p ⌊((n : ℝ)+3)*p⌋
    M*(A-3/2*u^2-a*u-a^2/2) ≤
      ((n : ℝ)+2)*((n : ℝ)+1)*p^2*(1-p)^2 *
        (2*mass n p j-mass n p (j-1)-mass n p (j+1)) := by
  let A := ((n : ℝ)+2)*p*(1-p)
  let a := 1-2*p
  let u := ((j : ℝ)+1)-(((n : ℝ)+1)*p+1/2)
  let M := mass (n+2) p ⌊((n : ℝ)+3)*p⌋
  change M*(A-3/2*u^2-a*u-a^2/2) ≤ _
  have hp' : p < 1 := by linarith
  have hm := floor_mode_loss (n+2) (by omega) p hp hp' (j+1)
  dsimp only at hm
  push_cast at hm
  have hS : ((n : ℝ)+2+1)*p = ((n : ℝ)+3)*p := by ring
  rw [hS] at hm
  have hB : mass (n+2) p (j+1) ≤ M := hm.1
  have hLoss : M*(1-(u+a)^2/(2*A)) ≤ mass (n+2) p (j+1) := by
    have he : u+a = ((j : ℝ)+1)-((n : ℝ)+3)*p+1/2 := by
      dsimp only [u, a]
      ring
    rw [he]
    exact hm.2
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith
  have ha1 : a ≤ 1 := by dsimp only [a]; linarith
  have hM : 0 ≤ M := mass_nonneg (n+2) p hp.le hp'.le _
  calc
    _ ≤ mass (n+2) p (j+1)*(A+a^2/4-u^2) :=
      score_envelope A a u M _ hA ha0 ha1 hM hB hLoss
    _ = _ := (exact_score_all n p j).symm

/-- Transport the actual signed curvature through any finite nonnegative
residual measure. No support truncation or independence of residual
coordinates is assumed. -/
theorem finite_transport {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (r : ι → ℤ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (n : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1/2)
    (hA : 4 ≤ ((n : ℝ)+2)*p*(1-p)) (k : ℤ) :
    let A := ((n : ℝ)+2)*p*(1-p)
    let a := 1-2*p
    let u : ι → ℝ := fun i => (((k-r i : ℤ) : ℝ)+1)-(((n : ℝ)+1)*p+1/2)
    let M := mass (n+2) p ⌊((n : ℝ)+3)*p⌋
    M*(∑ i ∈ S, w i*(A-3/2*(u i)^2-a*u i-a^2/2)) ≤
      ((n : ℝ)+2)*((n : ℝ)+1)*p^2*(1-p)^2 *
        (∑ i ∈ S, w i*(2*mass n p (k-r i)-mass n p (k-r i-1)-
          mass n p (k-r i+1))) := by
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (global_signed_score n p hp hp1 hA (k-r i)) (hw i hi)
  dsimp only at h
  nlinarith only [h]

#print axioms mode_loss
#print axioms exact_score_all
#print axioms global_signed_score
#print axioms finite_transport

end Swarm.BBFM7.GlobalBinomialModeLoss
