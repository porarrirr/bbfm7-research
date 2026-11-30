import Mathlib

/-!
# Exact binomial curvature score

A Fourier-free kernel identity for the source argument in
research/BBFM7/notes/discrete-binomial-curvature.md.
This file does not assert the unformalized source/path estimates or the
terminal conjecture. The index is interior; the note also handles zero padding.
-/

namespace Swarm.BBFM7.DiscreteBinomialCurvature

private theorem chooseUp (n k : ℕ) :
    ((n : ℝ) + 1) * (n.choose k : ℝ) =
      ((n+1).choose (k+1) : ℝ) * ((k : ℝ) + 1) := by
  exact_mod_cast Nat.add_one_mul_choose_eq n k

private theorem chooseStay (n k : ℕ) (hk : k ≤ n+1) :
    ((n : ℝ) + 1) * (n.choose k : ℝ) =
      ((n+1).choose k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) := by
  have h : (n.choose k : ℝ) * ((n : ℝ) + 1) =
      ((n+1).choose k : ℝ) * ((n+1-k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq n k
  rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one] at h
  calc
    _ = (n.choose k : ℝ) * ((n : ℝ) + 1) := by ring
    _ = _ := h

noncomputable def bin (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * p^k * (1-p)^(n-k)

/-- Two extra Bernoulli trials turn the signed second difference into one
binomial mass times an exact quadratic score. No asymptotics or
log-concavity assumption. -/
theorem exact_score (n k : ℕ) (hk : k+2 ≤ n) (p : ℝ) :
    ((n : ℝ)+2)*((n : ℝ)+1)*p^2*(1-p)^2 *
        (2*bin n (k+1) p-bin n k p-bin n (k+2) p) =
      bin (n+2) (k+2) p *
        (((n : ℝ)+2)*p*(1-p)+(1-2*p)^2/4 -
          (((k : ℝ)+2)-(((n : ℝ)+1)*p+1/2))^2) := by
  have h0 := chooseUp n k
  have h1 := chooseUp (n+1) (k+1)
  have h2 := chooseUp n (k+1)
  have h3 := chooseStay (n+1) (k+2) (by omega)
  have h4 := chooseStay n (k+2) (by omega)
  push_cast at h1 h2 h3 h4
  have hl : ((n : ℝ)+2)*((n : ℝ)+1)*(n.choose k : ℝ) =
      ((k : ℝ)+2)*((k : ℝ)+1)*((n+2).choose (k+2) : ℝ) := by
    linear_combination ((n : ℝ)+2)*h0+((k : ℝ)+1)*h1
  have hc : ((n : ℝ)+2)*((n : ℝ)+1)*(n.choose (k+1) : ℝ) =
      ((k : ℝ)+2)*((n : ℝ)-(k : ℝ))*((n+2).choose (k+2) : ℝ) := by
    linear_combination ((n : ℝ)+2)*h2+((k : ℝ)+2)*h3
  have hr : ((n : ℝ)+2)*((n : ℝ)+1)*(n.choose (k+2) : ℝ) =
      ((n : ℝ)-(k : ℝ)-1)*((n : ℝ)-(k : ℝ))*((n+2).choose (k+2) : ℝ) := by
    linear_combination ((n : ℝ)+2)*h4+((n : ℝ)-(k : ℝ)-1)*h3
  have e0 : n-k = n-(k+2)+2 := by omega
  have e1 : n-(k+1) = n-(k+2)+1 := by omega
  have e2 : n+2-(k+2) = n-(k+2)+2 := by omega
  unfold bin
  rw [e0, e1, e2]
  simp only [pow_add, pow_one]
  linear_combination
    -(p^k * (1-p)^(n-(k+2)) * p^2 * (1-p)^4)*hl +
    (2*p^k * (1-p)^(n-(k+2)) * p^3 * (1-p)^3)*hc -
    (p^k * (1-p)^(n-(k+2)) * p^4 * (1-p)^2)*hr

/-- A global quadratic lower envelope from the binomial mode-loss
estimate. The signed score is crucial: negative curvature uses the
upper bound on the mass, whereas positive curvature uses the lower bound. -/
theorem score_envelope (A a u M B : ℝ)
    (hA : 4 ≤ A) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hM : 0 ≤ M) (hB : B ≤ M)
    (hLoss : M*(1-(u+a)^2/(2*A)) ≤ B) :
    M*(A-3/2*u^2-a*u-a^2/2) ≤ B*(A+a^2/4-u^2) := by
  let S := A+a^2/4-u^2
  change _ ≤ B*S
  have hq : A-3/2*u^2-a*u-a^2/2 ≤ S := by
    dsimp [S]
    nlinarith [sq_nonneg (u+a), sq_nonneg a]
  by_cases hs : S ≤ 0
  · exact (mul_le_mul_of_nonneg_left hq hM).trans
      (mul_le_mul_of_nonpos_right hB hs)
  have hs0 : 0 ≤ S := le_of_lt (lt_of_not_ge hs)
  have hprod := mul_le_mul_of_nonneg_right hLoss hs0
  apply le_trans _ hprod
  apply mul_le_mul_of_nonneg_left _ hM
  have hA0 : 0 < A := by linarith
  by_cases hsA : S ≤ A
  · have hfrac : 0 ≤ (u+a)^2/(2*A) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsA hfrac
    have hc : (u+a)^2/(2*A)*A = (u+a)^2/2 := by
      field_simp [ne_of_gt hA0]
    rw [hc] at hmul
    dsimp [S] at hmul ⊢
    nlinarith [sq_nonneg a]
  · have hu : u^2 ≤ a^2/4 := by dsimp [S] at hsA; linarith
    have ha2 : a^2 ≤ 1 := by nlinarith
    have hh : (u+a)^2 ≤ 4 := by nlinarith [sq_nonneg (u-a)]
    have hfrac : 0 ≤ (u+a)^2/(2*A) := by positivity
    have hb : (u+a)^2/(2*A) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 2*A)).2
      linarith
    have hpay : (u+a)^2/(2*A)*(S-A) ≤ a^2/4 := by
      calc
        _ ≤ 1*(S-A) := mul_le_mul_of_nonneg_right hb (by linarith)
        _ ≤ _ := by dsimp [S]; nlinarith [sq_nonneg u]
    have hc : (u+a)^2/(2*A)*A = (u+a)^2/2 := by
      field_simp [ne_of_gt hA0]
    have hsplit : (u+a)^2/(2*A)*S =
        (u+a)^2/2+(u+a)^2/(2*A)*(S-A) := by
      rw [← hc]; ring
    dsimp [S] at hpay hsplit ⊢
    linarith only [hpay, hsplit, show (u+a)^2/2 = u^2/2+a*u+a^2/2 by ring]

#print axioms exact_score
#print axioms score_envelope

end Swarm.BBFM7.DiscreteBinomialCurvature
