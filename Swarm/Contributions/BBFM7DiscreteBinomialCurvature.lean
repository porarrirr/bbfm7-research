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
  have hs0 : 0 ≤ S := (lt_of_not_ge hs).le
  have hA0 : 0 < A := by linarith
  let q : ℝ := (u+a)^2/(2*A)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hc : q*A = (u+a)^2/2 := by
    dsimp [q]
    field_simp [ne_of_gt hA0] <;> ring
  have hpay : q*(S-A) ≤ a^2/4 := by
    by_cases hsA : S ≤ A
    · exact (mul_nonpos_of_nonneg_of_nonpos hq0 (sub_nonpos.mpr hsA)).trans
        (by positivity)
    · have hSA : 0 ≤ S-A := sub_nonneg.mpr (lt_of_not_ge hsA).le
      have hu : u^2 ≤ a^2/4 := by dsimp [S] at hSA; linarith
      have ha2 : a^2 ≤ 1 := by
        nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
      have hh : (u+a)^2 ≤ 4 := by nlinarith [sq_nonneg (u-a)]
      have hb : q ≤ 1 := by
        dsimp [q]
        apply (div_le_iff₀ (by positivity : 0 < 2*A)).2
        linarith
      calc
        _ ≤ 1*(S-A) := mul_le_mul_of_nonneg_right hb hSA
        _ ≤ _ := by dsimp [S]; nlinarith [sq_nonneg u]
  have hinner : A-3/2*u^2-a*u-a^2/2 ≤ (1-q)*S := by
    calc
      _ = S-((u+a)^2/2+a^2/4) := by dsimp [S]; ring
      _ ≤ S-(q*A+q*(S-A)) := by rw [hc]; linarith only [hpay]
      _ = _ := by ring
  calc
    _ ≤ M*((1-q)*S) := mul_le_mul_of_nonneg_left hinner hM
    _ = (M*(1-q))*S := by ring
    _ ≤ B*S := mul_le_mul_of_nonneg_right hLoss hs0

#print axioms exact_score
#print axioms score_envelope

end Swarm.BBFM7.DiscreteBinomialCurvature
