import Swarm.Contributions.BBFM7CrossBudget

open Polynomial BinaryShape BinaryResearch

namespace Swarm.BBFM7.LooseInduction
open Swarm.BBFM7.CrossBudget

lemma pc_of_concave (p a b c : ℤ) (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+c ≤ 2*b) :
    PowerConcaveAt p a b c := by
  have hlc := concavity_implies_turan b a c ha hc h
  have h1 := mul_nonneg hb (show 0 ≤ 2*b-a-c by omega)
  have h2 := mul_nonneg (show 0 ≤ p-1 by omega)
    (show 0 ≤ b^2-a*c by omega)
  unfold PowerConcaveAt
  nlinarith only [h1,h2]

lemma intCoeff_source_below (n : ℕ) (z : ℤ) (hz : z < (center n : ℤ)) :
    intCoeff (numB n) z = intCoeff ((1+X)*residual n) z := by
  by_cases hneg : z < 0
  · simp [intCoeff, not_le.mpr hneg]
  · have hzN : (z.toNat : ℤ) = z := by omega
    rw [← hzN, intCoeff_nat, intCoeff_nat]
    exact numB_coeff_off_center n z.toNat (by omega)

/-- The residual-to-source implication is valid at every power parameter,
not just the original parameter tied to the source index. -/
theorem source_pc_of_residual (m : ℕ) (hm : 49 ≤ m) (p : ℤ) (hp : 1 ≤ p)
    (hR : PowerConcave p (residual (2*m+2))) :
    PowerConcave (p+1) (numB (2*m+2)) := by
  let n := 2*m+2
  let c := center n
  have hn : 100 ≤ n := by dsimp [n]; omega
  have hc : 2 ≤ c := by
    have h := center_window n (by omega)
    dsimp [c]
    omega
  have hS : HasShape (numB n) (2*c) := numB_shape n (by omega)
  have hn_eq : 2*(m+1)=n := by dsimp [n]; omega
  have hRshape := (strong_even (m+1) (by omega)).residualShape
  rw [hn_eq] at hRshape
  have hRzero : 0 < (residual n).coeff 0 := by
    rw [← hn_eq]
    exact residual_coeff_pos_even (m+1) (by omega) 0 (by omega)
  have hRinterval := shape_interval_positive (residual n) (2*c-1) hRshape hRzero
  have hSmooth := BinaryPowerClosure.bernoulli_polynomial_pc (residual n)
    0 ((2*c-1 : ℕ) : ℤ) p hp hRinterval hR
  change PowerConcave (p+1) (numB n)
  apply powerConcave_of_lower_half _ _ (2*c) hS
  intro k hk
  have hkc : k ≤ c := by omega
  by_cases hlow : k+1 < c
  · rw [intCoeff_source_below n ((k : ℤ)-1) (by omega),
      intCoeff_source_below n k (by omega),
      intCoeff_source_below n ((k : ℤ)+1) (by omega)]
    exact hSmooth k
  · have hconc : intCoeff (numB n) ((k : ℤ)-1) +
        intCoeff (numB n) ((k : ℤ)+1) ≤ 2*intCoeff (numB n) k := by
      by_cases he : k=c
      · subst k
        rw [show (c : ℤ)-1=((c-1 : ℕ) : ℤ) by omega,
          show (c : ℤ)+1=((c+1 : ℕ) : ℤ) by omega,
          intCoeff_nat, intCoeff_nat, intCoeff_nat]
        have hs := hS.symm (c+1) (by omega)
        rw [show 2*c-(c+1)=c-1 by omega] at hs
        rw [hs]
        have h := hS.mono (c-1) (by omega)
        rw [show c-1+1=c by omega] at h
        omega
      · have he' : k=c-1 := by omega
        rw [he']
        have hh := source_lower_central_concavity m hm
        change 0 ≤ curvature (numB n) ((c-1 : ℕ) : ℤ) at hh
        unfold curvature at hh
        omega
    exact pc_of_concave _ _ _ _ (by omega)
      (intCoeff_nonneg _ hS.nonneg _) (intCoeff_nonneg _ hS.nonneg _)
      (intCoeff_nonneg _ hS.nonneg _) hconc

theorem source_pc_weaken (n : ℕ) (hn : 2 ≤ n) {p q : ℤ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hpc : PowerConcave p (numB n)) :
    PowerConcave q (numB n) := by
  have hs := numB_shape n hn
  apply powerConcave_of_lower_half q _ (2*center n) hs
  intro k hk
  have ha := intCoeff_nonneg (numB n) hs.nonneg ((k : ℤ)-1)
  have hc := intCoeff_nonneg (numB n) hs.nonneg ((k : ℤ)+1)
  have hb : 0 < intCoeff (numB n) k := by
    rw [intCoeff_nat]
    exact numB_coeff_pos n hn k (by omega)
  exact powerConcaveAt_mono p q _ _ _ hpq
    (powerConcaveAt_logconcave p _ _ _ hp ha hb hc (hpc k)) (hpc k)

theorem source_lc_of_pc (n : ℕ) (hn : 2 ≤ n) (p : ℤ)
    (hp : 1 ≤ p) (hpc : PowerConcave p (numB n)) :
    CoeffLogConcave (numB n) := by
  intro k hk
  by_cases hout : 2*center n < k
  · rw [numB_support n (k+1) (by omega), mul_zero]
    positivity
  · have h := hpc (k : ℤ)
    rw [show (k : ℤ)-1=((k-1 : ℕ) : ℤ) by omega,
      show (k : ℤ)+1=((k+1 : ℕ) : ℤ) by omega,
      intCoeff_nat, intCoeff_nat, intCoeff_nat] at h
    exact powerConcaveAt_logconcave p _ _ _ hp
      (numB_nonneg n _) (numB_coeff_pos n hn k (by omega)) (numB_nonneg n _) h

/-- A relaxed invariant: for source index n=2t the two parameters are
2n-2 and 2n-3, leaving substantial slack at every smoothing step. -/
def LoosePair (t : ℕ) : Prop :=
  PowerConcave (4*(t : ℤ)-2) (numB (2*t)) ∧
  PowerConcave (4*(t : ℤ)-3) (residual (2*t))

def AdaptiveBudget (p q r : ℤ) (P Q : ℤ[X]) (d : ℕ) : Prop :=
  ∀ k : ℕ, 2*k ≤ d →
    let a := intCoeff P ((k : ℤ)-1)
    let b := intCoeff P k
    let c := intCoeff P ((k : ℤ)+1)
    let A := intCoeff Q ((k : ℤ)-1)
    let B := intCoeff Q k
    let C := intCoeff Q ((k : ℤ)+1)
    0 ≤ a ∧ 0 < b ∧ 0 ≤ A ∧ 0 < B ∧
      LeftBudget p (localParam q a b c) (localParam r A B C) a b A B

/-- The proposed induction step uses the full-sum budget; a separate mixed
power-concavity premise is unnecessary. The geometric bound and the adaptive
budget are still research obligations (the latter needs strengthening at
some large dyadic parameters). -/
def LooseStep : Prop :=
  ∀ m : ℕ, 49 ≤ m → LoosePair m →
    PowerConcave (2*(m : ℤ)) (numB (m+1)) →
    PowerConcave (4*(m : ℤ)-3) (geom m) ∧
    AdaptiveBudget (4*(m : ℤ)+1) (4*(m : ℤ)-3) (2*(m : ℤ))
      (geom m) (smoothing (m+1)) (2*center (2*m+2)-1)

theorem loose_pair_of_steps
    (hbase : ∀ t : ℕ, 6 ≤ t → t ≤ 49 → LoosePair t)
    (hstep : LooseStep) : ∀ t : ℕ, 6 ≤ t → LoosePair t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases hsmall : t ≤ 49
    · exact hbase t ht hsmall
    let m := t-1
    have hmt : m+1=t := by dsimp [m]; omega
    have hm : 49 ≤ m := by omega
    have hprev := ih m (by omega) (by omega)
    have hhalf0 := (ih ((m+1)/2) (by omega) (by omega)).1
    have hhalf : PowerConcave (2*(m : ℤ)) (numB (m+1)) := by
      rw [numB_even_part (m+1)]
      exact source_pc_weaken _ (by omega) (by omega) (by omega) hhalf0
    obtain ⟨hF,hbud⟩ := hstep m hm hprev hhalf
    have hR : PowerConcave (4*(m : ℤ)+1) (residual (2*m+2)) :=
      residual_pc_of_budget m hm _ _ _ (by omega) (by omega) (by omega)
        hF (smoothing_pc_loose m hm hhalf) hbud
    have hS := source_pc_of_residual m hm _ (by omega) hR
    have hn : 2*m+2=2*t := by omega
    have hpR : 4*(m : ℤ)+1=4*(t : ℤ)-3 := by omega
    have hpS : 4*(m : ℤ)+1+1=4*(t : ℤ)-2 := by omega
    rw [hn,hpR] at hR
    rw [hn,hpS] at hS
    exact ⟨hS,hR⟩

theorem conjecture_of_loose_steps
    (hbase : ∀ t : ℕ, 6 ≤ t → t ≤ 49 → LoosePair t)
    (hsmall : ∀ n : ℕ, 6 ≤ n → n < 12 → CoeffLogConcave (numB n))
    (hstep : LooseStep) : BBFM.RevisedConjecture7 := by
  intro n hn k hk
  by_cases hs : n < 12
  · exact hsmall n hn hs k hk
  · rw [numB_even_part n]
    have hp := (loose_pair_of_steps hbase hstep (n/2) (by omega)).1
    exact source_lc_of_pc _ (by omega) _ (by omega) hp k hk

end Swarm.BBFM7.LooseInduction
