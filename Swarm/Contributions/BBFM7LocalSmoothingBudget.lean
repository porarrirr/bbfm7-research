import Swarm.Contributions.BBFM7LooseInduction

open Polynomial BinaryShape BinaryResearch
namespace Swarm.BBFM7.LocalBudget
open Swarm.BBFM7.CrossBudget
open Swarm.BBFM7.LooseInduction

/-- On the body of the smoothing term, request a tighter local parameter.
This is a distinct unproved source-specific estimate, not a general
convolution closure property. -/
def smoothingParam (m k : ℕ) : ℤ :=
  if 2*m+2 ≤ k then (m : ℤ)+1 else 2*(m : ℤ)

lemma smoothingParam_pos (m k : ℕ) (hm : 49 ≤ m) :
    1 ≤ smoothingParam m k := by
  unfold smoothingParam
  split_ifs <;> omega

def BodySmoothingPC (m : ℕ) : Prop :=
  ∀ k : ℕ, 2*m+2 ≤ k → 2*k ≤ 2*center (2*m+2)-1 →
    PowerConcaveAt ((m : ℤ)+1) (intCoeff (smoothing (m+1)) ((k : ℤ)-1))
      (intCoeff (smoothing (m+1)) k)
      (intCoeff (smoothing (m+1)) ((k : ℤ)+1))

def BodyBudget (m : ℕ) : Prop :=
  ∀ k : ℕ, 2*k ≤ 2*center (2*m+2)-1 →
    let a := intCoeff (geom m) ((k : ℤ)-1)
    let b := intCoeff (geom m) k
    let c := intCoeff (geom m) ((k : ℤ)+1)
    let A := intCoeff (smoothing (m+1)) ((k : ℤ)-1)
    let B := intCoeff (smoothing (m+1)) k
    let C := intCoeff (smoothing (m+1)) ((k : ℤ)+1)
    0 ≤ a ∧ 0 < b ∧ 0 ≤ A ∧ 0 < B ∧
      LeftBudget (4*(m : ℤ)+1) (localParam (4*(m : ℤ)-3) a b c)
        (localParam (smoothingParam m k) A B C) a b A B

theorem residual_pc_of_bodyBudget (m : ℕ) (hm : 49 ≤ m)
    (hF : PowerConcave (4*(m : ℤ)-3) (geom m))
    (hG : PowerConcave (2*(m : ℤ)) (smoothing (m+1)))
    (hbody : BodySmoothingPC m) (hbudget : BodyBudget m) :
    PowerConcave (4*(m : ℤ)+1) (residual (2*m+2)) := by
  have hs := (strong_even (m+1) (by omega)).residualShape
  rw [show 2*(m+1)=2*m+2 by omega] at hs
  apply powerConcave_of_lower_half _ _ _ hs
  intro k hk
  obtain ⟨ha,hb,hA,hB,hbud⟩ := hbudget k hk
  have hg : PowerConcaveAt (smoothingParam m k)
      (intCoeff (smoothing (m+1)) ((k : ℤ)-1))
      (intCoeff (smoothing (m+1)) k)
      (intCoeff (smoothing (m+1)) ((k : ℤ)+1)) := by
    unfold smoothingParam
    split_ifs with h
    · exact hbody k h hk
    · exact hG k
  rw [residual_split, intCoeff_add, intCoeff_add, intCoeff_add]
  exact pc_add_of_adaptiveBudget _ _ _ _ _ _ _ _ _
    (by omega) (by omega) (smoothingParam_pos m k hm) ha hb hA hB (hF k) hg hbud

def BodyStep : Prop :=
  ∀ m : ℕ, 49 ≤ m → LoosePair m →
    PowerConcave (2*(m : ℤ)) (numB (m+1)) →
    PowerConcave (4*(m : ℤ)-3) (geom m) ∧ BodySmoothingPC m ∧ BodyBudget m

theorem pair_of_bodySteps
    (hbase : ∀ t : ℕ, 6 ≤ t → t ≤ 49 → LoosePair t)
    (hstep : BodyStep) : ∀ t : ℕ, 6 ≤ t → LoosePair t := by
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
    obtain ⟨hF,hbody,hbud⟩ := hstep m hm hprev hhalf
    have hR := residual_pc_of_bodyBudget m hm hF
      (smoothing_pc_loose m hm hhalf) hbody hbud
    have hS := source_pc_of_residual m hm _ (by omega) hR
    have hn : 2*m+2=2*t := by omega
    have hpR : 4*(m : ℤ)+1=4*(t : ℤ)-3 := by omega
    have hpS : 4*(m : ℤ)+1+1=4*(t : ℤ)-2 := by omega
    rw [hn,hpR] at hR
    rw [hn,hpS] at hS
    exact ⟨hS,hR⟩

/-- Conditional reduction with a non-refuted local budget, unlike the
global-parameter-only version. The body smoothing PC estimate and budget
are explicit hypotheses. -/
theorem conjecture_of_bodySteps
    (hbase : ∀ t : ℕ, 6 ≤ t → t ≤ 49 → LoosePair t)
    (hsmall : ∀ n : ℕ, 6 ≤ n → n < 12 → CoeffLogConcave (numB n))
    (hstep : BodyStep) : BBFM.RevisedConjecture7 := by
  intro n hn k hk
  by_cases hs : n < 12
  · exact hsmall n hn hs k hk
  · rw [numB_even_part n]
    have hp := (pair_of_bodySteps hbase hstep (n/2) (by omega)).1
    exact source_lc_of_pc _ (by omega) _ (by omega) hp k hk

end Swarm.BBFM7.LocalBudget
