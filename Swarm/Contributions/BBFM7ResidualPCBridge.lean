import BBFM.Binary.SourceCentralLC
import BBFM.Binary.RefinementSmoothing
import BBFM.Binary.LogConcavity.PowerConcavityReflection
import BBFM.Binary.GeometricLC

open Polynomial BinaryShape BinaryResearch

namespace Swarm.BBFM7.ResidualBridge

lemma monotone_concave_pc (p a b c : ℤ) (hp : 1 ≤ p) (hb : 0 ≤ b)
    (hab : a ≤ b) (hbc : b ≤ c) (hconc : a + c ≤ 2*b) :
    PowerConcaveAt p a b c := by
  have h1 := mul_nonneg (mul_nonneg (show 0 ≤ p by omega) hb)
    (show 0 ≤ 2*b-a-c by omega)
  have h2 := mul_nonneg (mul_nonneg (show 0 ≤ p-1 by omega)
    (sub_nonneg.mpr hab)) (sub_nonneg.mpr hbc)
  unfold PowerConcaveAt
  nlinarith only [h1, h2, power_defect_identity p a b c]

lemma peak_pc (p a b : ℤ) (hp : 0 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) :
    PowerConcaveAt p a b a := by
  have h0 := mul_nonneg (sub_nonneg.mpr hab) (add_nonneg (ha.trans hab) ha)
  have hd : 0 ≤ b^2-a^2 := by nlinarith only [h0]
  have h := mul_nonneg hp hd
  unfold PowerConcaveAt
  nlinarith only [h, sq_nonneg (b-a)]

lemma source_intCoeff_below (n : ℕ) (z : ℤ) (hz : z < (center n : ℤ)) :
    intCoeff (numB n) z = intCoeff ((1+X)*residual n) z := by
  by_cases hneg : z < 0
  · simp [intCoeff, not_le.mpr hneg]
  · have hzN : (z.toNat : ℤ) = z := by omega
    rw [← hzN, intCoeff_nat, intCoeff_nat]
    exact numB_coeff_off_center n z.toNat (by omega)

/-- The center perturbation causes no additional source power-concavity obligation
once residual power-concavity is known. -/
theorem sourcePC_of_residual (m : ℕ) (hm : 49 ≤ m)
    (hR : PowerConcave (2*(m : ℤ)) (residual (2*m+2))) :
    PowerConcave (2*(m : ℤ)+1) (numB (2*m+2)) := by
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
    0 ((2*c-1 : ℕ) : ℤ) (2*(m : ℤ)) (by omega) hRinterval hR
  change PowerConcave (2*(m : ℤ)+1) (numB n)
  apply powerConcave_of_lower_half _ _ (2*c) hS
  intro k hk
  have hkc : k ≤ c := by omega
  by_cases hlow : k+1 < c
  · rw [source_intCoeff_below n ((k : ℤ)-1) (by omega),
      source_intCoeff_below n k (by omega),
      source_intCoeff_below n ((k : ℤ)+1) (by omega)]
    exact hSmooth k
  · by_cases he : k=c
    · subst k
      rw [show (c : ℤ)-1=((c-1 : ℕ) : ℤ) by omega,
        show (c : ℤ)+1=((c+1 : ℕ) : ℤ) by omega,
        intCoeff_nat, intCoeff_nat, intCoeff_nat]
      have hr := hS.symm (c+1) (by omega)
      rw [show 2*c-(c+1)=c-1 by omega] at hr
      rw [hr]
      have hl := hS.mono (c-1) (by omega)
      rw [show c-1+1=c by omega] at hl
      exact peak_pc _ _ _ (by omega) (hS.nonneg _) hl
    · have he' : k=c-1 := by omega
      rw [he']
      have hlcast : ((c-1 : ℕ) : ℤ)-1=((c-2 : ℕ) : ℤ) := by omega
      have hrcast : ((c-1 : ℕ) : ℤ)+1=(c : ℤ) := by omega
      rw [hlcast, hrcast, intCoeff_nat, intCoeff_nat, intCoeff_nat]
      have hcurv := source_lower_central_concavity m hm
      change 0 ≤ curvature (numB n) ((c-1 : ℕ) : ℤ) at hcurv
      dsimp only [curvature] at hcurv
      rw [hlcast, hrcast, intCoeff_nat, intCoeff_nat, intCoeff_nat] at hcurv
      have hl := hS.mono (c-2) (by omega)
      rw [show c-2+1=c-1 by omega] at hl
      have hr := hS.mono (c-1) (by omega)
      rw [show c-1+1=c by omega] at hr
      exact monotone_concave_pc _ _ _ _ (by omega) (hS.nonneg _) hl hr (by omega)

/-- Increasing the power parameter is safe for a positive symmetric source. -/
theorem sourcePC_weaken (n : ℕ) (hn : 2 ≤ n) {p q : ℤ}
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

theorem sourceLC_of_sourcePC (n : ℕ) (hn : 2 ≤ n) (p : ℤ)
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

/-- The bilinear part of the power defect of a sum of triples. -/
def mixedDefect (p a b c A B C : ℤ) : ℤ :=
  p*(2*b*B-a*C-A*c)-(b-a)*(C-B)-(B-A)*(c-b)

def MixedPower (p : ℤ) (P Q : ℤ[X]) : Prop :=
  ∀ z : ℤ, 0 ≤ mixedDefect p
    (intCoeff P (z-1)) (intCoeff P z) (intCoeff P (z+1))
    (intCoeff Q (z-1)) (intCoeff Q z) (intCoeff Q (z+1))

lemma pcAt_add_of_mixed (p a b c A B C : ℤ)
    (hP : PowerConcaveAt p a b c) (hQ : PowerConcaveAt p A B C)
    (hM : 0 ≤ mixedDefect p a b c A B C) :
    PowerConcaveAt p (a+A) (b+B) (c+C) := by
  unfold PowerConcaveAt at hP hQ ⊢
  unfold mixedDefect at hM
  nlinarith only [hP, hQ, hM]

theorem pc_add_of_mixed (p : ℤ) (P Q : ℤ[X])
    (hP : PowerConcave p P) (hQ : PowerConcave p Q)
    (hM : MixedPower p P Q) : PowerConcave p (P+Q) := by
  intro z
  rw [intCoeff_add, intCoeff_add, intCoeff_add]
  exact pcAt_add_of_mixed p _ _ _ _ _ _ (hP z) (hQ z) (hM z)

/-- Quantitative margin of one triple. -/
def defect (p a b c : ℤ) : ℤ :=
  p*(b^2-a*c)-(b-a)*(c-b)

/-- The mixed defect is the sum of weighted individual margins minus a
nonnegative term measuring disagreement of the two adjacent ratios. -/
theorem mixedDefect_weighted_identity (p a b c A B C : ℤ) :
    mixedDefect p a b c A B C * (b+(p-1)*a) * (B+(p-1)*A) =
      (B+(p-1)*A)^2 * defect p a b c +
      (b+(p-1)*a)^2 * defect p A B C -
      p^2*(p-1)*(a*B-A*b)^2 := by
  unfold mixedDefect defect
  ring

/-- For positive middle coefficients this is an exact equivalent condition
for the cross term, stated without division. -/
theorem mixedDefect_nonneg_iff (p a b c A B C : ℤ)
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hb : 0 < b) (hB : 0 < B) :
    0 ≤ mixedDefect p a b c A B C ↔
      p^2*(p-1)*(a*B-A*b)^2 ≤
        (B+(p-1)*A)^2 * defect p a b c +
        (b+(p-1)*a)^2 * defect p A B C := by
  have hl : 0 < b+(p-1)*a :=
    add_pos_of_pos_of_nonneg hb (mul_nonneg (by omega) ha)
  have hr : 0 < B+(p-1)*A :=
    add_pos_of_pos_of_nonneg hB (mul_nonneg (by omega) hA)
  have he := mixedDefect_weighted_identity p a b c A B C
  constructor
  · intro h
    have hprod := mul_nonneg (mul_nonneg h hl.le) hr.le
    linarith only [he,hprod]
  · intro h
    have hprod : 0 ≤ mixedDefect p a b c A B C * (b+(p-1)*a) * (B+(p-1)*A) := by
      linarith only [he,h]
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hprod hr) hl

noncomputable def residualGeometric (m : ℕ) : ℤ[X] :=
  jump m * residual (2*m) +
    C ((-1 : ℤ)^center (2*m) * amplitude (2*m)) *
      X^center (2*m) * correction m

noncomputable def residualSmoothing (m : ℕ) : ℤ[X] :=
  (1+X)^(2*m+1) * (numB (m+1)).comp (X^2)

lemma residual_split (m : ℕ) :
    residual (2*m+2) = residualGeometric m + residualSmoothing m := by
  rw [residual_recurrence]
  unfold residualGeometric residualSmoothing
  ring

theorem residual_smoothingPC (m : ℕ) (hm : 1 ≤ m)
    (hhalf : PowerConcave (m : ℤ) (numB (m+1))) :
    PowerConcave (2*(m : ℤ)) (residualSmoothing m) := by
  have h := extended_refinement_powerConcave (numB (m+1)) (2*center (m+1))
    m (2*m+1) hm (by have := center_degree_lower (m+1); omega) (by omega)
    (numB_shape (m+1) (by omega))
    (numB_coeff_pos (m+1) (by omega) 0 (by omega)) hhalf
  have he : ((2*m+1 : ℕ) : ℤ)-1=2*(m : ℤ) := by omega
  rw [he] at h
  exact h

def PairPC (t : ℕ) : Prop :=
  PowerConcave (2*(t : ℤ)-1) (numB (2*t)) ∧
  PowerConcave (2*(t : ℤ)-2) (residual (2*t))

/-- Only the geometric residual and its mixed defect remain in the inductive step.
This is an explicit hypothesis, not an established result. -/
def ResidualStep : Prop :=
  ∀ m : ℕ, 49 ≤ m → PairPC m →
    PowerConcave (m : ℤ) (numB (m+1)) →
    PowerConcave (2*(m : ℤ)) (residualGeometric m) ∧
    MixedPower (2*(m : ℤ)) (residualGeometric m) (residualSmoothing m)

theorem pairPC_of_residualSteps
    (hbase : ∀ t : ℕ, 6 ≤ t → t ≤ 49 → PairPC t)
    (hstep : ResidualStep) : ∀ t : ℕ, 6 ≤ t → PairPC t := by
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
    have hhalf : PowerConcave (m : ℤ) (numB (m+1)) := by
      rw [numB_even_part (m+1)]
      exact sourcePC_weaken (2*((m+1)/2)) (by omega) (by omega) (by omega) hhalf0
    obtain ⟨hG,hM⟩ := hstep m hm hprev hhalf
    have hR : PowerConcave (2*(m : ℤ)) (residual (2*m+2)) := by
      rw [residual_split]
      exact pc_add_of_mixed _ _ _ hG (residual_smoothingPC m (by omega) hhalf) hM
    have hS := sourcePC_of_residual m hm hR
    have hn : 2*m+2=2*t := by omega
    have hpR : 2*(m : ℤ)=2*(t : ℤ)-2 := by omega
    have hpS : 2*(m : ℤ)+1=2*(t : ℤ)-1 := by omega
    rw [hn,hpR] at hR
    rw [hn,hpS] at hS
    exact ⟨hS,hR⟩

/-- Explicit sufficient conditions for the fixed conjecture. The two residual
obligations and finite quantitative bases are still to be established. -/
theorem conditional_full_conjecture
    (hbase : ∀ t : ℕ, 6 ≤ t → t ≤ 49 → PairPC t)
    (hsmall : ∀ n : ℕ, 6 ≤ n → n < 12 → CoeffLogConcave (numB n))
    (hstep : ResidualStep) : CorrectedBinaryLogConcavity := by
  intro n hn
  by_cases hs : n < 12
  · exact hsmall n hn hs
  · rw [numB_even_part n]
    have hp := (pairPC_of_residualSteps hbase hstep (n/2) (by omega)).1
    exact sourceLC_of_sourcePC _ (by omega) _ (by omega) hp

end Swarm.BBFM7.ResidualBridge
