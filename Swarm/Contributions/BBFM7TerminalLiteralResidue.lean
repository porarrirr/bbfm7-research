import Swarm.Contributions.BBFM7TerminalResidueMixture
import Swarm.Contributions.BBFM7ReverseCarryCut

/-! Source specialization of the finite terminal mixture. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.TerminalResidueMixture
open FiniteGeometricCompletion
noncomputable section

open PositiveCarryResidue ReverseCarryCut

def forcedCount (h : ℕ) (eps a : ℕ → ℕ) : ℕ :=
  ∑ j ∈ range (h+1), forced eps a j

theorem forcedCount_le (h : ℕ) (eps a : ℕ → ℕ) :
    forcedCount h eps a≤h+1 := by
  unfold forcedCount
  calc
    _ ≤ ∑ j ∈ range (h+1), 1 := by
      apply sum_le_sum
      intro j _
      cases j with
      | zero => simp [forced]
      | succ j =>
        unfold forced carryBit
        by_cases hc : a j ≤ 2*a (j+1)+eps j
        · simp [hc]
        · simp [hc]
    _ = _ := by simp

def actualRatio (z : ℝ) (i : ℕ) : ℝ :=
  LiteralDyadicPaths.tiltRatio z (2^i)

lemma actualRatio_good (z : ℝ) (hz : 0<z) (i : ℕ) :
    0<actualRatio z i ∧ actualRatio z i<1 := by
  unfold actualRatio LiteralDyadicPaths.tiltRatio
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).2
    rw [Nat.mul_comm 2 (2^i), pow_mul]
    nlinarith only [pow_pos hz (2^i)]

lemma smallPow (r : ℝ) (h0 : 0<r) (h1 : r<1) (d : ℕ) (hd : 0<d) :
    0<r^d ∧ r^d<1 := by
  have aux : ∀ k : ℕ, r^k≤1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc
        _ ≤ 1*r := mul_le_mul_of_nonneg_right ih h0.le
        _ ≤ 1 := by simpa using h1.le
  constructor
  · exact pow_pos h0 _
  · cases d with
    | zero => omega
    | succ d =>
      rw [pow_succ]
      calc
        _ ≤ 1*r := mul_le_mul_of_nonneg_right (aux d) h0.le
        _ < 1 := by simpa using h1

lemma smallProd (s : Finset ℕ) (r : ℕ → ℝ)
    (hr : ∀ i, 0<r i ∧ r i<1) :
    0<(∏ i ∈ s, r i) ∧ (∏ i ∈ s, r i)≤1 ∧
      (s.Nonempty → (∏ i ∈ s, r i)<1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine ⟨mul_pos (hr i).1 ih.1,?_,?_⟩
    · calc
        _ ≤ r i*1 := mul_le_mul_of_nonneg_left ih.2.1 (hr i).1.le
        _ ≤ 1 := by simpa using (hr i).2.le
    · intro _
      calc
        _ ≤ r i*1 := mul_le_mul_of_nonneg_left ih.2.1 (hr i).1.le
        _ < 1 := by simpa using (hr i).2

lemma actualSuffixRatio_good (z : ℝ) (hz : 0<z) (h j : ℕ) (hj : j≤h) :
    0<suffixRatio h (actualRatio z) j ∧ suffixRatio h (actualRatio z) j<1 := by
  unfold suffixRatio
  let s := (range (h+1)).filter (fun i => j ≤ i)
  have hh : s.Nonempty := ⟨j,by
    simp only [s,mem_filter,mem_range]
    exact ⟨by omega,le_rfl⟩⟩
  have hp := smallProd s (fun i => actualRatio z i^radix h i)
    (fun i => smallPow _ (actualRatio_good z hz i).1
      (actualRatio_good z hz i).2 _ (radix_pos h i))
  exact ⟨hp.1,hp.2.2 hh⟩

def literalIncrements (z : ℝ) (h : ℕ) (B : ℕ → ℝ) : List (ℝ×ℝ) :=
  (List.range (h+1)).map (fun j => (suffixRatio h (actualRatio z) j,suffixScore h B j))

lemma good_of_mem (rs : List (ℝ×ℝ))
    (hr : ∀ r ∈ rs, 0≤r.1 ∧ r.1<1 ∧ 0≤r.2) : Good rs := by
  induction rs with
  | nil => exact True.intro
  | cons r rs ih =>
    have h := hr r (by simp)
    exact ⟨h.1,h.2.1,h.2.2,ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))⟩

theorem literalIncrements_good (z : ℝ) (hz : 0<z) (h : ℕ)
    (B : ℕ → ℝ) (hB : ∀ i, 0≤B i) :
    Good (literalIncrements z h B) := by
  apply good_of_mem
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  have hj' := List.mem_range.mp hj
  have hp := actualSuffixRatio_good z hz h j (by omega)
  refine ⟨hp.1.le,hp.2,?_⟩
  change 0≤∑ i ∈ (range (h+1)).filter (fun i => j ≤ i), B i*(radix h i : ℝ)
  exact sum_nonneg (fun i _ => mul_nonneg (hB i) (Nat.cast_nonneg (α:=ℝ) _))

lemma literalResidue_nonneg (z : ℝ) (hz : 0<z) (h : ℕ) (eps a : ℕ → ℕ) :
    0≤residueWeight h (actualRatio z) eps a := by
  unfold residueWeight
  apply mul_nonneg
  · exact prod_nonneg (fun i _ => pow_nonneg (actualRatio_good z hz i).1.le _)
  · apply prod_nonneg
    intro j hj
    exact pow_nonneg (actualSuffixRatio_good z hz h j (by
      have hh := mem_range.mp hj
      omega)).1.le _

/-- Literal source continuation at its real tilt ratios and exact binary
parities. The finite raw increment recurrence uses the same terminal
completion in the payoff and normalizer. Its upper comparison is reduced
only to cumulative residue prefix bounds, independently of the row size.
The coordinate reindexing of jointExpect is a separate integration step. -/
theorem literal_terminal_payment {α : Type*} (s : Finset α)
    (a : α → ℕ → ℕ) (m h tail : ℕ) (z : ℝ) (hz : 0<z)
    (B : ℕ → ℝ) (hB : ∀ i, 0≤B i)
    (F : ℝ → ℝ) (hF : Monotone F) (A : ℝ) :
    let eps := fun i : ℕ => (m/2^i)%2
    let c := fun j => forcedCount h eps (a j)
    let w := fun j => residueWeight h (actualRatio z) eps (a j)
    let x := fun j => residueScore h B eps (a j)
    let rs := literalIncrements z h B
    let G := literalSuffix (LiteralDyadicPaths.tiltRatio z) tail (m/2^h) (2^(h+1))
    let K := m/2^h+1
    (∀ j≤h+1, (∑ u ∈ s.filter (fun u => c u≤j),
      w u*(score K rs F (x u)-A))≤0) →
    (∑ u ∈ s, w u*raw K rs (fun i y => G i*F y) (c u) (x u))≤
      A*(∑ u ∈ s, w u*raw K rs (fun i _ => G i) (c u) (x u)) := by
  intro eps c w x rs G K hpre
  apply raw_mixture s c (h+1) K K (fun u _ => forcedCount_le h eps (a u)) le_rfl
    w x (fun u _ => literalResidue_nonneg z hz h eps (a u))
    rs (literalIncrements_good z hz h B hB)
    G F
  · exact literalSuffix_antitone _ (LiteralDyadicPaths.tiltRatio_nonneg z hz.le) _ _ _
  · exact literalSuffix_nonneg _ (LiteralDyadicPaths.tiltRatio_nonneg z hz.le) _ _ _
  · intro i hi
    have hh : ¬i≤m/2^h := by
      have hi' : m/2^h+1 ≤ i := hi
      omega
    change literalSuffix _ tail (m/2^h) _ i=0
    rw [literalSuffix, ite_eq_right hh]
  · exact hF
  · exact hpre

end

#print axioms literal_terminal_payment

end Swarm.BBFM7.TerminalResidueMixture
