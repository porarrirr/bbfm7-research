import Swarm.Contributions.BBFM7FiniteGeometricCompletion
import Swarm.Contributions.BBFM7ReverseCarryCut

/-!
Exact finite comparison for a terminal-cutoff-weighted carry residue law.
The terminal completion is never replaced by an assumed independent lag law.
Its reweighting of the residue distribution is an antitone function of the
total forced carry count. Partial sums at each possible count suffice.
-/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.TerminalResidueMixture
open FiniteGeometricCompletion

noncomputable section

lemma layer_sum (g : ℕ → ℝ) (n c : ℕ) (hc : c ≤ n) :
    g c = g n+∑ j ∈ range n, if c≤j then g j-g (j+1) else 0 := by
  induction n generalizing c with
  | zero =>
    have he : c=0 := by omega
    subst c
    simp
  | succ n ih =>
    by_cases h : c≤n
    · rw [Finset.sum_range_succ, if_pos h]
      linarith only [ih c h]
    · have he : c=n+1 := by omega
      subst c
      have hz : (∑ j ∈ range n,
          if n+1≤j then g j-g (j+1) else 0)=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj' := mem_range.mp hj
        rw [if_neg (by omega : ¬n+1≤j)]
      rw [hz, add_zero]

/-- An arbitrary finite family, grouped by a natural count. A decreasing
nonnegative multiplier preserves every bound certified on all cumulative
count classes. The payoff need not be monotone in the class itself. -/
theorem prefix_payment {α : Type*} (s : Finset α) (c : α → ℕ) (n : ℕ)
    (hc : ∀ a ∈ s, c a≤n) (d : α → ℝ) (g : ℕ → ℝ)
    (hg : Antitone g) (hg0 : 0≤g n)
    (hpre : ∀ j≤n, (∑ a ∈ s.filter (fun a => c a≤j), d a)≤0) :
    (∑ a ∈ s, d a*g (c a))≤0 := by
  classical
  have hs : s.filter (fun a => c a≤n)=s := by
    ext a
    simp only [mem_filter]
    exact ⟨And.left, fun ha => ⟨ha,hc a ha⟩⟩
  have hd : (∑ a ∈ s, d a)≤0 := by
    have h := hpre n le_rfl
    rwa [hs] at h
  have he : (∑ a ∈ s, d a*g (c a)) =
      (∑ a ∈ s, d a)*g n +
        ∑ j ∈ range n, (∑ a ∈ s.filter (fun a => c a≤j), d a)*(g j-g (j+1)) := by
    calc
      _ = ∑ a ∈ s, (d a*g n+
          ∑ j ∈ range n, if c a≤j then d a*(g j-g (j+1)) else 0) := by
        apply sum_congr rfl
        intro a ha
        rw [layer_sum g n (c a) (hc a ha), mul_add, Finset.mul_sum]
        congr 1
        apply sum_congr rfl
        intro j _
        by_cases h : c a≤j <;> simp [h]
      _ = (∑ a ∈ s, d a)*g n+
          ∑ a ∈ s, ∑ j ∈ range n, if c a≤j then d a*(g j-g (j+1)) else 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        congr 1
        apply sum_congr rfl
        intro j _
        rw [← Finset.sum_filter, Finset.sum_mul]
  rw [he]
  apply add_nonpos (mul_nonpos_of_nonpos_of_nonneg hd hg0)
  apply sum_nonpos
  intro j hj
  have hj' := mem_range.mp hj
  exact mul_nonpos_of_nonpos_of_nonneg (hpre j hj'.le)
    (sub_nonneg.mpr (hg (Nat.le_succ j)))

theorem mixture_payment {α : Type*} (s : Finset α) (c : α → ℕ) (n : ℕ)
    (hc : ∀ a ∈ s, c a≤n) (w f : α → ℝ) (g : ℕ → ℝ) (A : ℝ)
    (hg : Antitone g) (hg0 : 0≤g n)
    (hpre : ∀ j≤n,
      (∑ a ∈ s.filter (fun a => c a≤j), w a*(f a-A))≤0) :
    (∑ a ∈ s, w a*g (c a)*f a)≤A*(∑ a ∈ s, w a*g (c a)) := by
  have h := prefix_payment s c n hc (fun a => w a*(f a-A)) g hg hg0 hpre
  have he : (∑ a ∈ s, w a*(f a-A)*g (c a)) =
      (∑ a ∈ s, w a*g (c a)*f a)-A*(∑ a ∈ s, w a*g (c a)) := by
    have hp (a : α) : w a*(f a-A)*g (c a) =
        w a*g (c a)*f a-A*(w a*g (c a)) := by ring
    simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [he] at h
  exact sub_nonpos.mp h

/-- Finite source-completion bound before cancellation of the common
normalizer. The same G is used in both numerator and denominator. -/
theorem completed_mixture {α : Type*} (s : Finset α) (c : α → ℕ)
    (n K : ℕ) (hc : ∀ a ∈ s, c a≤n)
    (w x : α → ℝ) (hw : ∀ a ∈ s, 0≤w a)
    (rs : List (ℝ×ℝ)) (hr : Good rs)
    (G : ℕ → ℝ) (F : ℝ → ℝ) (hG : Antitone G)
    (hG0 : ∀ i, 0≤G i) (hF : Monotone F) (A : ℝ)
    (hpre : ∀ j≤n,
      (∑ a ∈ s.filter (fun a => c a≤j),
        w a*(score K rs F (x a)-A))≤0) :
    (∑ a ∈ s, w a*joint K rs (fun i y => G i*F y) (c a) (x a))≤
      A*(∑ a ∈ s, w a*count K rs G (c a)) := by
  have h := mixture_payment s c n hc w (fun a => score K rs F (x a))
    (count K rs G) A (count_antitone_all K rs hr G hG)
    (count_nonneg K rs hr G hG0 n) hpre
  apply le_trans _ h
  apply sum_le_sum
  intro a ha
  calc
    _ ≤ w a*(count K rs G (c a)*score K rs F (x a)) :=
      mul_le_mul_of_nonneg_left
        (product_assoc K rs hr G F hG hF (c a) (x a)) (hw a ha)
    _ = _ := by ring

/-- No asymptotic or infinite-law limit. Any K beyond the actual terminal
capacity works. Both artificial tail atoms vanish in the actual measure.
All finite normalized source-completion payoffs follow by cancellation. -/
theorem raw_mixture {α : Type*} (s : Finset α) (c : α → ℕ) (n K L : ℕ)
    (hc : ∀ a ∈ s, c a≤n) (hK : L≤K)
    (w x : α → ℝ) (hw : ∀ a ∈ s, 0≤w a)
    (rs : List (ℝ×ℝ)) (hr : Good rs)
    (G : ℕ → ℝ) (F : ℝ → ℝ)
    (hG : Antitone G) (hG0 : ∀ i, 0≤G i)
    (hz : ∀ i, L≤i → G i=0) (hF : Monotone F) (A : ℝ)
    (hpre : ∀ j≤n,
      (∑ a ∈ s.filter (fun a => c a≤j),
        w a*(score K rs F (x a)-A))≤0) :
    (∑ a ∈ s, w a*raw K rs (fun i y => G i*F y) (c a) (x a))≤
      A*(∑ a ∈ s, w a*raw K rs (fun i _ => G i) (c a) (x a)) := by
  have h := completed_mixture s c n K hc w x hw rs hr G F hG hG0 hF A hpre
  have hzero (i : ℕ) (y : ℝ) (hi : L≤i) : G i*F y=0 := by
    rw [hz i hi, zero_mul]
  have h1 : (∑ a ∈ s, w a*joint K rs (fun i y => G i*F y) (c a) (x a)) =
      normalizer rs*(∑ a ∈ s, w a*raw K rs
        (fun i y => G i*F y) (c a) (x a)) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    rw [product_eq_raw K rs L _ hzero hK]
    ring
  have h2 : (∑ a ∈ s, w a*count K rs G (c a)) =
      normalizer rs*(∑ a ∈ s, w a*raw K rs
        (fun i _ => G i) (c a) (x a)) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    rw [← joint_count K rs G (c a) (x a),
      product_eq_raw K rs L _ (fun i _ hi => hz i hi) hK]
    ring
  rw [h1,h2] at h
  apply (mul_le_mul_iff_of_pos_left (normalizer_pos rs hr)).mp
  calc
    _ ≤ _ := h
    _ = _ := by ring

/-- Algebraic signed payments. The first one is monotone on nonnegative
scores and bounds the adverse part of the squared shift. The second
one avoids a square-root theorem: choose a positive directed t. -/
def adverseSquare (S x : ℝ) : ℝ := max 0 (x*(x-2*S))

theorem adverseSquare_mono (S : ℝ) (hS : 0≤S) :
    MonotoneOn (adverseSquare S) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0≤x := hx
  have hy0 : 0≤y := hy
  unfold adverseSquare
  by_cases h : x≤2*S
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hx0 (sub_nonpos.mpr h))]
    exact le_max_left _ _
  · have hs : 0≤y+x-2*S := by linarith
    have hprod := mul_nonneg (sub_nonneg.mpr hxy) hs
    apply max_le (le_max_left _ _)
    exact (show x*(x-2*S)≤y*(y-2*S) by nlinarith only [hprod]).trans
      (le_max_right _ _)

theorem adverseSquare_le (S x c : ℝ) (hx : 0≤x) (hc : 0≤c) (hcs : c≤S) :
    adverseSquare S x≤(x-c)^2 := by
  unfold adverseSquare
  apply max_le (sq_nonneg _)
  nlinarith only [sq_nonneg c, mul_nonneg (sub_nonneg.mpr hcs) hx]

theorem positivePart_le_quadratic (y t : ℝ) (ht : 0<t) :
    max 0 y≤(y+t)^2/(4*t) := by
  apply max_le (div_nonneg (sq_nonneg _) (by positivity))
  apply (le_div_iff₀ (show 0<4*t by positivity)).2
  nlinarith only [sq_nonneg (y-t)]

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
        split <;> omega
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
  let s := (range (h+1)).filter (fun i => j≤i)
  have hh : s.Nonempty := ⟨j,by
    simp only [s,mem_filter,mem_range,le_refl,and_true]
    omega⟩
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
  unfold suffixScore
  exact sum_nonneg (fun i _ => mul_nonneg (hB i) (by positivity))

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
      change m/2^h+1≤i at hi
      omega
    change literalSuffix _ tail (m/2^h) _ i=0
    rw [literalSuffix, if_neg hh]
  · exact hF
  · exact hpre

end

#print axioms prefix_payment
#print axioms raw_mixture
#print axioms literal_terminal_payment

end Swarm.BBFM7.TerminalResidueMixture
