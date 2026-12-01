import Swarm.Contributions.BBFM7LiteralJointPrefix
import Swarm.Contributions.BBFM7ReverseCarryCut

/-! Finite support and exact flattening of the literal prefix law. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.LiteralJointPrefix
open SourcePathKernel.JointMoments.AggregateLoss
open PositiveCarryResidue ReverseCarryCut

noncomputable section

local instance : DecidableEq (ℕ → ℕ) := Classical.decEq _

/-- The finite union of different first coordinates is disjoint, even when
two tails have the same remaining coordinates. -/
theorem sum_cons_union (s : Finset ℕ) (tag : ℕ → ℕ)
    (S : ℕ → Finset (ℕ → ℕ)) (f : (ℕ → ℕ) → ℝ)
    (ht : Set.InjOn tag (↑s : Set ℕ)) :
    (∑ l ∈ s.biUnion (fun j => (S j).image (consLag (tag j))), f l) =
      ∑ j ∈ s, ∑ l ∈ S j, f (consLag (tag j) l) := by
  classical
  rw [Finset.sum_biUnion]
  · apply sum_congr rfl
    intro j _
    rw [Finset.sum_image]
    intro x _ y _ he
    funext i
    exact congrFun he (i+1)
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro l hli hlj
    obtain ⟨x, _, hx⟩ := mem_image.mp hli
    obtain ⟨y, _, hy⟩ := mem_image.mp hlj
    have he := congrFun (hx.trans hy.symm) 0
    exact hij (ht hi hj he)

/-- Finite rectangular functions with all unrepresented indices zero. -/
def box : ℕ → (ℕ → ℕ) → Finset (ℕ → ℕ)
  | 0, _ => {fun _ => 0}
  | d+1, K => (range (K 0)).biUnion
      (fun j => (box d (fun i => K (i+1))).image (consLag j))

theorem mem_box_iff (d : ℕ) (K l : ℕ → ℕ) :
    l ∈ box d K ↔
      (∀ i<d, l i<K i) ∧ (∀ i, d ≤ i → l i = 0) := by
  induction d generalizing K l with
  | zero =>
    constructor
    · intro hl
      have he : l=(fun _ => 0) := mem_singleton.mp hl
      subst l
      simp
    · intro hl
      apply mem_singleton.mpr
      funext i
      exact hl.2 i (Nat.zero_le _)
  | succ d ih =>
    rw [box, mem_biUnion]
    constructor
    · rintro ⟨j,hj,ht⟩
      obtain ⟨tail,ht,heq⟩ := mem_image.mp ht
      rw [← heq]
      have hh := (ih (fun i => K (i+1)) tail).1 ht
      constructor
      · intro i hi
        cases i with
        | zero => exact mem_range.mp hj
        | succ i => exact hh.1 i (by omega)
      · intro i hi
        cases i with
        | zero => omega
        | succ i => exact hh.2 i (by omega)
    · intro hl
      refine ⟨l 0,mem_range.mpr (hl.1 0 (by omega)),?_⟩
      apply mem_image.mpr
      refine ⟨fun i => l (i+1),?_,?_⟩
      · apply (ih (fun i => K (i+1)) _).2
        exact ⟨fun i hi => hl.1 (i+1) (by omega),
          fun i hi => hl.2 (i+1) (by omega)⟩
      · funext i
        cases i <;> rfl

/-- Each source prefix path is recorded once by its actual retained
indices. The first lag is m-j, where j is the retained root index. -/
def lagSet : ℕ → ℕ → ℕ → Finset (ℕ → ℕ)
  | 0, _, _ => {fun _ => 0}
  | d+1, m, a => (range (a+1)).biUnion
      (fun j => (lagSet d (m/2) (j/2)).image (consLag (m-j)))

def LagOK (d m a : ℕ) (l : ℕ → ℕ) : Prop :=
  (∀ i<d, l i≤m/2^i) ∧
  (∀ i, i+1<d → l i≤2*l (i+1)+(m/2^i)%2) ∧
  (0<d → m-a≤l 0) ∧
  (∀ i, d ≤ i → l i = 0)

lemma dyadic_div (m i : ℕ) : m/2^(i+1)=(m/2)/2^i := by
  rw [pow_succ', Nat.div_div_eq_div_mul]

lemma half_sub_le (m j r : ℕ) (hj : j ≤ m) (h : m-j ≤ 2*r + m%2) :
    m/2 - j/2 ≤ r := by
  omega

lemma sub_le_of_half_sub_le (m j r : ℕ) (hj : j ≤ m) (h : m/2 - j/2 ≤ r) :
    m-j ≤ 2*r + m%2 := by
  omega

/-- The recursive source enumeration is exactly the capacity-and-carry
polytope, with no additional constraints hidden in the recursion. -/
theorem lagSet_spec (d m a : ℕ) (ha : a≤m) (l : ℕ → ℕ) :
    l ∈ lagSet d m a ↔ LagOK d m a l := by
  induction d generalizing m a l with
  | zero =>
    constructor
    · intro hl
      have he : l=(fun _ => 0) := mem_singleton.mp hl
      subst l
      simp [LagOK]
    · intro hl
      apply mem_singleton.mpr
      funext i
      exact hl.2.2.2 i (Nat.zero_le _)
  | succ d ih =>
    rw [lagSet,mem_biUnion]
    constructor
    · rintro ⟨j,hj,ht⟩
      obtain ⟨tail,ht,heq⟩ := mem_image.mp ht
      rw [← heq]
      have hj' : j≤a := by have := mem_range.mp hj; omega
      have hs := (ih (m/2) (j/2) (by omega) tail).1 ht
      refine ⟨?_,?_,?_,?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [consLag,pow_zero,Nat.div_one]
          omega
        | succ i =>
          simpa only [consLag,dyadic_div] using hs.1 i (by omega)
      · intro i hi
        cases i with
        | zero =>
          have h := hs.2.2.1 (by omega : 0<d)
          simp only [consLag,pow_zero,Nat.div_one]
          exact sub_le_of_half_sub_le m j (tail 0) (by omega) h
        | succ i =>
          simpa only [consLag,dyadic_div] using hs.2.1 i (by omega)
      · intro _
        change m-a≤m-j
        omega
      · intro i hi
        cases i with
        | zero => omega
        | succ i => exact hs.2.2.2 i (by omega)
    · intro hl
      have h0 : l 0≤m := by simpa using hl.1 0 (by omega)
      let j := m-l 0
      have hj : j≤a := by
        have h := hl.2.2.1 (by omega : 0<d+1)
        dsimp [j]
        omega
      refine ⟨j,mem_range.mpr (by omega),?_⟩
      apply mem_image.mpr
      refine ⟨fun i => l (i+1),?_,?_⟩
      · apply (ih (m/2) (j/2) (by omega) _).2
        refine ⟨?_,?_,?_,?_⟩
        · intro i hi
          simpa only [dyadic_div] using hl.1 (i+1) (by omega)
        · intro i hi
          simpa only [dyadic_div] using hl.2.1 (i+1) (by omega)
        · intro hd
          have h := hl.2.1 0 (by omega)
          simp only [pow_zero,Nat.div_one] at h
          have hjM : j ≤ m := by dsimp [j]; omega
          have hrewrite : m-j = l 0 := by dsimp [j]; omega
          rw [← hrewrite] at h
          exact half_sub_le m j (l 1) hjM h
        · intro i hi
          exact hl.2.2.2 (i+1) (by omega)
      · funext i
        cases i with
        | zero =>
          change m-(m-l 0)=l 0
          omega
        | succ i => rfl

def prefixWeight (r : ℕ → ℝ) (t : ℕ) :
    ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → ℝ
  | 0, m, a, w, _ => LiteralDyadicPaths.mass r t m a w
  | d+1, m, _, w, l => r w^(l 0) *
      prefixWeight r t d (m/2) ((m-l 0)/2) (2*w) (fun i => l (i+1))

/-- The recursive payoff is exactly a finite sum over distinct paths. -/
theorem prefixPay_sum (r : ℕ → ℝ) (t d m a w : ℕ) (ha : a≤m)
    (f : (ℕ → ℕ) → ℝ) :
    prefixPay r t d m a w f =
      ∑ l ∈ lagSet d m a, prefixWeight r t d m a w l * f l := by
  classical
  induction d generalizing m a w f with
  | zero => simp [prefixPay,lagSet,prefixWeight]
  | succ d ih =>
    rw [prefixPay,lagSet]
    have htag : Set.InjOn (fun j : ℕ => m-j) (↑(range (a+1)) : Set ℕ) := by
      intro i hi j hj he
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      change m-i=m-j at he
      omega
    rw [sum_cons_union _ _ _ _ htag]
    apply sum_congr rfl
    intro j hj
    have hj' : j≤m := by have := mem_range.mp hj; omega
    rw [ih (m/2) (j/2) (2*w) (by omega),Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    simp only [prefixWeight,consLag,show m-(m-j)=j by omega]
    ring

/-- Explicit product density and literal continuation at every depth. -/
theorem prefixWeight_product (r : ℕ → ℝ) (t h m a w : ℕ) (l : ℕ → ℕ) :
    prefixWeight r t (h+1) m a w l =
      (∏ i ∈ range (h+1), r (w*2^i) ^ l i) *
        LiteralDyadicPaths.mass r t (m/2^(h+1))
          ((m/2^h-l h)/2) (w*2^(h+1)) := by
  induction h generalizing m a w l with
  | zero =>
    simp [prefixWeight, Nat.mul_comm]
  | succ h ih =>
    rw [prefixWeight,ih]
    rw [Finset.prod_range_succ' (fun i => r (w*2^i)^l i) (h+1)]
    simp only [pow_zero,Nat.mul_one]
    have he (i : ℕ) : 2*w*2^i=w*2^(i+1) := by
      rw [pow_succ]
      ring
    simp only [he,← dyadic_div]
    ring

/-- At unit stride the factor is precisely the terminal continuation used
by the residue comparison, not a new or inflated ratio. -/
theorem prefixWeight_literal (z : ℝ) (t h m : ℕ) (l : ℕ → ℕ)
    (hl : l ∈ lagSet (h+1) m m) :
    prefixWeight (LiteralDyadicPaths.tiltRatio z) t (h+1) m m 1 l =
      literalSuffix (LiteralDyadicPaths.tiltRatio z) t (m/2^h) (2^(h+1)) (l h) *
        (∏ i ∈ range (h+1), LiteralDyadicPaths.tiltRatio z (2^i)^l i) := by
  have hcap := ((lagSet_spec (h+1) m m le_rfl l).1 hl).1 h (by omega)
  rw [prefixWeight_product]
  simp only [Nat.one_mul,literalSuffix,ite_eq_left hcap]
  have he : m/2^(h+1)=(m/2^h)/2 := by
    rw [pow_succ,Nat.div_div_eq_div_mul]
  rw [he,mul_comm]

end

#print axioms lagSet_spec
#print axioms prefixPay_sum
#print axioms prefixWeight_literal
end Swarm.BBFM7.LiteralJointPrefix
