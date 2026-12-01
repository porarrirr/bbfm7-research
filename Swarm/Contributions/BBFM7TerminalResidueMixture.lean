import Swarm.Contributions.BBFM7FiniteGeometricCompletion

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
    · rw [Finset.sum_range_succ, ite_eq_left h]
      linarith only [ih c h]
    · have he : c=n+1 := by omega
      subst c
      have hz : (∑ j ∈ range n,
          if n+1≤j then g j-g (j+1) else 0)=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj' := mem_range.mp hj
        rw [ite_eq_right (by omega : ¬n+1≤j)]
      rw [Finset.sum_range_succ,hz]
      rw [ite_eq_right (by omega : ¬n+1≤n)]
      simp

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
    (hz : ∀ i, L ≤ i → G i = 0) (hF : Monotone F) (A : ℝ)
    (hpre : ∀ j≤n,
      (∑ a ∈ s.filter (fun a => c a≤j),
        w a*(score K rs F (x a)-A))≤0) :
    (∑ a ∈ s, w a*raw K rs (fun i y => G i*F y) (c a) (x a))≤
      A*(∑ a ∈ s, w a*raw K rs (fun i _ => G i) (c a) (x a)) := by
  have h := completed_mixture s c n K hc w x hw rs hr G F hG hG0 hF A hpre
  have hzero (i : ℕ) (y : ℝ) (hi : L ≤ i) : G i * F y = 0 := by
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

theorem adverseSquare_mono (S : ℝ) (_hS : 0≤S) :
    MonotoneOn (adverseSquare S) (Set.Ici 0) := by
  intro x hx y _hy hxy
  have hx0 : 0≤x := hx
  unfold adverseSquare
  by_cases h : x≤2*S
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hx0 (sub_nonpos.mpr h))]
    exact le_max_left _ _
  · have hs : 0≤y+x-2*S := by linarith only [hxy,lt_of_not_ge h,hx0]
    have hprod := mul_nonneg (sub_nonneg.mpr hxy) hs
    apply max_le (le_max_left _ _)
    exact (show x*(x-2*S)≤y*(y-2*S) by nlinarith only [hprod]).trans
      (le_max_right _ _)

theorem adverseSquare_le (S x c : ℝ) (hx : 0≤x) (_hc : 0≤c) (hcs : c≤S) :
    adverseSquare S x≤(x-c)^2 := by
  unfold adverseSquare
  apply max_le (sq_nonneg _)
  nlinarith only [sq_nonneg c, mul_nonneg (sub_nonneg.mpr hcs) hx]

theorem positivePart_le_quadratic (y t : ℝ) (ht : 0<t) :
    max 0 y≤(y+t)^2/(4*t) := by
  apply max_le (div_nonneg (sq_nonneg _) (by positivity))
  apply (le_div_iff₀ (show 0<4*t by positivity)).2
  nlinarith only [sq_nonneg (y-t)]

end

#print axioms prefix_payment
#print axioms raw_mixture

end Swarm.BBFM7.TerminalResidueMixture
