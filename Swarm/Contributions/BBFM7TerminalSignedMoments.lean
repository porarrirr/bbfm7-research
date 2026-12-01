import Swarm.Contributions.BBFM7TerminalResidueMixture

/-!
Signed curvature payments from finite residue moments. The only numeric
inputs are quadratic moments on the cumulative forced-carry classes.
Neither a comparison of infinite normalized laws nor an expected-value
bound for the actual source is a premise of the moment transport.
-/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.TerminalResidueMixture
open FiniteGeometricCompletion
noncomputable section

theorem score_payoff_mono (K : ℕ) (rs : List (ℝ×ℝ)) (hr : Good rs)
    (f g : ℝ → ℝ) (h : ∀ y, f y ≤ g y) (x : ℝ) :
    score K rs f x ≤ score K rs g x := by
  induction rs generalizing x with
  | nil => exact h x
  | cons r rs ih =>
    rw [score,score,← one_score r.1 r.2 K (score K rs f) 0 x,
      ← one_score r.1 r.2 K (score K rs g) 0 x]
    exact one_mono r.1 r.2 hr.1 hr.2.1 K _ _ (fun _ y => ih hr.2.2.2 y) 0 x

def squarePay (S x : ℝ) : ℝ := adverseSquare S (max 0 x)
def positivePay (S x : ℝ) : ℝ := max 0 (x-S)

theorem squarePay_mono (S : ℝ) (hS : 0 ≤ S) : Monotone (squarePay S) := by
  intro x y hxy
  exact adverseSquare_mono S hS
    (show max 0 x ∈ Set.Ici 0 from by simp)
    (show max 0 y ∈ Set.Ici 0 from by simp)
    (max_le_max le_rfl hxy)

theorem positivePay_mono (S : ℝ) : Monotone (positivePay S) := by
  intro x y hxy
  exact max_le_max le_rfl (sub_le_sub_right hxy S)

theorem squarePay_bound (S x c : ℝ) (hc : 0 ≤ c) (hcs : c ≤ S) :
    squarePay S x ≤ (x-c)^2 := by
  by_cases h : 0 ≤ x
  · rw [squarePay,max_eq_right h]
    exact adverseSquare_le S x c h hc hcs
  · have hx : x ≤ 0 := le_of_not_ge h
    simp only [squarePay,max_eq_left hx,adverseSquare,zero_mul,max_self]
    exact sq_nonneg _

theorem squarePay_score (K : ℕ) (rs : List (ℝ×ℝ)) (hr : Good rs)
    (S x c : ℝ) (hc : 0 ≤ c) (hcs : c ≤ S) :
    score K rs (squarePay S) x ≤ 
      (x+totalMean rs-c)^2+totalVariance rs := by
  have h := score_payoff_mono K rs hr (squarePay S) (fun y => (y-c)^2)
    (fun y => squarePay_bound S y c hc hcs) x
  have he : (fun y : ℝ => (y-c)^2) =
      fun y => 1*y^2+(-2*c)*y+c^2 := by funext y; ring
  rw [he,product_quadratic K rs hr] at h
  convert h using 1
  all_goals ring

/-- Directed quadratic envelope for the adverse first moment. The
offset u can be any certified upper shift and t any positive witness. -/
theorem positivePay_score (K : ℕ) (rs : List (ℝ×ℝ)) (hr : Good rs)
    (S x u t : ℝ) (hs : u ≤ S) (ht : 0<t) :
    score K rs (positivePay S) x ≤ 
      ((x+totalMean rs-u+t)^2+totalVariance rs)/(4*t) := by
  have h := score_payoff_mono K rs hr (positivePay S)
    (fun y => (y-u+t)^2/(4*t)) (fun y => by
      unfold positivePay
      exact (max_le_max le_rfl (sub_le_sub_left hs y)).trans
        (positivePart_le_quadratic (y-u) t ht)) x
  have he : (fun y : ℝ => (y-u+t)^2/(4*t)) =
      fun y => (1/(4*t))*y^2+(2*(t-u)/(4*t))*y+(t-u)^2/(4*t) := by
    funext y
    field_simp [ht.ne']
    all_goals ring
  rw [he,product_quadratic K rs hr] at h
  convert h using 1
  all_goals ring

/-- Cumulative class bounds for the centered quadratic are sufficient
for the actual signed square. The center may differ from class to class. -/
theorem raw_square_moments {α : Type*} (s : Finset α) (c : α → ℕ)
    (n K L : ℕ) (hc : ∀ a ∈ s, c a ≤ n) (hK : L ≤ K)
    (w x : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a)
    (rs : List (ℝ×ℝ)) (hr : Good rs) (G : ℕ → ℝ)
    (hG : Antitone G) (hG0 : ∀ i, 0 ≤ G i) (hz : ∀ i, L ≤ i → G i=0)
    (S A : ℝ) (hS : 0 ≤ S) (center : ℕ → ℝ)
    (hcenter : ∀ j ≤ n, 0 ≤ center j ∧ center j ≤ S)
    (hmom : ∀ j ≤ n,
      (∑ a ∈ s.filter (fun a => c a ≤ j),
        w a*((x a+totalMean rs-center j)^2+totalVariance rs-A)) ≤ 0) :
    (∑ a ∈ s, w a*raw K rs (fun i y => G i*squarePay S y) (c a) (x a)) ≤ 
      A*(∑ a ∈ s, w a*raw K rs (fun i _ => G i) (c a) (x a)) := by
  classical
  apply raw_mixture s c n K L hc hK w x hw rs hr G (squarePay S)
    hG hG0 hz (squarePay_mono S hS) A
  intro j hj
  refine le_trans (sum_le_sum ?_) (hmom j hj)
  intro a ha
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (squarePay_score K rs hr S (x a) (center j)
      (hcenter j hj).1 (hcenter j hj).2) A) (hw a (mem_filter.mp ha).1)

/-- Analogous actual-source payoff bound for the signed first moment.
All arithmetic on the finite completed comparator is exactly quadratic. -/
theorem raw_positive_moments {α : Type*} (s : Finset α) (c : α → ℕ)
    (n K L : ℕ) (hc : ∀ a ∈ s, c a ≤ n) (hK : L ≤ K)
    (w x : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a)
    (rs : List (ℝ×ℝ)) (hr : Good rs) (G : ℕ → ℝ)
    (hG : Antitone G) (hG0 : ∀ i, 0 ≤ G i) (hz : ∀ i, L ≤ i → G i=0)
    (S A : ℝ) (u t : ℕ → ℝ)
    (hu : ∀ j ≤ n, u j ≤ S) (ht : ∀ j ≤ n, 0<t j)
    (hmom : ∀ j ≤ n,
      (∑ a ∈ s.filter (fun a => c a ≤ j),
        w a*(((x a+totalMean rs-u j+t j)^2+totalVariance rs)/(4*t j)-A)) ≤ 0) :
    (∑ a ∈ s, w a*raw K rs (fun i y => G i*positivePay S y) (c a) (x a)) ≤ 
      A*(∑ a ∈ s, w a*raw K rs (fun i _ => G i) (c a) (x a)) := by
  classical
  apply raw_mixture s c n K L hc hK w x hw rs hr G (positivePay S)
    hG hG0 hz (positivePay_mono S) A
  intro j hj
  refine le_trans (sum_le_sum ?_) (hmom j hj)
  intro a ha
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (positivePay_score K rs hr S (x a) (u j) (t j)
      (hu j hj) (ht j hj)) A) (hw a (mem_filter.mp ha).1)

end
#print axioms raw_square_moments
#print axioms raw_positive_moments
end Swarm.BBFM7.TerminalResidueMixture
