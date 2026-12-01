import Swarm.Contributions.BBFM7NestedAngular

/-! Pure rational positive mixture. The same outward moment evaluator
as #422 can be passed without changing its exponential or square-root
implementation. Exact rational weights and cumulative damping avoid
subtraction of any rounded moment upper bounds. -/

namespace Swarm.BBFM7.NestedAngular

structure DirectedLayer where
  j : ℕ
  c : ℚ
  f : ℚ

noncomputable def DirectedLayer.real (x : DirectedLayer) : Layer :=
  ⟨x.j,(x.c:ℝ),(x.f:ℝ)⟩

def orderedQ (p : ℚ) : List DirectedLayer → Bool
  | [] => decide (p≤1)
  | x::xs => decide (p≤x.f) && orderedQ x.f xs

def payQ (J : ℚ → ℚ) (D p : ℚ) : List DirectedLayer → ℚ
  | [] => (1-p)*J D
  | x::xs => (x.f-p)*J D+payQ J (D+x.c) x.f xs

def insertLayer (x : DirectedLayer) : List DirectedLayer → List DirectedLayer
  | [] => [x]
  | y::ys => if x.f≤y.f then x::y::ys else y::insertLayer x ys

def sortLayers : List DirectedLayer → List DirectedLayer
  | [] => []
  | x::xs => insertLayer x (sortLayers xs)

theorem insert_perm (x : DirectedLayer) (xs : List DirectedLayer) :
    (insertLayer x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertLayer
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sort_perm (xs : List DirectedLayer) :
    (sortLayers xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (insert_perm x (sortLayers xs)).trans (List.Perm.cons x ih)

theorem orderedQ_sound (p : ℚ) (xs : List DirectedLayer)
    (h : orderedQ p xs=true) :
    Ordered (p:ℝ) (xs.map DirectedLayer.real) := by
  induction xs generalizing p with
  | nil =>
    change decide (p≤1)=true at h
    change (p:ℝ)≤1
    exact_mod_cast (of_decide_eq_true h : p≤1)
  | cons x xs ih =>
    change (decide (p≤x.f) && orderedQ x.f xs)=true at h
    rw [Bool.and_eq_true] at h
    have h' := h
    change (p:ℝ)≤(x.f:ℝ) ∧ Ordered (x.f:ℝ) (xs.map DirectedLayer.real)
    exact ⟨by exact_mod_cast (of_decide_eq_true h'.1 : p≤x.f),ih x.f h'.2⟩

/-- Only rational arguments of the outward evaluator occur. This
avoids a fictitious extension of the checker to all real dampings. -/
theorem payQ_sound (J : ℝ → ℝ) (K : ℚ → ℚ) (D p : ℚ)
    (xs : List DirectedLayer) (hs : orderedQ p xs=true)
    (hc : ∀ x ∈ xs, 0≤x.c)
    (h : ∀ t : ℚ, D≤t → J (t:ℝ)≤(K t:ℝ)) :
    payoff J (D:ℝ) (p:ℝ) (xs.map DirectedLayer.real) ≤
      (payQ K D p xs:ℝ) := by
  induction xs generalizing D p with
  | nil =>
    change decide (p≤1)=true at hs
    have hp : p≤1 := of_decide_eq_true hs
    change (1-(p:ℝ))*J (D:ℝ) ≤ (((1-p)*K D:ℚ):ℝ)
    push_cast
    exact mul_le_mul_of_nonneg_left (h D le_rfl)
      (sub_nonneg.mpr (by exact_mod_cast hp))
  | cons x xs ih =>
    change (decide (p≤x.f) && orderedQ x.f xs)=true at hs
    rw [Bool.and_eq_true] at hs
    have h' := hs
    have hp : p≤x.f := of_decide_eq_true h'.1
    have hD : D≤D+x.c := le_add_of_nonneg_right (hc x (by simp))
    have hi := ih (D+x.c) x.f h'.2 (fun y hy => hc y (by simp [hy]))
      (fun t ht => h t (hD.trans ht))
    change ((x.f:ℝ)-(p:ℝ))*J (D:ℝ)+
      payoff J ((D:ℝ)+(x.c:ℝ)) (x.f:ℝ) (xs.map DirectedLayer.real) ≤
      (((x.f-p)*K D+payQ K (D+x.c) x.f xs:ℚ):ℝ)
    push_cast at hi ⊢
    exact add_le_add (mul_le_mul_of_nonneg_left (h D le_rfl)
      (sub_nonneg.mpr (by exact_mod_cast hp))) hi

#print axioms sort_perm
#print axioms orderedQ_sound
#print axioms payQ_sound

end Swarm.BBFM7.NestedAngular
