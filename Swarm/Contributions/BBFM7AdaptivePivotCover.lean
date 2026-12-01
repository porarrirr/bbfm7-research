import Mathlib.Tactic

/-! Exact closed dyadic interval coverage. A tree is not a proof of
the scalar test: the Boolean evaluator is replayed at every leaf.
Failed search nodes are not part of the final certificate. -/

namespace Swarm.BBFM7.AdaptivePivotCover

inductive Tree where
  | leaf
  | fork (left right : Tree)
  deriving Repr

def leafCount : Tree → ℕ
  | .leaf => 1
  | .fork l r => leafCount l+leafCount r

def height : Tree → ℕ
  | .leaf => 0
  | .fork l r => 1+max (height l) (height r)

def accepted (test : ℚ → ℚ → Bool) : Tree → ℚ → ℚ → Bool
  | .leaf, a, b => test a b
  | .fork l r, a, b =>
      accepted test l a ((a+b)/2) && accepted test r ((a+b)/2) b

/-- All real pivots, including every split boundary, are covered
by an accepted closed rational leaf. This is independent of any
monotonicity of the scalar evaluator. -/
theorem coverage (test : ℚ → ℚ → Bool) (t : Tree) (a b : ℚ)
    (h : accepted test t a b = true) (x : ℝ)
    (ha : (a:ℝ) ≤ x) (hb : x ≤ (b:ℝ)) :
    ∃ l u : ℚ, a ≤ l ∧ l ≤ u ∧ u ≤ b ∧
      (l:ℝ) ≤ x ∧ x ≤ (u:ℝ) ∧ test l u = true := by
  induction t generalizing a b with
  | leaf =>
    exact ⟨a,b,le_rfl,by exact_mod_cast ha.trans hb,le_rfl,ha,hb,h⟩
  | fork l r il ir =>
    let c := (a+b)/2
    have hab : a ≤ b := by exact_mod_cast ha.trans hb
    have hac : a ≤ c := by dsimp [c]; linarith only [hab]
    have hcb : c ≤ b := by dsimp [c]; linarith only [hab]
    change (accepted test l a c && accepted test r c b) = true at h
    have hl : accepted test l a c = true := (Bool.and_eq_true.mp h).1
    have hr : accepted test r c b = true := (Bool.and_eq_true.mp h).2
    by_cases hx : x ≤ (c:ℝ)
    · obtain ⟨p,q,hp,hpq,hq,hpx,hxq,ht⟩ := il a c hl ha hx
      exact ⟨p,q,hp,hpq,hq.trans hcb,hpx,hxq,ht⟩
    · obtain ⟨p,q,hp,hpq,hq,hpx,hxq,ht⟩ := ir c b hr (le_of_not_ge hx) hb
      exact ⟨p,q,hac.trans hp,hpq,hq,hpx,hxq,ht⟩

/- The following are candidate tree witnesses from exact Fraction
search with the nested first-moment envelope and unchanged original
guard. They are data only. Their scalar acceptance is NOT asserted. -/

def band0 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)))) (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)))))) (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)))) (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))))) (.fork (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))))))

theorem band0_leafCount : leafCount band0 = 89 := by decide

theorem band0_height : height band0 ≤ 7 := by decide

def band1 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)))) (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf (.fork .leaf .leaf)))))) (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)))) (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork .leaf .leaf)))) (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))))))

theorem band1_leafCount : leafCount band1 = 79 := by decide

theorem band1_height : height band1 ≤ 7 := by decide

def band2 : Tree :=
  (.fork (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)))) (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))))) (.fork (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)))) (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)))) (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork .leaf .leaf)))))

theorem band2_leafCount : leafCount band2 = 61 := by decide

theorem band2_height : height band2 ≤ 7 := by decide

def band3 : Tree :=
  (.fork (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf (.fork .leaf .leaf)))) (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))))) (.fork (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)))) (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))) (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork .leaf .leaf)))))

theorem band3_leafCount : leafCount band3 = 55 := by decide

theorem band3_height : height band3 ≤ 7 := by decide

theorem total_leafCount :
    leafCount band0+leafCount band1+leafCount band2+leafCount band3=284 := by decide

#print axioms coverage
#print axioms total_leafCount

end Swarm.BBFM7.AdaptivePivotCover
