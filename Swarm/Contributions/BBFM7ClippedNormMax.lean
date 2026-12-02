import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Exact continuous maximization of the clipped moment norm used in the large-tilt
polar certificate. The candidate count may be any real number above the base,
not just an integer or a point tested by the finite rational evaluator.
-/

namespace Swarm.BBFM7.ClippedNormMax

variable {α : Type*}

def sumQ (xs : List ℚ) : ℚ := xs.foldl (· + ·) 0

def normSq (a b c : α → ℚ) (C : ℚ) (ts : List α) (N : ℚ) : ℚ :=
  (C + sumQ (ts.map fun t => a t * min (b t) (N * c t))) ^ 2 / N

def step (a b c : α → ℚ) (C N0 : ℚ) (ts : List α) (h : ℚ) (t : α) : ℚ :=
  if N0 ≤ b t / c t then max h (normSq a b c C ts (b t / c t)) else h

def normMax (a b c : α → ℚ) (C N0 : ℚ) (ts : List α) : ℚ :=
  ts.foldl (step a b c C N0 ts) (normSq a b c C ts N0)

noncomputable def normReal (a b c : α → ℚ) (C : ℚ) (ts : List α) (N : ℝ) : ℝ :=
  ((C : ℝ) + (ts.map fun t =>
    (a t : ℝ) * min (b t : ℝ) (N * (c t : ℝ))).sum) ^ 2 / N

private theorem fold_sum (xs : List ℚ) (u : ℚ) :
    xs.foldl (· + ·) u = u + xs.sum := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    ring

private theorem cast_min_rat (x y : ℚ) :
    (↑(min x y) : ℝ) = min (x : ℝ) (y : ℝ) := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, min_eq_left (show (x : ℝ) ≤ (y : ℝ) by exact_mod_cast h)]
  · have hy : y ≤ x := le_of_not_ge h
    rw [min_eq_right hy, min_eq_right (show (y : ℝ) ≤ (x : ℝ) by exact_mod_cast hy)]

private theorem cast_terms (a b c : α → ℚ) (ts : List α) (N : ℚ) :
    (↑((ts.map fun t => a t * min (b t) (N * c t)).sum) : ℝ) =
      (ts.map fun t => (a t : ℝ) * min (b t : ℝ) ((N : ℝ) * (c t : ℝ))).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul,
      cast_min_rat, ih]

theorem normSq_cast (a b c : α → ℚ) (C : ℚ) (ts : List α) (N : ℚ) :
    (normSq a b c C ts N : ℝ) = normReal a b c C ts (N : ℝ) := by
  unfold normSq normReal sumQ
  rw [fold_sum, zero_add]
  simp only [Rat.cast_div, sq, Rat.cast_mul, Rat.cast_add, cast_terms]

private theorem fold_ge (f : ℚ → α → ℚ) (hf : ∀ h t, h ≤ f h t)
    (xs : List α) (h : ℚ) : h ≤ xs.foldl f h := by
  induction xs generalizing h with
  | nil => exact le_rfl
  | cons t xs ih =>
    rw [List.foldl_cons]
    exact (hf h t).trans (ih (f h t))

private theorem fold_at (f : ℚ → α → ℚ) (hf : ∀ h t, h ≤ f h t)
    (t : α) (v : ℚ) (hv : ∀ h, v ≤ f h t)
    (xs : List α) (h : ℚ) (ht : t ∈ xs) : v ≤ xs.foldl f h := by
  induction xs generalizing h with
  | nil => simp at ht
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ht with he | hm
    · subst x
      exact (hv h).trans (fold_ge f hf xs (f h t))
    · exact ih (f h x) hm

private theorem step_ge (a b c : α → ℚ) (C N0 : ℚ) (ts : List α) :
    ∀ h t, h ≤ step a b c C N0 ts h t := by
  intro h t
  unfold step
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem normMax_base (a b c : α → ℚ) (C N0 : ℚ) (ts : List α) :
    normSq a b c C ts N0 ≤ normMax a b c C N0 ts := by
  exact fold_ge _ (step_ge a b c C N0 ts) _ _

theorem normMax_cut (a b c : α → ℚ) (C N0 : ℚ) (ts : List α)
    (t : α) (ht : t ∈ ts) (hcut : N0 ≤ b t / c t) :
    normSq a b c C ts (b t / c t) ≤ normMax a b c C N0 ts := by
  apply fold_at _ (step_ge a b c C N0 ts) t _ _ ts _ ht
  intro h
  rw [step, ite_eq_left hcut]
  exact le_max_right _ _

/-- The exact algebraic chord inequality. No signs of A or B are required. -/
theorem square_segment (A B L U N : ℝ) (hL : 0 < L)
    (hLU : L < U) (hl : L ≤ N) (hu : N ≤ U) :
    (A + B * N)^2 / N ≤
      max ((A + B * L)^2 / L) ((A + B * U)^2 / U) := by
  have hN : 0 < N := hL.trans_le hl
  have hU : 0 < U := hL.trans hLU
  have hw : 0 < U - L := sub_pos.mpr hLU
  let q := (U - N) / (U - L)
  let r := (N - L) / (U - L)
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hu) hw.le
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hl) hw.le
  have hsum : q + r = 1 := by
    dsimp [q, r]
    field_simp [hw.ne']
    ring
  have hgap :
      q * ((A + B * L)^2 / L) + r * ((A + B * U)^2 / U) -
        (A + B * N)^2 / N =
          A^2 * (N - L) * (U - N) / (L * U * N) := by
    dsimp [q, r]
    field_simp [hw.ne', hL.ne', hU.ne', hN.ne']
    ring
  have hgap0 : 0 ≤ A^2 * (N - L) * (U - N) / (L * U * N) :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg A) (sub_nonneg.mpr hl))
      (sub_nonneg.mpr hu)) (by positivity)
  let M := max ((A + B * L)^2 / L) ((A + B * U)^2 / U)
  calc
    _ ≤ q * ((A + B * L)^2 / L) + r * ((A + B * U)^2 / U) := by
      linarith only [hgap, hgap0]
    _ ≤ q * M + r * M := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hq)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hr)
    _ = M := by rw [← add_mul, hsum, one_mul]

noncomputable def affineA (a b c : α → ℚ) (L : ℚ) : List α → ℝ
  | [] => 0
  | t :: ts =>
    (if b t / c t ≤ L then (a t : ℝ) * (b t : ℝ) else 0) +
      affineA a b c L ts

noncomputable def affineB (a b c : α → ℚ) (L : ℚ) : List α → ℝ
  | [] => 0
  | t :: ts =>
    (if b t / c t ≤ L then 0 else (a t : ℝ) * (c t : ℝ)) +
      affineB a b c L ts

private theorem affine_terms (a b c : α → ℚ) (L U : ℚ) (N : ℝ)
    (hl : (L : ℝ) ≤ N) (hu : N ≤ (U : ℝ)) (ts : List α)
    (hc : ∀ t ∈ ts, 0 < c t)
    (hsep : ∀ t ∈ ts, b t / c t ≤ L ∨ U ≤ b t / c t) :
    (ts.map fun t => (a t : ℝ) * min (b t : ℝ) (N * (c t : ℝ))).sum =
      affineA a b c L ts + affineB a b c L ts * N := by
  induction ts with
  | nil => simp [affineA, affineB]
  | cons t ts ih =>
    have hp : 0 < (c t : ℝ) := by exact_mod_cast hc t (by simp)
    have ih' := ih
      (fun u hu' => hc u (List.mem_cons_of_mem _ hu'))
      (fun u hu' => hsep u (List.mem_cons_of_mem _ hu'))
    by_cases ht : b t / c t ≤ L
    · have hrat : (b t : ℝ) / (c t : ℝ) ≤ (L : ℝ) := by exact_mod_cast ht
      have h := (div_le_iff₀ hp).mp (hrat.trans hl)
      simp only [List.map_cons, List.sum_cons, min_eq_left h, affineA, affineB,
        ite_eq_left ht]
      rw [ih']
      ring
    · have hcut : U ≤ b t / c t := (hsep t (by simp)).resolve_left ht
      have hrat : (U : ℝ) ≤ (b t : ℝ) / (c t : ℝ) := by exact_mod_cast hcut
      have h := (le_div_iff₀ hp).mp (hu.trans hrat)
      simp only [List.map_cons, List.sum_cons, min_eq_right h, affineA, affineB,
        ite_eq_right ht]
      rw [ih']
      ring

private theorem saturated_terms (a b c : α → ℚ) (L : ℚ) (N : ℝ)
    (hl : (L : ℝ) ≤ N) (ts : List α)
    (hc : ∀ t ∈ ts, 0 < c t) (hs : ∀ t ∈ ts, b t / c t ≤ L) :
    (ts.map fun t => (a t : ℝ) * min (b t : ℝ) (N * (c t : ℝ))).sum =
      (ts.map fun t => (a t : ℝ) * (b t : ℝ)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hp : 0 < (c t : ℝ) := by exact_mod_cast hc t (by simp)
    have hrat : (b t : ℝ) / (c t : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast hs t (by simp)
    have h := (div_le_iff₀ hp).mp (hrat.trans hl)
    simp only [List.map_cons, List.sum_cons, min_eq_left h]
    rw [ih (fun u hu => hc u (List.mem_cons_of_mem _ hu))
      (fun u hu => hs u (List.mem_cons_of_mem _ hu))]

/-- The exact finite fold used by the rational evaluator bounds the entire
unbounded real count domain. Duplicate, negative and skipped cuts, including
the empty list, need no special hypotheses. -/
theorem normMax_sound (a b c : α → ℚ) (C N0 : ℚ) (ts : List α)
    (N : ℝ) (hN0 : 0 < N0) (hN : (N0 : ℝ) ≤ N)
    (hc : ∀ t ∈ ts, 0 < c t) :
    normReal a b c C ts N ≤ (normMax a b c C N0 ts : ℝ) := by
  classical
  let S : Finset ℚ := insert N0 (ts.map fun t => b t / c t).toFinset
  have hS0 : N0 ∈ S := by simp [S]
  have hSt (t : α) (ht : t ∈ ts) : b t / c t ∈ S := by
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩))
  have hbound (x : ℚ) (hx : x ∈ S) (hx0 : N0 ≤ x) :
      normReal a b c C ts (x : ℝ) ≤ (normMax a b c C N0 ts : ℝ) := by
    rw [← normSq_cast]
    have hh : normSq a b c C ts x ≤ normMax a b c C N0 ts := by
      rcases Finset.mem_insert.mp hx with he | hm
      · rw [he]
        exact normMax_base a b c C N0 ts
      · obtain ⟨t, ht, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
        rw [← he] at hx0 ⊢
        exact normMax_cut a b c C N0 ts t ht hx0
    exact_mod_cast hh
  let low := S.filter fun x => N0 ≤ x ∧ (x : ℝ) ≤ N
  have hlow : low.Nonempty := ⟨N0, Finset.mem_filter.mpr ⟨hS0, le_rfl, hN⟩⟩
  let L := low.max' hlow
  have hLd := Finset.mem_filter.mp (Finset.max'_mem low hlow)
  have hLS : L ∈ S := hLd.1
  have hL0 : N0 ≤ L := hLd.2.1
  have hLN : (L : ℝ) ≤ N := hLd.2.2
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast hN0.trans_le hL0
  have hNpos : 0 < N := hLpos.trans_le hLN
  have hLB := hbound L hLS hL0
  have afterL (t : α) (ht : t ∈ ts) (hlt : L < b t / c t) :
      N < (↑(b t / c t) : ℝ) := by
    by_contra! hn
    have hm : b t / c t ∈ low :=
      Finset.mem_filter.mpr ⟨hSt t ht, hL0.trans hlt.le, hn⟩
    exact (not_le_of_gt hlt) (Finset.le_max' low _ hm)
  let high := S.filter fun x : ℚ => N ≤ (x : ℝ)
  by_cases hhigh : high.Nonempty
  · let U := high.min' hhigh
    have hUd := Finset.mem_filter.mp (Finset.min'_mem high hhigh)
    have hUS : U ∈ S := hUd.1
    have hNU : N ≤ (U : ℝ) := hUd.2
    have hLU : L ≤ U := by exact_mod_cast hLN.trans hNU
    have hUB := hbound U hUS (hL0.trans hLU)
    by_cases he : L = U
    · have hn : N = (L : ℝ) := le_antisymm (by rw [he]; exact hNU) hLN
      rw [hn]
      exact hLB
    · have hsep (t : α) (ht : t ∈ ts) : b t / c t ≤ L ∨ U ≤ b t / c t := by
        by_cases h : b t / c t ≤ L
        · exact Or.inl h
        · have hm : b t / c t ∈ high :=
            Finset.mem_filter.mpr ⟨hSt t ht, (afterL t ht (lt_of_not_ge h)).le⟩
          exact Or.inr (Finset.min'_le high _ hm)
      let A := (C : ℝ) + affineA a b c L ts
      let B := affineB a b c L ts
      have heval (x : ℝ) (hx : (L : ℝ) ≤ x) (hx' : x ≤ (U : ℝ)) :
          normReal a b c C ts x = (A + B * x)^2 / x := by
        unfold normReal
        rw [affine_terms a b c L U x hx hx' ts hc hsep]
        dsimp [A, B]
        ring
      have hseg := square_segment A B (L : ℝ) (U : ℝ) N hLpos
        (by exact_mod_cast lt_of_le_of_ne hLU he) hLN hNU
      rw [← heval N hLN hNU, ← heval (L : ℝ) le_rfl (hLN.trans hNU),
        ← heval (U : ℝ) (hLN.trans hNU) le_rfl] at hseg
      exact hseg.trans (max_le hLB hUB)
  · have hs (t : α) (ht : t ∈ ts) : b t / c t ≤ L := by
      by_contra! h
      exact hhigh ⟨b t / c t,
        Finset.mem_filter.mpr ⟨hSt t ht, (afterL t ht h).le⟩⟩
    let A := (C : ℝ) + (ts.map fun t => (a t : ℝ) * (b t : ℝ)).sum
    have heval (x : ℝ) (hx : (L : ℝ) ≤ x) :
        normReal a b c C ts x = A^2 / x := by
      unfold normReal
      rw [saturated_terms a b c L x hx ts hc hs]
    rw [heval N hLN]
    apply le_trans _ hLB
    rw [heval (L : ℝ) le_rfl]
    exact (div_le_div_iff₀ hNpos hLpos).mpr
      (mul_le_mul_of_nonneg_left hLN (sq_nonneg A))

end Swarm.BBFM7.ClippedNormMax
