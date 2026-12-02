import Swarm.Contributions.BBFM7SingleGeometricReplay

namespace Swarm.BBFM7.SingleGeometricReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def chain : ℕ → List Cell → ℕ → Prop
  | l, [], u => l = u
  | l, c::cs, u => c.l = l ∧ c.l ≤ c.u ∧ chain c.u cs u

theorem cells_chain : chain 0 cells 4096 := by
  simp [chain, cells]

theorem chain_cover (cs : List Cell) (l u : ℕ) (x : ℝ)
    (h : chain l cs u) (hl : (l:ℝ) ≤ x) (hu : x ≤ (u:ℝ))
    (hne : cs ≠ []) :
    ∃ c ∈ cs, (c.l:ℝ) ≤ x ∧ x ≤ (c.u:ℝ) := by
  induction cs generalizing l u x with
  | nil => exact (hne rfl).elim
  | cons c cs ih =>
    change c.l = l ∧ c.l ≤ c.u ∧ chain c.u cs u at h
    rcases h with ⟨hc, _, ht⟩
    by_cases hx : x ≤ (c.u:ℝ)
    · refine ⟨c, by simp, ?_, hx⟩
      rw [hc]
      exact hl
    · have hcs : cs ≠ [] := by
        intro he
        subst cs
        change c.u = u at ht
        apply hx
        simpa only [ht] using hu
      obtain ⟨b, hb, hbl, hbu⟩ := ih c.u u x ht (le_of_lt (lt_of_not_ge hx)) hu hcs
      exact ⟨b, List.mem_cons_of_mem _ hb, hbl, hbu⟩

/-- Every real z, not just grid endpoints, belongs to a closed tilt cell. -/
theorem tilt_cover (z : ℝ) (hl : 1/3 ≤ z) (hu : z ≤ 8/9) :
    ∃ c ∈ cells, (1/3:ℝ)+5*(c.l:ℝ)/(9*4096) ≤ z ∧
      z ≤ (1/3:ℝ)+5*(c.u:ℝ)/(9*4096) := by
  let x : ℝ := (z-1/3)*(9*4096)/5
  have hx0 : (0:ℝ) ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ (4096:ℝ) := by dsimp [x]; linarith
  obtain ⟨c, hc, hcl, hcu⟩ := chain_cover cells 0 4096 x cells_chain
    (by simpa using hx0) (by simpa using hx1) (by simp [cells])
  refine ⟨c, hc, ?_, ?_⟩
  · dsimp [x] at hcl
    linarith
  · dsimp [x] at hcu
    linarith

theorem row_band_cover (m : ℕ) (hm : 2048 ≤ m) :
    (2048 ≤ m ∧ m ≤ 2560) ∨ (2560 ≤ m ∧ m ≤ 4096) ∨
      (4096 ≤ m ∧ m ≤ 6144) ∨ 6144 ≤ m := by omega

end Swarm.BBFM7.SingleGeometricReplay
