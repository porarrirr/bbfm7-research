import Swarm.Contributions.BBFM7SingleGeometricBand0
import Swarm.Contributions.BBFM7SingleGeometricBand1
import Swarm.Contributions.BBFM7SingleGeometricBand2
import Swarm.Contributions.BBFM7SingleGeometricBand3

namespace Swarm.BBFM7.SingleGeometricLedger
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem allAccepted :
    cells.all (accept 2048 (some 2560)) = true ∧
    cells.all (accept 2560 (some 4096)) = true ∧
    cells.all (accept 4096 (some 6144)) = true ∧
    cells.all (accept 6144 none) = true :=
  ⟨Band0.accepted, Band1.accepted, Band2.accepted, Band3.accepted⟩

/-- The discrete cell list has neither holes nor reversed intervals.
This check is about exact endpoints, not a sample of real tilts. -/
def contiguous : ℕ → List Cell → ℕ → Bool
  | start, [], last => decide (start = last)
  | start, c::cs, last =>
      decide (c.l = start ∧ start ≤ c.u) && contiguous c.u cs last

theorem cells_contiguous : contiguous 0 cells 4096 = true := by
  decide +kernel

theorem contiguous_cover (cs : List Cell) (a b : ℕ)
    (hc : contiguous a cs b = true) (hab : a < b)
    (x : ℝ) (hx0 : (a:ℝ) ≤ x) (hx1 : x ≤ (b:ℝ)) :
    ∃ c ∈ cs, (c.l:ℝ) ≤ x ∧ x ≤ (c.u:ℝ) := by
  induction cs generalizing a with
  | nil =>
    simp [contiguous] at hc
    omega
  | cons c cs ih =>
    simp only [contiguous, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hl, hu⟩, ht⟩ := hc
    by_cases h : x ≤ (c.u:ℝ)
    · exact ⟨c, by simp, by simpa only [hl] using hx0, h⟩
    · have hlt : (c.u:ℝ) < x := lt_of_not_ge h
      have hcb : c.u < b := by exact_mod_cast hlt.trans_le hx1
      obtain ⟨c', hc', h0', h1'⟩ := ih c.u ht hcb hlt.le
      exact ⟨c', by simp [hc'], h0', h1'⟩

/-- Every real tilt in the full requested closed interval lies in one
of the certified arithmetic cells. No interpolation of sampled values. -/
theorem tilt_cell_cover (z : ℝ) (hz0 : 1/3 ≤ z) (hz1 : z ≤ 8/9) :
    ∃ c ∈ cells,
      (1/3:ℝ)+5*(c.l:ℝ)/(9*4096) ≤ z ∧
      z ≤ (1/3:ℝ)+5*(c.u:ℝ)/(9*4096) := by
  let x := (z-1/3)*(9*4096)/5
  have h0 : (0:ℝ) ≤ x := by dsimp [x]; linarith
  have h1 : x ≤ (4096:ℝ) := by dsimp [x]; linarith
  obtain ⟨c, hc, hl, hu⟩ := contiguous_cover cells 0 4096 cells_contiguous
    (by norm_num) x (by simpa using h0) h1
  refine ⟨c, hc, ?_, ?_⟩
  · dsimp [x] at hl
    linarith only [hl]
  · dsimp [x] at hu
    linarith only [hu]

theorem row_band_cover (m : ℕ) (hm : 2048 ≤ m) :
    (2048 ≤ m ∧ m ≤ 2560) ∨
    (2560 ≤ m ∧ m ≤ 4096) ∨
    (4096 ≤ m ∧ m ≤ 6144) ∨ 6144 ≤ m := by omega

/-- Acceptance exposes the computed margin, not a stored positivity flag. -/
theorem accept_spec (M : ℕ) (U : Option ℕ) (c : Cell)
    (h : accept M U c = true) :
    ∃ v : ℚ, marginData M U c = some v ∧ (79/1000:ℚ) < v := by
  unfold accept at h
  cases he : marginData M U c with
  | none => simp [he] at h
  | some v =>
    simp [he] at h
    exact ⟨v, rfl, h⟩

#print axioms allAccepted
#print axioms tilt_cell_cover
#print axioms row_band_cover
#print axioms accept_spec
end Swarm.BBFM7.SingleGeometricLedger
