import Swarm.Contributions.BBFM7SingleGeometricLedgerCover

/-! Public exact-acceptance interface for the moderate scalar ledger.
This module only repackages the kernel-checked cell decisions and the
continuous cover; it does not use them as a source log-concavity proof. -/
namespace Swarm.BBFM7.SingleGeometricLedger
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem cells_length : cells.length = 115 := by
  decide +kernel

theorem exact_decision_count : 4 * cells.length = 460 := by
  rw [cells_length]

/-- Ordinary kernel diagnostic at the boundary of the rejected one-band
replay: the first original cell is not accepted by an uncapped geometric
comparison starting at row size 2048.  The finite capped lower row bands
are therefore part of the sound acceptance semantics, not a fallback. -/
theorem uncapped_from_2048_first_cell_rejected :
    cells.head? = some ⟨0, 128, 39⟩ ∧
      accept 2048 none ⟨0, 128, 39⟩ = false := by
  constructor
  · rfl
  · decide +kernel

/-- Each listed tilt cell is accepted in each of the four row bands.
Since the list has 115 cells, instantiation of this theorem is the full
460-case scalar acceptance certificate. -/
theorem every_cell_accepted_in_four_bands (c : Cell) (hc : c ∈ cells) :
    accept 2048 (some 2560) c = true ∧
    accept 2560 (some 4096) c = true ∧
    accept 4096 (some 6144) c = true ∧
    accept 6144 none c = true := by
  exact ⟨List.all_eq_true.mp allAccepted.1 c hc,
    List.all_eq_true.mp allAccepted.2.1 c hc,
    List.all_eq_true.mp allAccepted.2.2.1 c hc,
    List.all_eq_true.mp allAccepted.2.2.2 c hc⟩

/-- The combined moderate acceptance interface.  For every real tilt in
the closed moderate interval and every natural row size, including the
unbounded final band, there is an original closed cell whose exact
evaluator succeeds.  The returned margin is the value computed by the
unchanged conservative rational evaluator, not a stored certificate. -/
theorem moderate_exact_acceptance (m : ℕ) (z : ℝ)
    (hm : 2048 ≤ m) (hz0 : 1/3 ≤ z) (hz1 : z ≤ 8/9) :
    ∃ (M : ℕ) (U : Option ℕ) (c : Cell),
      2048 ≤ M ∧ M ≤ m ∧ (∀ N : ℕ, U = some N → m ≤ N) ∧ c ∈ cells ∧
      (1/3:ℝ)+5*(c.l:ℝ)/(9*4096) ≤ z ∧
      z ≤ (1/3:ℝ)+5*(c.u:ℝ)/(9*4096) ∧ accept M U c = true ∧
      ∃ v : ℚ, marginData M U c = some v ∧ (79/1000:ℚ) < v := by
  obtain ⟨c, hc, hl, hu⟩ := tilt_cell_cover z hz0 hz1
  have hall := every_cell_accepted_in_four_bands c hc
  rcases row_band_cover m hm with h | h | h | h
  · have ha := hall.1
    exact ⟨2048, some 2560, c, by norm_num, h.1,
      (fun N hN => (Option.some.inj hN) ▸ h.2), hc, hl, hu, ha,
      accept_spec 2048 (some 2560) c ha⟩
  · have ha := hall.2.1
    exact ⟨2560, some 4096, c, by norm_num, h.1,
      (fun N hN => (Option.some.inj hN) ▸ h.2), hc, hl, hu, ha,
      accept_spec 2560 (some 4096) c ha⟩
  · have ha := hall.2.2.1
    exact ⟨4096, some 6144, c, by norm_num, h.1,
      (fun N hN => (Option.some.inj hN) ▸ h.2), hc, hl, hu, ha,
      accept_spec 4096 (some 6144) c ha⟩
  · have ha := hall.2.2.2
    exact ⟨6144, none, c, by norm_num, h,
      (fun N hN => by contradiction), hc, hl, hu, ha,
      accept_spec 6144 none c ha⟩

#print axioms cells_length
#print axioms exact_decision_count
#print axioms uncapped_from_2048_first_cell_rejected
#print axioms every_cell_accepted_in_four_bands
#print axioms moderate_exact_acceptance
end Swarm.BBFM7.SingleGeometricLedger
