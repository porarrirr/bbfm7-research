import Swarm.Contributions.BBFM7ModerateMomentSound
import Swarm.Contributions.BBFM7SingleGeometricLedgerCover

/-! Connect the actual computed budget to the existing 460 accepted cells.
No new cell, external acceptance, or stochastic assumption. -/
namespace Swarm.BBFM7.ModerateMomentCells
open SingleGeometricLedger ModerateMomentSound
noncomputable section
set_option maxHeartbeats 4000000

theorem accepted_budget (M : ℕ) (U : Option ℕ) (c : Cell)
    (ha : accept M U c = true) :
    let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
    let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
    ∃ q p, momentBudget (rows lo hi) lo M U = some (q,p) := by
  let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
  let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
  change ∃ q p, momentBudget (rows lo hi) lo M U = some (q,p)
  cases hb : momentBudget (rows lo hi) lo M U with
  | none =>
    have hn : marginData M U c = none := by
      have hb' : momentBudget
          (rows (1/3+5*(c.l:ℚ)/(9*4096)) (1/3+5*(c.u:ℚ)/(9*4096)))
          (1/3+5*(c.l:ℚ)/(9*4096)) M U = none := hb
      unfold marginData
      dsimp only
      rw [hb']
      simp
    simp [accept,hn] at ha
  | some b =>
    exact ⟨b.1,b.2,rfl⟩

theorem accepted_cell_sound (n m M : ℕ) (U : Option ℕ) (c : Cell) (z : ℝ)
    (hM : 0<M) (hm : M≤m) (hz : 0<z) (hz1 : z≤8/9)
    (hl : (1/3:ℝ)+5*(c.l:ℝ)/(9*4096)≤z)
    (hh : z≤(1/3:ℝ)+5*(c.u:ℝ)/(9*4096))
    (hU : ∀ N : ℕ, U=some N → m≤N)
    (ha : accept M U c = true) :
    let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
    let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
    ∃ q p, momentBudget (rows lo hi) lo M U = some (q,p) ∧
      sourceQ (9+n) m z≤(q:ℝ) ∧ sourceP (9+n) m z≤(p:ℝ) := by
  let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
  let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
  have hlo : 0≤(lo:ℝ) := by
    unfold lo
    push_cast
    positivity
  have hzl : (lo:ℝ)≤z := by
    unfold lo
    push_cast
    exact hl
  have hzh : z≤(hi:ℝ) := by
    unfold hi
    push_cast
    exact hh
  obtain ⟨q,p,hb⟩ := accepted_budget M U c ha
  exact ⟨q,p,hb,momentBudget_sound n m M U lo hi z hM hm hlo hzl hzh hz hz1 hU q p hb⟩

/-- All real z in the moderate range and all natural m≥2048, including
the unbounded last band, have the actual directed computed budget.
The accepting evaluator is unchanged, and both moments use the literal law. -/
theorem actual_moderate_moment_budget (n m : ℕ) (z : ℝ)
    (hm : 2048≤m) (hz0 : 1/3≤z) (hz1 : z≤8/9) :
    ∃ (M : ℕ) (U : Option ℕ) (c : Cell) (q p : ℚ),
      2048≤M ∧ M≤m ∧ (∀ N : ℕ, U=some N → m≤N) ∧ c∈cells ∧
      (1/3:ℝ)+5*(c.l:ℝ)/(9*4096)≤z ∧
      z≤(1/3:ℝ)+5*(c.u:ℝ)/(9*4096) ∧ accept M U c = true ∧
      momentBudget (rows (1/3+5*(c.l:ℚ)/(9*4096))
        (1/3+5*(c.u:ℚ)/(9*4096))) (1/3+5*(c.l:ℚ)/(9*4096)) M U = some (q,p) ∧
      sourceQ (9+n) m z≤(q:ℝ) ∧ sourceP (9+n) m z≤(p:ℝ) := by
  obtain ⟨c,hc,hl,hh⟩ := tilt_cell_cover z hz0 hz1
  have hz : 0<z := lt_of_lt_of_le (by norm_num) hz0
  have go (M : ℕ) (U : Option ℕ) (hM : 2048≤M) (hMm : M≤m)
      (hU : ∀ N : ℕ, U=some N → m≤N)
      (ha : cells.all (accept M U)=true) :
      ∃ (M : ℕ) (U : Option ℕ) (c : Cell) (q p : ℚ),
        2048≤M ∧ M≤m ∧ (∀ N : ℕ, U=some N → m≤N) ∧ c∈cells ∧
        (1/3:ℝ)+5*(c.l:ℝ)/(9*4096)≤z ∧
        z≤(1/3:ℝ)+5*(c.u:ℝ)/(9*4096) ∧ accept M U c = true ∧
        momentBudget (rows (1/3+5*(c.l:ℚ)/(9*4096))
          (1/3+5*(c.u:ℚ)/(9*4096))) (1/3+5*(c.l:ℚ)/(9*4096)) M U = some (q,p) ∧
        sourceQ (9+n) m z≤(q:ℝ) ∧ sourceP (9+n) m z≤(p:ℝ) := by
    have hac := List.all_eq_true.mp ha c hc
    obtain ⟨q,p,hb,hQ,hP⟩ :=
      accepted_cell_sound n m M U c z (by omega) hMm hz hz1 hl hh hU hac
    exact ⟨M,U,c,q,p,hM,hMm,hU,hc,hl,hh,hac,hb,hQ,hP⟩
  rcases row_band_cover m hm with h | h | h | h
  · exact go 2048 (some 2560) (by omega) h.1
      (fun N hN => (Option.some.inj hN) ▸ h.2) allAccepted.1
  · exact go 2560 (some 4096) (by omega) h.1
      (fun N hN => (Option.some.inj hN) ▸ h.2) allAccepted.2.1
  · exact go 4096 (some 6144) (by omega) h.1
      (fun N hN => (Option.some.inj hN) ▸ h.2) allAccepted.2.2.1
  · exact go 6144 none (by omega) h (fun N hN => by contradiction) allAccepted.2.2.2

end
#print axioms accepted_budget
#print axioms accepted_cell_sound
#print axioms actual_moderate_moment_budget
end Swarm.BBFM7.ModerateMomentCells
