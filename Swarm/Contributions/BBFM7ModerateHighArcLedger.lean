import Swarm.Contributions.BBFM7ModerateHighArcCore
import Swarm.Contributions.BBFM7ModerateReferenceVariance

/-! Extract the high-frequency rate guards from the actual unchanged
cell evaluation. No new condition is added to acceptance. -/
namespace Swarm.BBFM7.ModerateHighArcLedger
open SingleGeometricLedger ModerateHighArc
noncomputable section
set_option maxHeartbeats 4000000

def rootV (lo hi : ℚ) : ℚ := ((rows lo hi).headD default).v
def rootRate (M : ℕ) (lo hi : ℚ) : ℚ :=
  2*(1-2/(M:ℚ))*rootV lo hi*(23/48:ℚ)^2

theorem rate_cast (M : ℕ) (lo hi : ℚ) :
    (rootRate M lo hi:ℝ)=rate (M:ℝ) (rootV lo hi:ℝ) := by
  unfold rootRate rate
  push_cast
  rfl

/-- The two volume hypotheses are already Boolean guards of marginData. -/
theorem accepted_high_guards (M : ℕ) (U : Option ℕ) (c : Cell)
    (ha : accept M U c=true) :
    let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
    let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
    2≤rootRate M lo hi*(M:ℚ) ∧ 2≤rootV lo hi*(M:ℚ) := by
  let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
  let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
  by_contra h
  have h' : ¬ (2≤2*(1-2/(M:ℚ))*((rows lo hi).headD default).v*
      (23/48:ℚ)^2*(M:ℚ) ∧ 2≤((rows lo hi).headD default).v*(M:ℚ)) := h
  have hn : marginData M U c=none := by
    unfold marginData
    dsimp only
    simp only [lo,hi] at h'
    simp only [ite_eq_right h']
    split_ifs <;> simp
  simp [accept,hn] at ha

/-- Identify row zero with the actual logistic variance on the entire
closed cell, not merely at the rational lower endpoint. -/
theorem row_zero_variance (lo hi : ℚ) (z : ℝ)
    (hl : 0≤(lo:ℝ)) (hzl : (lo:ℝ)≤z) (hzh : z≤(hi:ℝ))
    (hg : rowGood (row lo hi 0)=true) :
    0≤rootV lo hi ∧ (rootV lo hi:ℝ)≤z/(1+z)^2 := by
  have hhead : rootV lo hi=(row lo hi 0).v := rfl
  rw [hhead]
  have hg' := hg
  simp only [rowGood,decide_eq_true_eq] at hg'
  refine ⟨hg'.2.2.2.2.2.2.2.1,?_⟩
  have h := (ModerateLedgerPolarRows.row_enclosures lo hi z 0 hl hzl hzh hg).2.2.2.2.1
  simp only [pow_zero,pow_one] at h
  unfold ModerateLedgerPolarRows.var ModerateLedgerPolarRows.prob at h
  have he : z/(1+z)*(1-z/(1+z))=z/(1+z)^2 := by
    field_simp [show 1+z≠0 by linarith]
    ring
  rwa [he] at h

end
#print axioms rate_cast
#print axioms accepted_high_guards
#print axioms row_zero_variance
end Swarm.BBFM7.ModerateHighArcLedger
