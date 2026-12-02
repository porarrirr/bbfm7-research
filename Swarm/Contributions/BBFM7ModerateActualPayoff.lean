import Swarm.Contributions.BBFM7ModeratePhasePayoff
import Swarm.Contributions.BBFM7ModerateMomentCells
import Swarm.Contributions.BBFM7ModerateLiteralPolarBudget
import Swarm.Contributions.BBFM7ActualSignedArc128

/-! The exact dependent path expectation of the signed phase payoff.
The chosen q,p and J come from the SAME cell of the original evaluator.
The global statement uses the original cell-cover theorem; it does not
introduce a new acceptance, independence, or moment premise. -/
open Finset
namespace Swarm.BBFM7.ModerateActualPayoff
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open SingleGeometricLedger ModerateMomentSound ModerateLiteralPolarBudget
noncomputable section
set_option maxHeartbeats 4000000

def literalCost (d m : ℕ) (z t : ℝ) (l : ℕ → ℕ) : ℝ :=
  bitSum (fun b => phaseCost b.1 (b.2*t)) (actualBits d m z l)

def literalPayment (d m : ℕ) (z t : ℝ) (l : ℕ → ℕ) : ℝ :=
  let S := 4/(1-z)
  let D := meanLoss d z l
  let T := literalCost d m z t l
  t^2*max 0 (D*(D-2*S))/2+t*max 0 (D-S)*T+T^2/2

def cellJ (c : Cell) : ℚ :=
  pad+sumQ ((rows (1/3+5*(c.l:ℚ)/(9*4096))
    (1/3+5*(c.u:ℚ)/(9*4096))).map
    (ModerateLedgerPolarRows.Jrow ((c.a:ℚ)/256)))

theorem literalCost_nonneg (d m : ℕ) (z t : ℝ) (l : ℕ → ℕ)
    (hz : 0 < z) (hz1 : z < 1) (ht : 0 ≤ t) :
    0 ≤ literalCost d m z t l := by
  rw [literalCost,actual_bitSum]
  apply Finset.sum_nonneg
  intro i _
  have hx : 0 ≤ levelTilt i z := (levelTilt_range i z hz hz1.le).1.le
  have hx1 : levelTilt i z < 1 := by
    rw [levelTilt_pow]
    exact ModeratePhasePayoff.tilt_lt_one z i hz.le hz1
  have hx2 : (levelTilt i z)^2 < 1 := pow_lt_one₀ hx hx1 (by norm_num)
  have hp (x a : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (ha : 0 ≤ a) :
      0 ≤ phaseCost (probability x) a := by
    rw [phaseCost_eq]
    simpa only [probability,ModerateLedgerPolarRows.var,
      ModerateLedgerPolarRows.den] using
        ModeratePhasePayoff.logistic_cost_nonneg x a h0 h1 ha
  exact add_nonneg (mul_nonneg (by positivity) (hp _ _ hx hx1 (by positivity)))
    (mul_nonneg (by positivity) (hp _ _ (sq_nonneg _) hx2 (by positivity)))

/-- Transport the exact evaluated budgets to a single expectation. The
moment premise here is an evaluated equality, not a real moment bound. -/
theorem accepted_cell_payoff (n m M : ℕ) (U : Option ℕ) (c : Cell)
    (q p : ℚ) (z t : ℝ)
    (hM : 0 < M) (hm : M ≤ m) (hz : 0 < z) (hz1 : z ≤ 8/9)
    (hl : (1/3:ℝ)+5*(c.l:ℝ)/(9*4096) ≤ z)
    (hh : z ≤ (1/3:ℝ)+5*(c.u:ℝ)/(9*4096))
    (hU : ∀ N : ℕ, U=some N → m≤N)
    (ha : accept M U c = true)
    (hbudget : momentBudget (rows (1/3+5*(c.l:ℚ)/(9*4096))
      (1/3+5*(c.u:ℚ)/(9*4096))) (1/3+5*(c.l:ℚ)/(9*4096)) M U = some (q,p))
    (ht : 0 ≤ t) (hta : t ≤ (c.a:ℝ)/256) :
    jointExpect (9+n) m m 0 z (literalPayment (9+n) m z t) ≤
      (m:ℝ)*(q:ℝ)*t^2/2+Real.sqrt (m:ℝ)*(p:ℝ)*((m:ℝ)*(cellJ c:ℝ)/6)*t^4+
        ((m:ℝ)*(cellJ c:ℝ))^2*t^6/72 := by
  let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
  let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
  have hlo : 0 ≤ (lo:ℝ) := by unfold lo; push_cast; positivity
  have hzl : (lo:ℝ) ≤ z := by unfold lo; push_cast; exact hl
  have hzh : z ≤ (hi:ℝ) := by unfold hi; push_cast; exact hh
  obtain ⟨hQ,hP⟩ := momentBudget_sound n m M U lo hi z hM hm hlo hzl hzh hz hz1 hU q p hbudget
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (lt_of_lt_of_le hM hm)
  have hQ' : jointExpect (9+n) m m 0 z (fun l => (adverse (9+n) z l)^2) ≤
      (m:ℝ)*(q:ℝ) := by
    unfold sourceQ at hQ
    simpa only [mul_comm] using (div_le_iff₀ hm0).1 hQ
  have hP' : jointExpect (9+n) m m 0 z (adverse (9+n) z) ≤
      Real.sqrt (m:ℝ)*(p:ℝ) := by
    unfold sourceP at hP
    simpa only [mul_comm] using (div_le_iff₀ (Real.sqrt_pos.2 hm0)).1 hP
  let B : ℝ := (m:ℝ)*(cellJ c:ℝ)*t^3/6
  have hT (l : ℕ → ℕ) (hc : CapOK (9+n) m l) :
      0 ≤ literalCost (9+n) m z t l ∧ literalCost (9+n) m z t l ≤ B := by
    have h := accepted_literal_full_budget n m M U c z t l hc hz hz1 hl hh ht hta ha
    exact ⟨literalCost_nonneg (9+n) m z t l hz (by linarith) ht,h.2⟩
  have hB : 0 ≤ B := by
    have hc : CapOK (9+n) m (fun _ => 0) := by intro i hi; exact Nat.zero_le _
    exact (hT _ hc).1.trans (hT _ hc).2
  have he := ModeratePhasePayoff.expected_loss
    (jointExpect (9+n) m m 0 z) (CapOK (9+n) m)
    (joint_mono_cap (9+n) m m 0 le_rfl z hz.le)
    (joint_add (9+n) m m 0 le_rfl z hz.le)
    (joint_scale (9+n) m m 0 le_rfl z hz.le)
    (joint_const (9+n) m m 0 le_rfl z hz.le)
    (meanLoss (9+n) z) (literalCost (9+n) m z t)
    (4/(1-z)) B t (m:ℝ) (q:ℝ) (p:ℝ) ht hB
    (fun l _ => ActualSignedArc128.meanLoss_nonneg (9+n) z hz (by linarith) l)
    hT hQ' hP'
  change jointExpect (9+n) m m 0 z (literalPayment (9+n) m z t) ≤
    (m:ℝ)*(q:ℝ)*t^2/2+Real.sqrt (m:ℝ)*(p:ℝ)*B*t+B^2/2 at he
  refine he.trans (le_of_eq ?_)
  dsimp [B]
  ring

/-- All moderate parameters, with no maximum m. The cutoff is selected
from the existing ledger, and the exact accepted q,p,J bound every low
frequency at once. This is the phase payoff, not the full curvature. -/
theorem actual_moderate_phase_payoff (n m : ℕ) (z : ℝ)
    (hm : 2048≤m) (hz0 : 1/3≤z) (hz1 : z≤8/9) :
    ∃ (M : ℕ) (U : Option ℕ) (c : Cell) (q p : ℚ),
      2048≤M ∧ M≤m ∧ (∀ N : ℕ, U=some N → m≤N) ∧ c∈cells ∧
      (1/3:ℝ)+5*(c.l:ℝ)/(9*4096)≤z ∧
      z≤(1/3:ℝ)+5*(c.u:ℝ)/(9*4096) ∧ accept M U c = true ∧
      momentBudget (rows (1/3+5*(c.l:ℚ)/(9*4096))
        (1/3+5*(c.u:ℚ)/(9*4096))) (1/3+5*(c.l:ℚ)/(9*4096)) M U = some (q,p) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ (c.a:ℝ)/256 →
        jointExpect (9+n) m m 0 z (literalPayment (9+n) m z t) ≤
          (m:ℝ)*(q:ℝ)*t^2/2+Real.sqrt (m:ℝ)*(p:ℝ)*((m:ℝ)*(cellJ c:ℝ)/6)*t^4+
            ((m:ℝ)*(cellJ c:ℝ))^2*t^6/72 := by
  obtain ⟨M,U,c,q,p,hM,hMm,hU,hc,hl,hh,ha,hb,_,_⟩ :=
    ModerateMomentCells.actual_moderate_moment_budget n m z hm hz0 hz1
  refine ⟨M,U,c,q,p,hM,hMm,hU,hc,hl,hh,ha,hb,?_⟩
  intro t ht hta
  exact accepted_cell_payoff n m M U c q p z t (by omega) hMm
    (lt_of_lt_of_le (by norm_num) hz0) hz1 hl hh hU ha hb ht hta

end
#print axioms literalCost_nonneg
#print axioms accepted_cell_payoff
#print axioms actual_moderate_phase_payoff
end Swarm.BBFM7.ModerateActualPayoff
