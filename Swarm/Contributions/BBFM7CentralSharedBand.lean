import Swarm.Contributions.BBFM7CentralConcreteAssembly
import Swarm.Contributions.BBFM7CentralSparseRows

/-! Transpose the shared-tilt columns into one witness chain per coarse row.
The transport uses the same witness on the analytic and exact replay sides. -/

namespace Swarm.BBFM7.CentralSharedReplay

open Polynomial BinaryResearch
open CentralConcreteAssembly CentralWitnessData CentralSparseRows CentralPathLaw SourcePathKernel.JointMoments

def witnessRow (columns : List (Array Witness)) (M : ℕ) : List Witness :=
  columns.filterMap fun ws => ws[M - 256]?

def ColumnAccepted (ws : Array Witness) : Prop :=
  ∀ M, 256 ≤ M → ∀ w, ws[M - 256]? = some w → WitnessReplay M w

theorem columnAccepted_of_range (W n top : ℕ) (ws : Array Witness)
    (hsize : ws.size = top - 255)
    (hc : checkTiltRange W n top 224 top ws = true) :
    ColumnAccepted ws := by
  intro M hM w hw i
  have hidx := (Array.getElem?_eq_some_iff.mp hw).1
  have htop : M ≤ top := by omega
  have hi := i.isLt
  have h := checkTiltRange_sound W n top 224 top ws hc M hM htop i (by omega) (by omega)
  simpa only [hw, Option.getD_some] using h

theorem replayCheck_of_columns (columns : List (Array Witness)) (M : ℕ) (hM : 256 ≤ M)
    (hc : ∀ ws ∈ columns, ColumnAccepted ws) :
    replayCheck M (witnessRow columns M) = true := by
  apply decide_eq_true
  intro i
  have hmem : atWitness (witnessRow columns M) i.val ∈ witnessRow columns M := by
    unfold atWitness
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
    exact List.getElem_mem i.isLt
  obtain ⟨ws, hws, hw⟩ := List.mem_filterMap.mp hmem
  exact hc ws hws M hM _ hw

private theorem exists_cut (m : ℕ) (hm : 512 ≤ m) :
    ∃ s : ℕ, 1 ≤ s ∧ 256 ≤ levelRow s m ∧ levelRow s m ≤ 511 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hsmall : m / 2 ≤ 511
    · refine ⟨1, by decide, ?_, ?_⟩
      · rw [levelRow_eq_div]
        norm_num
        omega
      · rw [levelRow_eq_div]
        simpa using hsmall
    · obtain ⟨s, hs, hl, hu⟩ := ih (m / 2) (by omega) (by omega)
      have heq : levelRow (s + 1) m = levelRow s (m / 2) := by
        rw [levelRow_eq_div, levelRow_eq_div, Nat.div_div_eq_div_mul, pow_succ,
          Nat.mul_comm (2 ^ s) 2]
      exact ⟨s + 1, by omega, by simpa only [heq] using hl, by simpa only [heq] using hu⟩

private lemma depth_bound (s m : ℕ) (hM : levelRow s m ≤ 511) :
    m < 2 ^ (s + 9) := by
  have hlt := CentralIntervalChain.row_lt m (2 ^ s) (by positivity)
  rw [← levelRow_eq_div s m] at hlt
  calc
    m < (levelRow s m + 1) * 2 ^ s := hlt
    _ ≤ 512 * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (s + 9) := by rw [pow_add]; norm_num; ring

private lemma mean_stable (m d t : ℕ) (z : ℝ) (hd : m < 2 ^ d) :
    CentralIntervalChain.fineMean m (d + t) z =
      CentralIntervalChain.fineMean m d z := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ, CentralIntervalChain.fineMean_succ, ih]
    have hpow : (2 : ℕ) ^ d ≤ 2 ^ (d + t) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv : m / 2 ^ (d + t) = 0 := Nat.div_eq_of_lt (hd.trans_le hpow)
    simp [CentralIntervalChain.fineTerm, hdiv]

private lemma mean_eq_complete (m d e : ℕ) (z : ℝ) (hd : m < 2 ^ d) (he : m < 2 ^ e) :
    CentralIntervalChain.fineMean m d z = CentralIntervalChain.fineMean m e z := by
  by_cases h : d ≤ e
  · have h' := mean_stable m d (e - d) z hd
    rw [Nat.add_sub_of_le h] at h'
    exact h'.symm
  · have h' := mean_stable m e (d - e) z he
    rw [Nat.add_sub_of_le (show e ≤ d by omega)] at h'
    exact h'

theorem actual_band_of_columns (columns : List (Array Witness))
    (hgeometry : ∀ M, 256 ≤ M → M ≤ 511 → rowCheck M (witnessRow columns M) = true)
    (hc : ∀ ws ∈ columns, ColumnAccepted ws)
    (m q d k : ℕ) (hm : 512 ≤ m) (hq : q ≤ 2) (hd : m < 2 ^ d)
    (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m d (Real.exp (-(128 : ℝ) / (m : ℝ))) -
      5 * (m : ℝ) / 128 ≤ (k : ℝ))
    (hkhi : (k : ℝ) ≤ (BinaryResearch.center (2 * m) : ℝ) - (q : ℝ) / 2) :
    let F := sourceFamily m q
    0 < (F.coeff k : ℝ) ∧
    (F.coeff k : ℝ) ^ 2 <
      (2 : ℝ) ^ 28 * (m : ℝ) ^ 2 *
        ((F.coeff k : ℝ) ^ 2 - (F.coeff (k - 1) : ℝ) * (F.coeff (k + 1) : ℝ)) ∧
    F.coeff (k - 1) * F.coeff (k + 1) < F.coeff k ^ 2 := by
  obtain ⟨s, hs, hl, hu⟩ := exists_cut m hm
  have hbase : if q = 0 then True else 1 ≤ m := by
    cases q with
    | zero => trivial
    | succ q => exact le_trans (show 1 ≤ 512 by norm_num) hm
  rw [mean_eq_complete m d (s + 9) _ hd (depth_bound s m hu)] at hklo
  let M := levelRow s m
  exact actual_band_of_replay s m q (witnessRow columns M) hs hl hu hq hbase
    (rowGeometry_of_rowCheck M _ (hgeometry M hl hu)) (replayCheck_of_columns columns M hl hc)
    k hk hklo hkhi

#print axioms columnAccepted_of_range
#print axioms actual_band_of_columns

end Swarm.BBFM7.CentralSharedReplay
