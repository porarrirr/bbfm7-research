import Swarm.Contributions.BBFM7CentralSharedReplaySplit

/-! The protected center sum stops at scale eight throughout the coarse
range. Prove this once so closed replay decisions keep the exact guard
without repeatedly reducing the long protected center sum. -/

namespace Swarm.BBFM7.CentralSharedReplay

open Finset CentralSparseRows CentralWitnessData CentralWindowedCarry CentralWindowedGuard

private theorem foldl_range_sum (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.foldl_append, sum_range_succ, ih]

theorem degree9_eq_center (M : ℕ) (hlo : 256 ≤ M) (hhi : M < 512) :
    degree9 M = 2 * BinaryResearch.center (2 * M) := by
  have hsum : (∑ j ∈ range (2 * M), 2 ^ j * (M / 2 ^ j)) =
      ∑ j ∈ range 9, 2 ^ j * (M / 2 ^ j) := by
    symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have h9 : 9 ≤ j := by simpa [mem_range, not_lt] using hj
    have hp : (2 : ℕ) ^ 9 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h9
    rw [Nat.div_eq_of_lt (show M < 2 ^ j by omega), mul_zero]
  have hcenter : BinaryResearch.center (2 * M) = ∑ j ∈ range 9, 2 ^ j * (M / 2 ^ j) := by
    unfold BinaryResearch.center
    rw [← hsum]
    apply sum_congr rfl
    intro j _
    rw [pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_div_mul_left M (2 ^ j) (by decide)]
  rw [degree9, foldl_range_sum, hcenter, mul_sum]
  apply sum_congr rfl
  intro j _
  ac_rfl

def boundedTimeline (fmask : ℕ) (fs : List (Factor × Factor × Factor))
    (gt : GuardTable) (n a : ℕ) (ws : Array Witness) : ℕ → ℕ → WState → Bool
  | _, 0, _ => true
  | M, rem + 1, cur =>
    let okM :=
      if M < 256 then true
      else
        let w := ws[M - 256]?.getD defaultWitness
        let d := M - a
        decide (a ≤ M ∧ d ≤ 32 ∧ 32 ≤ M ∧
          w.n = n ∧ 0 < w.B ∧ w.modeAt (32 - d) ≤ degree9 M) &&
        windowGuard gt (w.modeAt (32 - d)) w.R2 w.B cur
    if !okM then false
    else
      match rem with
      | 0 => true
      | rem' + 1 => boundedTimeline fmask fs gt n a ws (M + 1) (rem' + 1)
          (jumpPassL fmask fs M cur)

theorem boundedTimeline_eq (fmask : ℕ) (fs : List (Factor × Factor × Factor))
    (gt : GuardTable) (n a : ℕ) (ws : Array Witness) (M count : ℕ) (cur : WState)
    (hbound : M + count ≤ 512) :
    boundedTimeline fmask fs gt n a ws M count cur = checkTimeline fmask fs gt n a ws M count cur := by
  induction count generalizing M cur with
  | zero => rfl
  | succ count ih =>
    have hcheck : (if M < 256 then true else
        let w := ws[M - 256]?.getD defaultWitness
        let d := M - a
        decide (a ≤ M ∧ d ≤ 32 ∧ 32 ≤ M ∧
          w.n = n ∧ 0 < w.B ∧ w.modeAt (32 - d) ≤ degree9 M) &&
        windowGuard gt (w.modeAt (32 - d)) w.R2 w.B cur) =
      (if M < 256 then true else
        let w := ws[M - 256]?.getD defaultWitness
        let d := M - a
        decide (a ≤ M ∧ d ≤ 32 ∧ 32 ≤ M ∧ degree9 M = 2 * BinaryResearch.center (2 * M) ∧
          w.n = n ∧ 0 < w.B ∧ w.modeAt (32 - d) ≤ degree9 M) &&
        windowGuard gt (w.modeAt (32 - d)) w.R2 w.B cur) := by
      split_ifs with h
      · rfl
      · simp only [degree9_eq_center M (by omega) (by omega), true_and]
    rw [boundedTimeline.eq_def, checkTimeline.eq_def]
    dsimp only
    rw [hcheck]
    cases count with
    | zero => rfl
    | succ count =>
      dsimp only
      rw [ih (M + 1) (jumpPassL fmask fs M cur) (by omega)]

def boundedRange (W n top lo hi : ℕ) (ws : Array Witness) : Bool :=
  let fmask := floorMask W
  let fs := buildFactorList n 4096 1 9
  let gt := mkGuardTable W
  let T := sparseRowsSlice W n lo hi
  decide (top < 512 ∧ lo ≤ hi ∧ hi ≤ top ∧ ws.size = top - 255) &&
    (List.range (hi + 1 - lo)).all (fun i =>
      let a := lo + i
      let stop := min top (a + 32)
      boundedTimeline fmask fs gt n a ws a (stop + 1 - a) (T[i]?.getD wInit))

theorem checkTiltRange_of_boundedRange (W n top lo hi : ℕ) (ws : Array Witness)
    (hc : boundedRange W n top lo hi ws = true) :
    checkTiltRange W n top lo hi ws = true := by
  obtain ⟨hmeta, hall⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨htop, _, hhi, _⟩ :=
    (of_decide_eq_true hmeta : top < 512 ∧ lo ≤ hi ∧ hi ≤ top ∧ ws.size = top - 255)
  refine Bool.and_eq_true_iff.mpr ⟨hmeta, List.all_eq_true.mpr ?_⟩
  intro i hi'
  have hindex := List.mem_range.mp hi'
  have hb : lo + i + (min top (lo + i + 32) + 1 - (lo + i)) ≤ 512 := by omega
  rw [← boundedTimeline_eq _ _ _ _ _ _ _ _ _ hb]
  exact List.all_eq_true.mp hall i hi'

#print axioms checkTiltRange_of_boundedRange

end Swarm.BBFM7.CentralSharedReplay
