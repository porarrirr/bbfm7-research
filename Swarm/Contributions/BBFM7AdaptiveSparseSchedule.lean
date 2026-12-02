import Swarm.Contributions.BBFM7AdaptiveReferenceComplete
import Swarm.Contributions.BBFM7SparseCarrySource

/-! Grouped sparse certification of the original adaptive witness obligations.
The table is constructed once per tilt, not once per witness. Neither the
schedule nor the Boolean outcomes are assumed by the final theorem. -/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss
open Swarm.BBFM7.CentralWitnessData
open Swarm.BBFM7.CentralConcreteAssembly
open Swarm.BBFM7.CentralConcreteBand
open Swarm.BBFM7.CentralAdaptiveAssembly
open Swarm.BBFM7.PackedCentralSource
open Swarm.BBFM7.CommonScaleCarry
open Swarm.BBFM7.SparseCarry

namespace Swarm.BBFM7.AdaptiveSparseSchedule

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

abbrev Task := ℕ × ℕ
abbrev Group := ℕ × List Task

def witness (t : Task) : Witness := atWitness (concreteRow t.1) t.2

def allTasks : List Task :=
  (List.range 256).flatMap (fun i =>
    (List.range (concreteRow (256+i)).length).map (fun j => (256+i,j)))

def groupTop (ts : List Task) : ℕ := ts.foldl (fun a t => max a t.1) 0

def schedule : ℕ → ℕ → List Task → List Group
  | 0, _, [] => []
  | 0, lo, t::ts => [(lo,t::ts)]
  | f+1, lo, ts =>
    schedule f lo (ts.filter (fun t => decide ((witness t).n < lo+2^f))) ++
    schedule f (lo+2^f) (ts.filter (fun t => decide (lo+2^f ≤ (witness t).n)))

theorem schedule_contains (f lo : ℕ) (ts : List Task) (t : Task)
    (ht : t ∈ ts) : ∃ g ∈ schedule f lo ts, t ∈ g.2 := by
  induction f generalizing lo ts with
  | zero =>
    cases ts with
    | nil => simp at ht
    | cons a as =>
      exact ⟨(lo,a::as),by simp [schedule],ht⟩
  | succ f ih =>
    by_cases h : (witness t).n < lo+2^f
    · obtain ⟨g,hg,htg⟩ := ih lo _ (List.mem_filter.mpr ⟨ht,by simp [h]⟩)
      exact ⟨g,by simpa only [schedule,List.mem_append] using Or.inl hg,htg⟩
    · have hh : lo+2^f ≤ (witness t).n := by omega
      obtain ⟨g,hg,htg⟩ := ih (lo+2^f) _ (List.mem_filter.mpr ⟨ht,by simp [hh]⟩)
      exact ⟨g,by simpa only [schedule,List.mem_append] using Or.inr hg,htg⟩

def groupCheck (n : ℕ) (ts : List Task) : Bool :=
  let T := groupTop ts
  let D := SparseCarry.degree9 T
  let table := rows D 9 T n 4096
  ts.all (fun t =>
    let M := t.1
    let w := witness t
    decide (w.n = n ∧ 256 ≤ M ∧ M ≤ T ∧ T ≤ 511 ∧
      0 < w.B ∧ SparseCarry.degree9 M = 2*center (2*M)) &&
    (List.range (cutoffFor w.B+1)).all (fun i =>
      let a := M-i
      let p := prefixPass D 9 M a n 4096 (table[a]?.getD initial)
      decide (w.modeAt (32-i) ≤ SparseCarry.degree9 M) &&
      boundedGuard (SparseCarry.degree9 M) (w.modeAt (32-i)) w.R2 w.B p))

/-- A shared table has exactly the same source semantics as the individual
table. Its larger width only changes the directed lower approximation. -/
theorem groupCheck_sound (n : ℕ) (ts : List Task) (t : Task)
    (ht : t ∈ ts) (hc : groupCheck n ts = true) :
    AdaptiveWitnessReplay t.1 (witness t) := by
  let M := t.1
  let w := witness t
  let T := groupTop ts
  let D := SparseCarry.degree9 T
  let table := rows D 9 T n 4096
  have htask := List.all_eq_true.mp hc t ht
  change (decide (w.n = n ∧ 256 ≤ M ∧ M ≤ T ∧ T ≤ 511 ∧
      0 < w.B ∧ SparseCarry.degree9 M = 2*center (2*M)) &&
    (List.range (cutoffFor w.B+1)).all (fun i =>
      let a := M-i
      let p := prefixPass D 9 M a n 4096 (table[a]?.getD initial)
      decide (w.modeAt (32-i) ≤ SparseCarry.degree9 M) &&
      boundedGuard (SparseCarry.degree9 M) (w.modeAt (32-i)) w.R2 w.B p)) = true at htask
  obtain ⟨hm, hp⟩ := Bool.and_eq_true_iff.mp htask
  obtain ⟨hn,hlo,hMT,hT,hB,hD⟩ := (of_decide_eq_true hm :
    w.n = n ∧ 256 ≤ M ∧ M ≤ T ∧ T ≤ 511 ∧
      0 < w.B ∧ SparseCarry.degree9 M = 2*center (2*M))
  intro i
  let a := M-i.val
  let s := table[a]?.getD initial
  let p := prefixPass D 9 M a n 4096 s
  have hi : i.val < cutoffFor w.B+1 := i.isLt
  have hcut := cutoffFor_le w.B
  have ha : a ≤ M := by dsimp [a]; omega
  have hsum : a+i.val=M := by dsimp [a]; omega
  have hT9 : T < 2^9 := by norm_num; omega
  have hM9 : M < 2^9 := by omega
  have hpair := List.all_eq_true.mp hp i.val (List.mem_range.mpr hi)
  change (decide (w.modeAt (32-i.val) ≤ SparseCarry.degree9 M) &&
    boundedGuard (SparseCarry.degree9 M) (w.modeAt (32-i.val)) w.R2 w.B p) = true at hpair
  obtain ⟨hxim,hcheck⟩ := Bool.and_eq_true_iff.mp hpair
  have hxi : w.modeAt (32-i.val) ≤ SparseCarry.degree9 M := of_decide_eq_true hxim
  have hflag : p.ok=true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcheck).1).1
  have hr : p.Rep (prefixScaled 9 M a (ratTilt n 4096)) :=
    prefixPass_rep D 9 M a n 4096 s (by decide) hM9 ha
      (fun h => row_rep D 9 T n 4096 a (by decide) hT9 (ha.trans hMT) h) hflag
  have he (j : ℤ) :=
    boundedGuard_sound (SparseCarry.degree9 M) (w.modeAt (32-i.val)) w.R2 w.B p _ hr
      (fun k hk => prefixScaled_support 9 M a k ha _ (by simpa [hD] using hk)) hcheck j
  have henv (j : ℤ) := prefixScaled_henv 9 M a ha (ratTilt n 4096)
    ((w.B:ℝ)/2^60) (w.R2:ℝ) (w.modeAt (32-i.val):ℕ)
    (ratTilt_nonneg _ _) j (he j)
  change referenceCheck a i.val w.n w.B w.R2 (w.modeAt (32-i.val)) = true
  apply AdaptiveReferenceComplete.referenceCheck_complete _ _ _ _ _ _ hB
  · simpa only [prefixDegree,hsum,hD] using hxi
  · intro j
    simpa only [hsum,hn,ratTilt] using henv j

theorem replay_of_groups (gs : List Group)
    (hs : gs = schedule 13 0 allTasks)
    (hc : gs.all (fun g => groupCheck g.1 g.2) = true) :
    adaptiveFullReplay = true := by
  unfold adaptiveFullReplay
  apply List.all_eq_true.mpr
  intro j hj
  unfold adaptiveReplayCheck
  apply decide_eq_true
  intro i
  let t : Task := (256+j,i.val)
  have ht : t ∈ allTasks := by
    apply List.mem_flatMap.mpr
    exact ⟨j,hj,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩⟩
  obtain ⟨g,hg,htg⟩ := schedule_contains 13 0 allTasks t ht
  rw [← hs] at hg
  exact groupCheck_sound g.1 g.2 t htg (List.all_eq_true.mp hc g hg)

#print axioms groupCheck_sound
#print axioms replay_of_groups

end Swarm.BBFM7.AdaptiveSparseSchedule
