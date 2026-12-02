import Swarm.Contributions.BBFM7SparseCarrySource
import Swarm.Contributions.BBFM7CentralReferenceConverse
import Swarm.Contributions.BBFM7CentralConcreteBand

/-!
# Shared-prefix sparse closure

For a fixed rational tilt, the source row table is built once. For a fixed
starting prefix a, propagate its state only to the last target that uses
that prefix. Every intermediate update is shared. The soundness of this
timeline is the literal prefix recurrence, not a comparison of two
approximate computations. Exact reference acceptance is recovered from
the real envelope by the converse theorem.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss
open Swarm.BBFM7.CentralWitnessData
open Swarm.BBFM7.CentralConcreteAssembly
open Swarm.BBFM7.CentralConcreteBand
open Swarm.BBFM7.CentralSourceEnvelope
open Swarm.BBFM7.CentralReferenceConverse
open Swarm.BBFM7.PackedCentralSource
open Swarm.BBFM7.CommonScaleCarry
open Swarm.BBFM7.SparseCarry

namespace Swarm.BBFM7.CentralRollingClosure

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

abbrev Task := ℕ × ℕ

def taskWitness (t : Task) : Witness :=
  atWitness (concreteRow t.1) t.2

def taskTilt (t : Task) : ℕ := (taskWitness t).n

def allTasks : List Task :=
  (List.range 256).flatMap fun i =>
    let M := 256+i
    (List.range (concreteRow M).length).map fun j => (M,j)

/-- Binary stable partition: each task is inspected at most thirteen
times, rather than once for every possible tilt numerator. -/
def schedule : ℕ → ℕ → List Task → List (ℕ × List Task)
  | 0, lo, ts => if ts.isEmpty then [] else [(lo,ts)]
  | d+1, lo, ts =>
    let mid := lo+2^d
    schedule d lo (ts.filter fun t => decide (taskTilt t < mid)) ++
      schedule d mid (ts.filter fun t => decide (mid ≤ taskTilt t))

theorem schedule_covers (d lo : ℕ) (ts : List Task) (t : Task)
    (ht : t ∈ ts) (hl : lo ≤ taskTilt t) (hu : taskTilt t < lo+2^d) :
    ∃ g ∈ schedule d lo ts, g.1 = taskTilt t ∧ t ∈ g.2 := by
  induction d generalizing lo ts with
  | zero =>
    have he : lo = taskTilt t := by norm_num at hu; omega
    have hne : ts ≠ [] := by intro h; subst ts; simp at ht
    exact ⟨(lo,ts), by cases ts <;> simp_all [schedule], he, ht⟩
  | succ d ih =>
    by_cases hm : taskTilt t < lo+2^d
    · obtain ⟨g,hg,hn,htg⟩ := ih lo
        (ts.filter fun u => decide (taskTilt u < lo+2^d))
        (List.mem_filter.mpr ⟨ht, by simp [hm]⟩) hl hm
      exact ⟨g, by simp only [schedule, List.mem_append]; exact Or.inl hg, hn, htg⟩
    · have hm' : lo+2^d ≤ taskTilt t := by omega
      have hu' : taskTilt t < lo+2^d+2^d := by
        rw [pow_succ] at hu
        omega
      obtain ⟨g,hg,hn,htg⟩ := ih (lo+2^d)
        (ts.filter fun u => decide (lo+2^d ≤ taskTilt u))
        (List.mem_filter.mpr ⟨ht, by simp [hm']⟩) hm' hu'
      exact ⟨g, by simp only [schedule, List.mem_append]; exact Or.inr hg, hn, htg⟩

theorem task_mem (M : ℕ) (hlo : 256 ≤ M) (hhi : M ≤ 511)
    (i : Fin (concreteRow M).length) : (M,i.val) ∈ allTasks := by
  unfold allTasks
  apply List.mem_flatMap.mpr
  refine ⟨M-256, List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.add_sub_of_le hlo]
  exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩

def groupTop (g : ℕ × List Task) : ℕ :=
  g.2.foldl (fun m t => max m t.1) 0


/-- All actual target prefixes, not a trusted schedule of coefficients. -/
def targets (a : ℕ) (ts : List Task) : List Task :=
  ts.filter (fun t => decide (a ≤ t.1 ∧ t.1-a ≤ 32))

/-- A forward timeline from one literal row. Adjacent target rows share
all rounded arithmetic before their first point of separation. -/
def timeline (D n a : ℕ) (s : State) : ℕ → Array State
  | 0 => #[s]
  | t+1 =>
    let T := timeline D n a s t
    T.push (jumpPass D 9 (a+t) n 4096 1 (T[t]?.getD initial))

theorem timeline_size (D n a : ℕ) (s : State) (t : ℕ) :
    (timeline D n a s t).size = t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [timeline, ih]

/-- Exact state invariant on the protected source for every retained entry.
No assertion about the eventual guard is assumed. -/
theorem timeline_rep (D n a : ℕ) (s : State) (t : ℕ)
    (hm : a+t < 512)
    (hs : s.ok=true → s.Rep (scaledLayer 9 0 a (ratTilt n 4096))) :
    ∀ i ≤ t, let p := (timeline D n a s t)[i]?.getD initial
      p.ok=true → p.Rep (prefixScaled 9 (a+i) a (ratTilt n 4096)) := by
  induction t with
  | zero =>
    intro i hi
    have he : i=0 := by omega
    subst i
    dsimp only
    intro hc
    simpa [timeline,prefixScaled_start] using hs hc
  | succ t ih =>
    intro i hi
    let T := timeline D n a s t
    have hsize : T.size=t+1 := timeline_size D n a s t
    by_cases he : i=t+1
    · subst i
      let p := T[t]?.getD initial
      let u := jumpPass D 9 (a+t) n 4096 1 p
      have heq : (timeline D n a s (t+1))[t+1]?.getD initial = u := by
        simp only [timeline, Array.getElem?_push, hsize, ↓reduceIte, Option.getD_some, T, p, u]
      dsimp only
      rw [heq]
      intro hc
      have hp := ih (by omega) t le_rfl (jumpPass_ok D 9 (a+t) n 4096 1 p hc)
      have hr := jumpPass_rep D 9 (a+t) n 4096 1 p _
        (by decide) (by norm_num; omega) hp hc
      rw [show a+(t+1)=a+t+1 by omega,
        prefixScaled_step 9 (a+t) a (by omega) _ (ratTilt_nonneg _ _)]
      simpa [u] using hr
    · have hle : i ≤ t := by omega
      have heq : (timeline D n a s (t+1))[i]?.getD initial = T[i]?.getD initial := by
        simp [timeline,Array.getElem?_push,hsize,T,he]
      rw [heq]
      exact ih (by omega) i hle

def checkTarget (a stop n : ℕ) (L : Array State) (t : Task) : Bool :=
  let M := t.1
  let w := taskWitness t
  let d := M-a
  decide (a≤M ∧ M≤stop ∧ d≤32 ∧ 32≤M ∧
    SparseCarry.degree9 M=2*center (2*M) ∧ w.n=n ∧ 0<w.B) &&
  boundedGuard (SparseCarry.degree9 M) (w.modeAt (32-d)) w.R2 w.B (L[d]?.getD initial)

def checkPrefix (D top n a : ℕ) (T : Array State) (ts : List Task) : Bool :=
  let xs := targets a ts
  if xs=[] then true else
    let stop := groupTop (n,xs)
    let L := timeline D n a (T[a]?.getD initial) (stop-a)
    decide (a≤stop ∧ stop≤top) && xs.all (checkTarget a stop n L)

def groupCheck (g : ℕ × List Task) : Bool :=
  let top := groupTop g
  let D := SparseCarry.degree9 top
  let T := rows D 9 top g.1 4096
  decide (top<512) && g.2.all (fun t => decide (t.1≤top)) &&
    (List.range (top+1)).all (fun a => checkPrefix D top g.1 a T g.2)

def rollingFull : Bool := (schedule 13 0 allTasks).all groupCheck

noncomputable section

/-- A successful shared group establishes the original exact reference
checker for every actual requested prefix, including its signed tails. -/
theorem group_reference (g : ℕ × List Task) (t : Task) (ht : t ∈ g.2)
    (hc : groupCheck g=true) (a : ℕ) (ha : a≤t.1) (hd : t.1-a≤32) :
    referenceCheck a (t.1-a) (taskWitness t).n (taskWitness t).B
      (taskWitness t).R2 ((taskWitness t).modeAt (32-(t.1-a))) = true := by
  let top := groupTop g
  let D := SparseCarry.degree9 top
  let T := rows D 9 top g.1 4096
  let xs := targets a g.2
  let stop := groupTop (g.1,xs)
  let L := timeline D g.1 a (T[a]?.getD initial) (stop-a)
  change (decide (top<512) && g.2.all (fun t => decide (t.1≤top)) &&
    (List.range (top+1)).all (fun a => checkPrefix D top g.1 a T g.2)) = true at hc
  obtain ⟨hleft,hchecks⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨htopb,hts⟩ := Bool.and_eq_true_iff.mp hleft
  have htop : top<512 := of_decide_eq_true htopb
  have htTop : t.1≤top := of_decide_eq_true (List.all_eq_true.mp hts t ht)
  have haTop : a≤top := ha.trans htTop
  have hpre := List.all_eq_true.mp hchecks a (List.mem_range.mpr (by omega))
  have htx : t ∈ xs := List.mem_filter.mpr ⟨ht, by simp [ha,hd]⟩
  have hne : xs≠[] := by intro h; rw [h] at htx; simp at htx
  change (if xs=[] then true else decide (a≤stop ∧ stop≤top) &&
    xs.all (checkTarget a stop g.1 L)) = true at hpre
  rw [ite_eq_right hne] at hpre
  obtain ⟨hstopb,hall⟩ := Bool.and_eq_true_iff.mp hpre
  have hstop : a≤stop ∧ stop≤top := of_decide_eq_true hstopb
  have htarg := List.all_eq_true.mp hall t htx
  let M := t.1
  let w := taskWitness t
  let d := M-a
  let p := L[d]?.getD initial
  let xi := w.modeAt (32-d)
  change (decide (a≤M ∧ M≤stop ∧ d≤32 ∧ 32≤M ∧
    SparseCarry.degree9 M=2*center (2*M) ∧ w.n=g.1 ∧ 0<w.B) &&
    boundedGuard (SparseCarry.degree9 M) xi w.R2 w.B p) = true at htarg
  obtain ⟨hmetab,hguard⟩ := Bool.and_eq_true_iff.mp htarg
  obtain ⟨haM,hMs,hd',h32,hdegree,hn,hB⟩ :=
    (of_decide_eq_true hmetab : a≤M ∧ M≤stop ∧ d≤32 ∧ 32≤M ∧
      SparseCarry.degree9 M=2*center (2*M) ∧ w.n=g.1 ∧ 0<w.B)
  have hflag : p.ok=true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hguard).1).1
  have hguardMeta := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hguard).1).2
  have hxi : xi≤SparseCarry.degree9 M := (of_decide_eq_true hguardMeta :
    SparseCarry.degree9 M ≤ 10000 ∧ xi ≤ SparseCarry.degree9 M ∧ w.R2 ≤ 10^9 ∧ w.B*w.R2 ≤ 2^60 ∧
    w.R2 ≤ (xi+1)^2 ∧ w.R2 ≤ (SparseCarry.degree9 M+1-xi)^2 ∧
    p.p%(CentralPackedGuard.radix-1) ≤ p.u ∧ p.u ≤ CentralPackedDigits.scale ∧
    w.B*(p.p%(CentralPackedGuard.radix-1))/2^60 ≤ CentralPackedDigits.scale ∧
    2*(p.u-p.p%(CentralPackedGuard.radix-1))+w.R2 ≤ CentralPackedDigits.scale).2.1
  have hline := timeline_rep D g.1 a (T[a]?.getD initial) (stop-a)
    (by omega) (fun h => row_rep D 9 top g.1 4096 a (by decide)
      (by norm_num; omega) haTop h) d (by dsimp [d]; omega) hflag
  have hrep : p.Rep (prefixScaled 9 M a (ratTilt g.1 4096)) := by
    have he : a+d=M := by dsimp [d]; omega
    simpa [p,L,he] using hline
  have hdeg : prefixDegree a d = SparseCarry.degree9 M := by
    unfold prefixDegree
    have he : a+d=M := by dsimp [d]; omega
    rw [he,hdegree]
  change referenceCheck a d w.n w.B w.R2 xi = true
  apply reference_of_henv a d w.n w.B w.R2 xi hB (by rw [hdeg]; exact hxi)
  intro j
  have hcurv := boundedGuard_sound (SparseCarry.degree9 M) xi w.R2 w.B p _ hrep
    (fun k hk => prefixScaled_support 9 M a k haM _ (by rwa [← hdegree])) hguard j
  have hh := prefixScaled_henv 9 M a haM (ratTilt g.1 4096) ((w.B:ℝ)/2^60)
    (w.R2:ℝ) (xi:ℝ) (ratTilt_nonneg _ _) j hcurv
  have he : a+d=M := by dsimp [d]; omega
  simpa [he, hn, ratTilt] using hh

theorem fullReplay_of_rolling (h : rollingFull=true) : fullReplay=true := by
  unfold fullReplay
  apply List.all_eq_true.mpr
  intro r hr
  have hr' : r < 256 := List.mem_range.mp hr
  let M := 256+r
  have hlo : 256≤M := by dsimp [M]; omega
  have hhi : M≤511 := by dsimp [M]; omega
  change replayCheck M (concreteRow M)=true
  unfold replayCheck
  apply decide_eq_true
  intro i
  have hw := (concrete_geometry M hlo hhi).2.1 i
  have hn : taskTilt (M,i.val)≤4096 := hw.2.1
  obtain ⟨g,hg,_,ht⟩ := schedule_covers 13 0 allTasks (M,i.val)
    (task_mem M hlo hhi i) (Nat.zero_le _) (by norm_num; omega)
  have hgcheck := List.all_eq_true.mp h g hg
  intro j
  let a := M-(32-j.val)
  have he : M-a=32-j.val := by dsimp [a]; omega
  have hh := group_reference g (M,i.val) ht hgcheck a (by dsimp [a]; omega)
    (by dsimp [a]; omega)
  rw [he, show 32-(32-j.val)=j.val by omega] at hh
  exact hh

end

#print axioms timeline_rep
#print axioms group_reference
#print axioms fullReplay_of_rolling

end Swarm.BBFM7.CentralRollingClosure
