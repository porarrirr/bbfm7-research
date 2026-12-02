import Swarm.Contributions.BBFM7CentralConcreteBand
import Swarm.Contributions.BBFM7CentralConcreteGeometry

/-!
Executable accepted-only packed replay for the literal #362 data.
The computation shares a dyadic row table across every witness with the
same tilt. Binary partitioning of the task list gives a provably complete
schedule without a quadratic scan over all numerators.

The arithmetic engine is deliberately separated from its source/digit
soundness contract. The latter is the subject of the concurrent #178
attempts. No claim is made here that the large concrete Boolean has been
accepted by the kernel.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralWitnessData
open Swarm.BBFM7.CentralConcreteAssembly
open Swarm.BBFM7.CentralConcreteBand

namespace Swarm.BBFM7.CentralPackedEngine

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def scale : ℕ := 2^80
def radix : ℕ := 2^161
def guard : ℕ := 2^160

def shift (x i : ℕ) : ℕ := x <<< (161*i)

def mask (D : ℕ) : ℕ :=
  ((shift 1 (D+1)-1)/(radix-1))*(2*scale-1)

def mulFloor (K a b : ℕ) : ℕ :=
  ((a*b) >>> 80) &&& K

def bernoulli (n q w : ℕ) : ℕ :=
  scale*q/(n+q) + shift (scale*n/(n+q)) w

structure Entry where
  lower : ℕ
  mass : ℕ

def unitEntry : Entry := ⟨scale, 1⟩

structure Table where
  top : ℕ
  revRows : List Entry
  jumps : List Entry

def Table.row (T : Table) (m : ℕ) : Entry :=
  T.revRows.getD (T.top-m) unitEntry

def Table.jumpAt (T : Table) (m : ℕ) : Entry :=
  T.jumps.getD (padicValNat 2 m) unitEntry

/-- The successive nontrivial carry products, and their homogeneous masses.
The first factor is at stride 2*w; each subsequent factor doubles it. -/
def jumpTable (K : ℕ) : ℕ → ℕ → ℕ → ℕ → Entry → List Entry
  | 0, _, _, _, _ => []
  | f+1, n, q, w, a =>
    let b : Entry := ⟨mulFloor K a.lower (bernoulli n q w),
      a.mass*(n+q)⟩
    b :: jumpTable K f (n*n) (q*q) (2*w) b

structure Acc where
  revRows : List Entry
  bin : ℕ
  binMass : ℕ

def rowStep (K n q pair : ℕ) (sub : Table) (js : List Entry)
    (a : Acc) (m : ℕ) : Acc :=
  let prev := a.revRows.headD unitEntry
  let child := sub.row (m/2)
  let j := js.getD (padicValNat 2 m) unitEntry
  let bin := mulFloor K a.bin pair
  let bm := a.binMass*(n+q)^2
  let left := prev.mass*j.mass
  let right := bm*child.mass
  let em := left+right
  let p := mulFloor K (mulFloor K prev.lower j.lower) (scale*left/em) +
    mulFloor K (mulFloor K bin child.lower) (scale*right/em)
  ⟨⟨p,em⟩ :: a.revRows, bin, bm⟩

/-- One shared table per dyadic level, not an exponential recursive
evaluation for each digit or prefix. The stride doubles at the child. -/
def rows (K : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Table
  | 0, _, _, _, _ => ⟨0, [unitEntry], []⟩
  | f+1, M, n, q, w =>
    if M = 0 then ⟨0, [unitEntry], []⟩ else
      let sub := rows K f (M/2) (n*n) (q*q) (2*w)
      let js := jumpTable K (f+1) (n*n) (q*q) (2*w) unitEntry
      let b := bernoulli n q w
      let pair := mulFloor K b b
      let a := (List.range M).foldl
        (fun a m => rowStep K n q pair sub js a (m+1))
        (⟨[unitEntry], scale, 1⟩ : Acc)
      ⟨M, a.revRows, js⟩

/-- Compute the thirty-three literal prefixes by extending one tail product
backwards; do not reconstruct the row or the tail for each digit. -/
def prefixPacks (K : ℕ) (T : Table) (M : ℕ) :
    ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f+1, d, tail =>
    mulFloor K (T.row (M-d)).lower tail ::
      prefixPacks K T M f (d+1)
        (mulFloor K tail (T.jumpAt (M-d)).lower)

structure Moments where
  g : ℕ
  h : ℕ
  h2 : ℕ

/-- Geometric sums, first moments, and second moments at radix 2^161,
computed by binary doubling rather than a loop of length D. -/
def moments : ℕ → ℕ → Moments
  | 0, _ => ⟨0,0,0⟩
  | f+1, N =>
    if N = 0 then ⟨0,0,0⟩ else
      let k := N/2
      let a := moments f k
      let b : Moments := ⟨a.g + shift a.g k,
        a.h + shift (a.h+k*a.g) k,
        a.h2 + shift (a.h2+2*k*a.h+k*k*a.g) k⟩
      if N%2 = 0 then b else
        let i := 2*k
        let v := shift 1 i
        ⟨b.g+v,b.h+i*v,b.h2+i*i*v⟩

/-- The guard check is written entirely in naturals. Explicitly check both
subtractions before interpreting the result. The zero padding is at
indices -1 and D+1, with the polynomial shifted by one digit. -/
def packedGuard (D p B R2 xi : ℕ) (m : Moments) : Bool :=
  let sm := p % (radix-1)
  let e := scale-sm
  let c := xi+1
  let A := B*2^20
  let lhs2 := m.h2+c*c*m.g
  let rhs2 := 2*c*m.h
  let d2 := lhs2-rhs2
  let G := guard*m.g
  let lhs := G+A*d2
  let rhs := (radix-1)^2*p+(e+A*R2)*m.g
  decide (xi ≤ D ∧ 0 < B ∧ B ≤ 2^60 ∧ R2 < 10^9 ∧
      sm ≤ scale ∧ rhs2 ≤ lhs2 ∧ rhs ≤ lhs) &&
    (((lhs-rhs) &&& G) == G)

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

def groupMask (g : ℕ × List Task) : ℕ :=
  mask (degree9 (groupTop g))

/-- Reduction by gcd changes no normalized distribution; in particular
tilt 4096 is computed at 1/1, not with a 12-bit common factor. -/
def groupTable (g : ℕ × List Task) : Table :=
  let c := Nat.gcd g.1 4096
  rows (groupMask g) 9 (groupTop g) (g.1/c) (4096/c) 1

def checkTask (K : ℕ) (T : Table) (t : Task) : Bool :=
  let M := t.1
  let w := taskWitness t
  let D := degree9 M
  let ps := prefixPacks K T M 33 0 scale
  let mom := moments 14 (D+3)
  (List.range 33).all fun d =>
    packedGuard D (ps.getD d 0) w.B w.R2 (w.modeAt (32-d)) mom

def taskInGroup (g : ℕ × List Task) (t : Task) : Bool :=
  checkTask (groupMask g) (groupTable g) t

def groupCheck (g : ℕ × List Task) : Bool :=
  let K := groupMask g
  let T := groupTable g
  g.2.all (checkTask K T)

def packedFull : Bool :=
  (schedule 13 0 allTasks).all groupCheck

theorem packedFull_at (h : packedFull = true) (M : ℕ)
    (hlo : 256 ≤ M) (hhi : M ≤ 511) (i : Fin (concreteRow M).length)
    (hn : taskTilt (M,i.val) ≤ 4096) :
    ∃ g ∈ schedule 13 0 allTasks, g.1 = taskTilt (M,i.val) ∧
      (M,i.val) ∈ g.2 ∧ taskInGroup g (M,i.val) = true := by
  obtain ⟨g,hg,hn',ht⟩ := schedule_covers 13 0 allTasks (M,i.val)
    (task_mem M hlo hhi i) (Nat.zero_le _) (by norm_num; omega)
  have hgcheck := List.all_eq_true.mp h g hg
  change g.2.all (taskInGroup g) = true at hgcheck
  exact ⟨g,hg,hn',ht,List.all_eq_true.mp hgcheck _ ht⟩

/-- The literal arithmetic contract needed from the source-linked
subprobability and signed-digit soundness modules. Once proved, the fast
checker can imply the existing exact reference Boolean without computing
that Boolean by its expensive reference algorithm. -/
def ReplaySound : Prop :=
  ∀ (g : ℕ × List Task) (M : ℕ) (i : Fin (concreteRow M).length),
    g ∈ schedule 13 0 allTasks → g.1 = taskTilt (M,i.val) →
    (M,i.val) ∈ g.2 → taskInGroup g (M,i.val) = true →
    WitnessReplay M (atWitness (concreteRow M) i.val)

/-- The complete scheduling bridge to #367, with an explicit soundness
contract, not an externally trusted Boolean. -/
theorem fullReplay_of_packed (hSound : ReplaySound) (h : packedFull = true) :
    fullReplay = true := by
  unfold fullReplay
  apply List.all_eq_true.mpr
  intro r hr
  have hr' : r < 256 := List.mem_range.mp hr
  let M := 256+r
  have hlo : 256 ≤ M := by dsimp [M]; omega
  have hhi : M ≤ 511 := by dsimp [M]; omega
  change replayCheck M (concreteRow M) = true
  unfold replayCheck
  apply decide_eq_true
  intro i
  have hg := Swarm.BBFM7.CentralConcreteGeometry.concrete_geometry_independent M hlo hhi
  have hw := hg.2.1 i
  have hn : taskTilt (M,i.val) ≤ 4096 := hw.2.1
  obtain ⟨g,hg',he,ht,hcheck⟩ := packedFull_at h M hlo hhi i hn
  exact hSound g M i hg' he ht hcheck

end Swarm.BBFM7.CentralPackedEngine

#print axioms Swarm.BBFM7.CentralPackedEngine.schedule_covers
#print axioms Swarm.BBFM7.CentralPackedEngine.fullReplay_of_packed
