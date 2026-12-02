import Swarm.Contributions.BBFM7CentralSharedBand
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedTilt2471
import Swarm.Contributions.BBFM7CentralSharedWitnesses0
import Swarm.Contributions.BBFM7CentralSharedWitnesses1
import Swarm.Contributions.BBFM7CentralSharedWitnesses2
import Swarm.Contributions.BBFM7CentralSharedWitnesses3

namespace Swarm.BBFM7.CentralSharedReplay

open CentralWitnessData

noncomputable section

structure IndexedColumn where
  witnesses : Array Witness
  lookup : ℕ → Option Witness
  lookup_eq : ∀ i, lookup i = witnesses[i]?

/-- The columns are ordered by decreasing tilt. Each array starts at coarse
row 256 and ends at the last row that uses that tilt. -/
def sharedIndexedColumns : List IndexedColumn :=
  [⟨witnesses4096, witnessAt4096, witnessAt4096_eq⟩,
   ⟨witnesses4093, witnessAt4093, witnessAt4093_eq⟩,
   ⟨witnesses4077, witnessAt4077, witnessAt4077_eq⟩,
   ⟨witnesses4047, witnessAt4047, witnessAt4047_eq⟩,
   ⟨witnesses4009, witnessAt4009, witnessAt4009_eq⟩,
   ⟨witnesses3964, witnessAt3964, witnessAt3964_eq⟩,
   ⟨witnesses3913, witnessAt3913, witnessAt3913_eq⟩,
   ⟨witnesses3857, witnessAt3857, witnessAt3857_eq⟩,
   ⟨witnesses3796, witnessAt3796, witnessAt3796_eq⟩,
   ⟨witnesses3731, witnessAt3731, witnessAt3731_eq⟩,
   ⟨witnesses3663, witnessAt3663, witnessAt3663_eq⟩,
   ⟨witnesses3593, witnessAt3593, witnessAt3593_eq⟩,
   ⟨witnesses3521, witnessAt3521, witnessAt3521_eq⟩,
   ⟨witnesses3448, witnessAt3448, witnessAt3448_eq⟩,
   ⟨witnesses3374, witnessAt3374, witnessAt3374_eq⟩,
   ⟨witnesses3300, witnessAt3300, witnessAt3300_eq⟩,
   ⟨witnesses3226, witnessAt3226, witnessAt3226_eq⟩,
   ⟨witnesses3153, witnessAt3153, witnessAt3153_eq⟩,
   ⟨witnesses3080, witnessAt3080, witnessAt3080_eq⟩,
   ⟨witnesses3005, witnessAt3005, witnessAt3005_eq⟩,
   ⟨witnesses2928, witnessAt2928, witnessAt2928_eq⟩,
   ⟨witnesses2850, (fun i => witnesses2850[i]?), (fun _ => rfl)⟩,
   ⟨witnesses2772, (fun i => witnesses2772[i]?), (fun _ => rfl)⟩,
   ⟨witnesses2694, (fun i => witnesses2694[i]?), (fun _ => rfl)⟩,
   ⟨witnesses2618, (fun i => witnesses2618[i]?), (fun _ => rfl)⟩,
   ⟨witnesses2544, (fun i => witnesses2544[i]?), (fun _ => rfl)⟩,
   ⟨witnesses2471, (fun i => witnesses2471[i]?), (fun _ => rfl)⟩]

def sharedColumns : List (Array Witness) := sharedIndexedColumns.map IndexedColumn.witnesses

theorem sharedColumns_size : sharedColumns.length = 27 := by decide +kernel

private def rowCheckBounded (M : ℕ) (xs : List Witness) : Bool :=
  match xs with
  | [] => false
  | a :: rest =>
    let D := degree9 M
    decide (256 ≤ M ∧ M ≤ 511) && decide (Initial D a) &&
      xs.all (scalarCheck M D) && overlapCheck M xs &&
      decide (Final M (lastWitness a rest))

private theorem rowCheck_eq_bounded (M : ℕ) (xs : List Witness) (hlo : 256 ≤ M)
    (hhi : M ≤ 511) : rowCheck M xs = rowCheckBounded M xs := by
  cases xs with
  | nil => rfl
  | cons a rest =>
    simp only [rowCheck, rowCheckBounded, degree9_eq_center M hlo (by omega), and_true]

private def witnessRowByLookup (M : ℕ) : List Witness :=
  sharedIndexedColumns.filterMap fun column => column.lookup (M - 256)

private theorem witnessRowByLookup_eq (M : ℕ) :
    witnessRowByLookup M = witnessRow sharedColumns M := by
  have faithful (columns : List IndexedColumn) :
      (columns.filterMap fun column => column.lookup (M - 256)) =
        witnessRow (columns.map IndexedColumn.witnesses) M := by
    induction columns with
    | nil => rfl
    | cons column rest ih =>
      simp only [witnessRow, List.filterMap_cons, List.map_cons, column.lookup_eq] at *
      rw [ih]
  exact faithful sharedIndexedColumns

def geometryBlock (start count : ℕ) : Bool :=
  (List.range' start count).all fun M => rowCheckBounded M (witnessRowByLookup M)

theorem geometryBlock_append {start left right : ℕ}
    (hleft : geometryBlock start left = true)
    (hright : geometryBlock (start + left) right = true) :
    geometryBlock start (left + right) = true := by
  unfold geometryBlock at *
  simp only [← List.range'_append_1, List.all_append, hleft, hright, Bool.true_and]

theorem rowCheck_of_geometryBlock (start count M : ℕ)
    (hc : geometryBlock start count = true) (hlo : start ≤ M) (hhi : M < start + count)
    (hMlo : 256 ≤ M) (hMhi : M ≤ 511) :
    rowCheck M (witnessRow sharedColumns M) = true := by
  rw [rowCheck_eq_bounded M _ hMlo hMhi, ← witnessRowByLookup_eq M]
  exact List.all_eq_true.mp hc M (List.mem_range'_1.mpr ⟨hlo, hhi⟩)

#print axioms rowCheck_of_geometryBlock

end

end Swarm.BBFM7.CentralSharedReplay
