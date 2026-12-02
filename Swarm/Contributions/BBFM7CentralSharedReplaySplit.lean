import Swarm.Contributions.BBFM7CentralSparseRows

/-! Checkpointed evaluation of the exact shared-tilt range checker. Each supplied
checkpoint is verified as a transition from the preceding checkpoint. -/

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows CentralWitnessData CentralWindowedCarry CentralWindowedGuard

def initialLayers : List WState := List.replicate 10 wInit

def nextLayers (W n m : ℕ) (layers : List WState) : List WState :=
  let fmask := floorMask W
  let fs := buildFactorList n 4096 1 9
  let bs := buildBlockList fmask (fs.take 8) wInit
  sparseUpdate fmask fs bs m 0 layers

def layersAt (W n : ℕ) : ℕ → List WState
  | 0 => initialLayers
  | m + 1 => nextLayers W n m (layersAt W n m)

def advanceLayers (W n : ℕ) (start : ℕ) : ℕ → List WState → List WState
  | 0, layers => layers
  | count + 1, layers =>
    advanceLayers W n (start + 1) count (nextLayers W n start layers)

theorem advanceLayers_layersAt (W n start count : ℕ) :
    advanceLayers W n start count (layersAt W n start) = layersAt W n (start + count) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    rw [advanceLayers, ← layersAt, ih]
    congr 1
    omega

private def rowTable (W n lo hi : ℕ) : List WState × Array WState :=
  (List.range hi).foldl (fun st m =>
    let next := nextLayers W n m st.1
    (next, if lo ≤ m + 1 then st.2.push (next.headD wInit) else st.2))
    (initialLayers, if lo = 0 then #[wInit] else #[])

private theorem rowTable_step (W n lo hi : ℕ) :
    rowTable W n lo (hi + 1) =
      let st := rowTable W n lo hi
      let next := nextLayers W n hi st.1
      (next, if lo ≤ hi + 1 then st.2.push (next.headD wInit) else st.2) := by
  unfold rowTable
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem rowTable_entries (W n lo hi : ℕ) :
    let st := rowTable W n lo hi
    st.1 = layersAt W n hi ∧
    st.2.size = (if lo ≤ hi then hi + 1 - lo else 0) ∧
    ∀ i, lo + i ≤ hi → st.2[i]?.getD wInit = (layersAt W n (lo + i)).headD wInit := by
  induction hi with
  | zero =>
    by_cases h : lo = 0
    · subst lo
      refine ⟨rfl, rfl, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      rfl
    · refine ⟨rfl, ?_, fun i hi => ?_⟩
      · simp [rowTable, h, show ¬ lo ≤ 0 by omega]
      · omega
  | succ hi ih =>
    obtain ⟨hstate, hsize, hentry⟩ := ih
    rw [rowTable_step]
    refine ⟨?_, ?_, ?_⟩
    · simp only [layersAt, hstate]
    · by_cases h : lo ≤ hi + 1
      · simp only [h, ↓reduceIte, Array.size_push, hsize]
        split_ifs <;> omega
      · simp only [h, ↓reduceIte, hsize, show ¬ lo ≤ hi by omega]
    · intro i hi'
      have h : lo ≤ hi + 1 := by omega
      simp only [h, ↓reduceIte, Array.getElem?_push]
      by_cases hlast : lo + i = hi + 1
      · have hidx : i = (rowTable W n lo hi).2.size := by
          rw [hsize]
          split_ifs <;> omega
        rw [hlast]
        simp only [hidx, ↓reduceIte, Option.getD_some, hstate, layersAt]
      · have hidx : i ≠ (rowTable W n lo hi).2.size := by
          rw [hsize]
          split_ifs <;> omega
        simp only [hidx, ↓reduceIte]
        exact hentry i (by omega)

theorem sparseRowsSlice_entry (W n lo hi i : ℕ) (h : lo + i ≤ hi) :
    (sparseRowsSlice W n lo hi)[i]?.getD wInit = (layersAt W n (lo + i)).headD wInit :=
  (rowTable_entries W n lo hi).2.2 i h

def timelineAccepts (W n top a : ℕ) (ws : Array Witness) (layers : List WState) : Bool :=
  checkTimeline (floorMask W) (buildFactorList n 4096 1 9) (mkGuardTable W)
    n a ws a (min top (a + 32) + 1 - a) (layers.headD wInit)

def blockAccepts (W n top : ℕ) (ws : Array Witness) (start : ℕ) :
    ℕ → List WState → Bool
  | 0, _ => true
  | count + 1, layers =>
    timelineAccepts W n top start ws layers &&
      blockAccepts W n top ws (start + 1) count (nextLayers W n start layers)

theorem timeline_of_block (W n top : ℕ) (ws : Array Witness) (start count a : ℕ)
    (layers : List WState) (hlayers : layersAt W n start = layers)
    (hc : blockAccepts W n top ws start count layers = true)
    (hlo : start ≤ a) (hhi : a < start + count) :
    timelineAccepts W n top a ws (layersAt W n a) = true := by
  induction count generalizing start layers with
  | zero => omega
  | succ count ih =>
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hc
    by_cases h : start = a
    · subst a
      rwa [hlayers]
    · exact ih (start + 1) _ (by rw [layersAt, hlayers]) htail (by omega) (by omega)

theorem checkTiltRange_of_timelines (W n top lo hi : ℕ) (ws : Array Witness)
    (htop : top < 512) (hlo : lo ≤ hi) (hhi : hi ≤ top) (hsize : ws.size = top - 255)
    (hc : ∀ a, lo ≤ a → a ≤ hi → timelineAccepts W n top a ws (layersAt W n a) = true) :
    checkTiltRange W n top lo hi ws = true := by
  unfold checkTiltRange
  dsimp only
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨htop, hlo, hhi, hsize⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro i hi'
  have hi'' : lo + i ≤ hi := by have := List.mem_range.mp hi'; omega
  rw [sparseRowsSlice_entry W n lo hi i hi'']
  exact hc (lo + i) (by omega) hi''

theorem timeline_of_checkTiltRange (W n top lo hi : ℕ) (ws : Array Witness)
    (hc : checkTiltRange W n top lo hi ws = true) (a : ℕ) (hlo : lo ≤ a) (hhi : a ≤ hi) :
    timelineAccepts W n top a ws (layersAt W n a) = true := by
  unfold checkTiltRange at hc
  obtain ⟨_, hall⟩ := Bool.and_eq_true_iff.mp hc
  have hindex : a - lo ∈ List.range (hi + 1 - lo) := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hall (a - lo) hindex
  rw [sparseRowsSlice_entry W n lo hi (a - lo) (by omega), Nat.add_sub_of_le hlo] at h
  exact h

/-- Combine overlapping or adjacent shards through pointwise coverage. -/
theorem checkTiltRange_of_ranges (W n top lo hi : ℕ) (ws : Array Witness)
    (htop : top < 512) (hlo : lo ≤ hi) (hhi : hi ≤ top) (hsize : ws.size = top - 255)
    (hc : ∀ a, lo ≤ a → a ≤ hi → ∃ start stop, start ≤ a ∧ a ≤ stop ∧
      checkTiltRange W n top start stop ws = true) :
    checkTiltRange W n top lo hi ws = true := by
  apply checkTiltRange_of_timelines W n top lo hi ws htop hlo hhi hsize
  intro a ha hb
  obtain ⟨start, stop, hstart, hstop, hrange⟩ := hc a ha hb
  exact timeline_of_checkTiltRange W n top start stop ws hrange a hstart hstop

#print axioms checkTiltRange_of_timelines

end Swarm.BBFM7.CentralSharedReplay
