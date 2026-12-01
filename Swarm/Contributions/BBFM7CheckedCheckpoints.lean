import Swarm.Contributions.BBFM7ShiftStreamReplay
import Swarm.Contributions.BBFM7StructuralReduction

/-!
A checkpointed, lower-half replay of the actual finite bridge. Unlike a
trusted dump or a hash of an external program's state, each checkpoint
is compared with the entire result of the preceding exact replay.
-/

open Polynomial BinaryResearch

namespace Swarm.BBFM7.CheckedCheckpoints
open Swarm.BBFM7.ShiftStream

/-- Logarithmic-depth computation of the protected center. -/
def fastCenter : ℕ → ℕ
  | 0 => 0
  | n+1 => (n+1)/2 + 2*fastCenter ((n+1)/2)
termination_by n => n
decreasing_by omega

theorem fastCenter_eq (n : ℕ) : fastCenter n = center n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [fastCenter, center]
    | succ n =>
      rw [fastCenter, ih ((n+1)/2) (by omega)]
      by_cases h : (n+1)%2 = 0
      · conv_rhs => rw [show n+1 = 2*((n+1)/2) by omega, center_double]
      · conv_rhs => rw [show n+1 = 2*((n+1)/2)+1 by omega, center_odd, center_double]

/-- Exactness is tested on the particular three entries, not a whole row. -/
def localExact (l a r : Mantissa) : Bool :=
  decide (l.e = 0 ∧ a.e = 0 ∧ r.e = 0)

def checkAt (s : RowState) (k : ℕ) : Bool :=
  let l := arrRead s.data (k-1)
  let a := arrRead s.data k
  let r := arrRead s.data (k+1)
  goodTriple l a r (localExact l a r)

theorem checkAt_sound (s : RowState) (P : ℤ[X]) (hrep : s.Rep P)
    (hd : s.depth ≤ 2^23) (k : ℕ) (h : checkAt s k = true) :
    P.coeff (k-1)*P.coeff (k+1) ≤ (P.coeff k)^2 := by
  obtain ⟨l, hl, hl', hld⟩ := hrep (k-1)
  obtain ⟨a, ha, ha', _⟩ := hrep k
  obtain ⟨r, hr, hr', hrd⟩ := hrep (k+1)
  have hex : localExact l.eval a.eval r.eval = true →
      l.eval.e = 0 ∧ a.eval.e = 0 ∧ r.eval.e = 0 := by
    intro hh
    exact of_decide_eq_true hh
  have hg : goodTriple l.eval a.eval r.eval
      (localExact l.eval a.eval r.eval) = true := by
    simpa only [checkAt, hl, ha, hr] using h
  have ht := goodTriple_sound l a r (localExact l.eval a.eval r.eval)
    (hld.trans hd) (hrd.trans hd) hex hg
  have hz : (l.exactValue : ℤ)*(r.exactValue : ℤ) ≤ (a.exactValue : ℤ)^2 := by
    exact_mod_cast ht
  simpa only [hl', ha', hr'] using hz

def halfCheck (s : RowState) (m : ℕ) : Bool :=
  decide (s.depth ≤ 2^23) &&
    (List.range (fastCenter (2*m))).all (fun j => checkAt s (j+1))

/-- The unused upper half and the zero tail are discharged mathematically. -/
theorem halfCheck_sound (s : RowState) (m : ℕ) (hm : 3 ≤ m)
    (hrep : s.Rep (numB (2*m))) (h : halfCheck s m = true)
    (k : ℕ) (hk : 1 ≤ k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) ≤
      ((numB (2*m)).coeff k)^2 := by
  have hshape := BinaryResearch.numB_shape (2*m) (by omega)
  refine Swarm.BBFM7Structural.coefficientLC_of_lower_half _ _ hshape ?_ k hk
  intro j hj hjhi
  unfold Swarm.BBFM7Structural.CoefficientLC
  have hp := Bool.and_eq_true_iff.mp h
  have hd : s.depth ≤ 2^23 := of_decide_eq_true hp.1
  have hj' : j-1 < fastCenter (2*m) := by
    rw [fastCenter_eq]
    omega
  have hh := List.all_eq_true.mp hp.2 (j-1) (List.mem_range.mpr hj')
  rw [show j-1+1 = j by omega] at hh
  exact checkAt_sound s _ hrep hd j hh

/-- The accepted result and new state are returned together. The upper
layer must not be reached by a carry; the theorem below enforces this
for any positive number of layers, not just the 14-layer full run. -/
def chunk : ℕ → List RowState → ℕ → Bool × List RowState
  | 0, s, _ => (true,s)
  | n+1, s, m =>
    let t := nextLayers m 0 s
    let result := chunk n t (m+1)
    ((if 3 ≤ m+1 then halfCheck (t.headD RowState.init) (m+1) else true)
      && result.1, result.2)

/-- Both the final source representation and all newly covered rows
follow from one accepted chunk. -/
theorem chunk_sound (n m : ℕ) (s : List RowState)
    (hrep : LayerRep m 0 s) (hlen : 1 ≤ s.length)
    (hcap : m+n < 2^(s.length-1))
    (hc : (chunk n s m).1 = true) :
    LayerRep (m+n) 0 (chunk n s m).2 ∧
    (chunk n s m).2.length = s.length ∧
    (∀ j k : ℕ, 3 ≤ j → m < j → j ≤ m+n → 1 ≤ k →
      (numB (2*j)).coeff (k-1)*(numB (2*j)).coeff (k+1) ≤
        ((numB (2*j)).coeff k)^2) := by
  induction n generalizing m s with
  | zero =>
    refine ⟨by simpa only [chunk, Nat.add_zero] using hrep, rfl, ?_⟩
    intro j k hj hlo hhi hk
    omega
  | succ n ih =>
    let t := nextLayers m 0 s
    have htlen : t.length = s.length := nextLayers_length m 0 s
    have htcap : m+1 < 2^(0+s.length-1) := by
      simp only [Nat.zero_add]
      omega
    have htrep : LayerRep (m+1) 0 t := nextLayers_rep m 0 s hrep htcap
    have hcap' : m+1+n < 2^(t.length-1) := by
      rw [htlen]
      omega
    change ((if 3 ≤ m+1 then halfCheck (t.headD RowState.init) (m+1) else true)
      && (chunk n t (m+1)).1) = true at hc
    have hp := Bool.and_eq_true_iff.mp hc
    have hrest := ih (m+1) t htrep (by omega) hcap' hp.2
    change LayerRep (m+(n+1)) 0 (chunk n t (m+1)).2 ∧
      (chunk n t (m+1)).2.length = s.length ∧ _
    refine ⟨?_, hrest.2.1.trans htlen, ?_⟩
    · rw [show m+(n+1) = m+1+n by omega]
      exact hrest.1
    · intro j k hj hlo hhi hk
      by_cases hje : j = m+1
      · have h3 : 3 ≤ m+1 := by omega
        have hr := hp.1
        rw [ite_eq_left h3] at hr
        have htne : t ≠ [] := by
          intro he
          rw [he] at htlen
          simp at htlen
          omega
        have hrow := nextLayers_head_rep (m+1) 0 t htne htrep
        subst j
        exact halfCheck_sound _ _ h3 hrow hr k hk
      · exact hrest.2.2 j k hj (by omega) (by omega) hk

/-- Plain natural-number serialization, including every mantissa,
exponent, and depth. There is no cryptographic/hash assumption. -/
abbrev Snapshot := List (List (ℕ × ℕ) × ℕ)

def encodeRow (s : RowState) : List (ℕ × ℕ) × ℕ :=
  (s.data.toList.map (fun x => (x.a,x.e)), s.depth)

def decodeRow (s : List (ℕ × ℕ) × ℕ) : RowState :=
  ⟨(s.1.map (fun x => (⟨x.1,x.2⟩ : Mantissa))).toArray, s.2⟩

theorem decode_encodeRow (s : RowState) : decodeRow (encodeRow s) = s := by
  cases s with
  | mk data depth =>
    have h : (fun x : ℕ × ℕ => (⟨x.1,x.2⟩ : Mantissa)) ∘
        (fun x : Mantissa => (x.a,x.e)) = id := by
      funext x
      cases x
      rfl
    simp [decodeRow, encodeRow, List.map_map, h]

def encode : List RowState → Snapshot
  | [] => []
  | s::ss => encodeRow s :: encode ss

def decode : Snapshot → List RowState
  | [] => []
  | s::ss => decodeRow s :: decode ss

theorem decode_encode (s : List RowState) : decode (encode s) = s := by
  induction s with
  | nil => rfl
  | cons s ss ih => simp only [encode, decode, decode_encodeRow, ih]

def accept (n m : ℕ) (src dst : Snapshot) : Bool :=
  let p := chunk n (decode src) m
  p.1 && decide (encode p.2 = dst)

/-- A checkpoint equality is not presumed: the executable test includes
the complete serialization of the result. Each chunk can be checked
independently with ordinary kernel reduction. -/
theorem accept_sound (n m : ℕ) (src dst : Snapshot)
    (hrep : LayerRep m 0 (decode src))
    (hlen : 1 ≤ (decode src).length)
    (hcap : m+n < 2^((decode src).length-1))
    (hc : accept n m src dst = true) :
    LayerRep (m+n) 0 (decode dst) ∧
    (decode dst).length = (decode src).length ∧
    (∀ j k : ℕ, 3 ≤ j → m < j → j ≤ m+n → 1 ≤ k →
      (numB (2*j)).coeff (k-1)*(numB (2*j)).coeff (k+1) ≤
        ((numB (2*j)).coeff k)^2) := by
  let p := chunk n (decode src) m
  change (p.1 && decide (encode p.2 = dst)) = true at hc
  have hp := Bool.and_eq_true_iff.mp hc
  have he : encode p.2 = dst := of_decide_eq_true hp.2
  have hdecode : p.2 = decode dst := by
    rw [← he, decode_encode]
  have hs := chunk_sound n m (decode src) hrep hlen hcap hp.1
  change LayerRep (m+n) 0 p.2 ∧ p.2.length = (decode src).length ∧ _ at hs
  rw [hdecode] at hs
  exact hs

def initial (layers : ℕ) : Snapshot :=
  encode (List.replicate layers RowState.init)

theorem initial_rep (layers : ℕ) : LayerRep 0 0 (decode (initial layers)) := by
  rw [initial, decode_encode]
  exact replicate_rep layers 0

theorem initial_length (layers : ℕ) : (decode (initial layers)).length = layers := by
  rw [initial, decode_encode, List.length_replicate]

end Swarm.BBFM7.CheckedCheckpoints
