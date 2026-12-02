import Swarm.Contributions.BBFM7CentralSourceEnvelope
import Swarm.Contributions.BBFM7CentralWitnessData
import Swarm.Contributions.BBFM7CentralContiguousCover
import Swarm.Contributions.BBFM7JointLagMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The actual accepted witness format is converted to the input of #345.
The geometry checker is entirely rational, including the two endpoint
conditions and the exact square-root upper witness. Only the finite
source-linked coefficient comparisons remain as a Boolean premise.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.SourcePathKernel.JointMoments
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.CentralUnconditionalCurvature
open Swarm.BBFM7.CentralWitnessData
open Swarm.BBFM7.CentralSourceEnvelope
open scoped BigOperators

namespace Swarm.BBFM7.CentralConcreteAssembly

def tiltQ (w : Witness) : ℚ := (w.n : ℚ)/4096
def widthQ (w : Witness) : ℚ := (w.h8 : ℚ)/8
def shiftQ (w : Witness) : ℚ := (w.modeAt 32 : ℚ) - (w.gamma : ℚ)
def oldBudgetQ (M : ℕ) (w : Witness) : ℚ :=
  ((M : ℚ)+1)/2 + 2 + ((w.dm : ℚ)+w.gamma)^2 +
    (7/2 + max 0 ((w.dp : ℚ)+1/2-w.gamma))^2

def Geometry (M : ℕ) (w : Witness) : Prop :=
  1536 ≤ w.n ∧ w.n ≤ 4096 ∧ 4 ≤ w.h8 ∧
  2 ≤ w.R2 ∧ w.R2 < 10^9 ∧ 2^16 ≤ w.B ∧
  (∀ i : Fin 33,
    -(w.dm : ℚ) ≤ (w.modeAt 32 : ℚ)-(w.modeAt i.val : ℚ) ∧
    (w.modeAt 32 : ℚ)-(w.modeAt i.val : ℚ) ≤ (32-i.val : ℕ)+(w.dp : ℚ)) ∧
  oldBudgetQ M w ≤ ((w.su8 : ℚ)/8)^2 ∧
  ((w.su8 : ℚ)/8+widthQ w+1/2)^2 ≤ (w.R2 : ℚ)-2

instance (M : ℕ) (w : Witness) : Decidable (Geometry M w) := by
  unfold Geometry
  infer_instance

def atWitness (xs : List Witness) (i : ℕ) : Witness :=
  xs.getD i ⟨0,0,0,0,0,0,0,0,[]⟩

/-- The exact rational counterpart of CentralIntervalChain.fineMean. -/
def meanQ (M : ℕ) (y : ℚ) : ℚ :=
  ∑ i ∈ Finset.range 9,
    2*((M/2^i : ℕ):ℚ)*((2^i : ℕ):ℚ) *
      (y^(2^i : ℕ)/(1+y^(2^i : ℕ)))

def AdjacentQ (M : ℕ) (a b : Witness) : Prop :=
  |shiftQ b - shiftQ a| +
    ((M : ℚ)+1)/2*(|tiltQ b-tiltQ a|/min (tiltQ b) (tiltQ a)) ≤
      widthQ a + widthQ b

instance (M : ℕ) (a b : Witness) : Decidable (AdjacentQ M a b) := by
  unfold AdjacentQ
  infer_instance

/-- All scalar conditions on the concrete list, tested in its actual order.
The last tilt uses the exact power criterion of #321, not an exp evaluation. -/
def RowGeometry (M : ℕ) (xs : List Witness) : Prop :=
  0 < xs.length ∧
  (∀ i : Fin xs.length, Geometry M (atWitness xs i.val)) ∧
  (∀ i : Fin (xs.length-1),
    AdjacentQ M (atWitness xs i.val) (atWitness xs (i.val+1))) ∧
  (atWitness xs 0).n = 4096 ∧
  |(BinaryResearch.center (2*M) : ℚ)-shiftQ (atWitness xs 0)|+1 ≤
    widthQ (atWitness xs 0) ∧
  (atWitness xs (xs.length-1)).n * M^32 ≤ 4096*(M-4)^32 ∧
  shiftQ (atWitness xs (xs.length-1))-widthQ (atWitness xs (xs.length-1)) ≤
    meanQ M (tiltQ (atWitness xs (xs.length-1)))-5*((M : ℚ)+1)/128

instance (M : ℕ) (xs : List Witness) : Decidable (RowGeometry M xs) := by
  unfold RowGeometry
  infer_instance

lemma adjacentQ_of_adjacent (M : ℕ) (a b : Witness)
    (hb : 0 < b.n) (h : Adjacent M a b) : AdjacentQ M a b := by
  rcases h with ⟨hlt, hle⟩
  have hbQ : (0 : ℚ) < (b.n : ℚ) := by exact_mod_cast hb
  have hleQ : ((8*(a.mid-b.mid).natAbs*b.n+4*(M+1)*(a.n-b.n) : ℕ) : ℚ) ≤
      (((a.h8+b.h8)*b.n : ℕ) : ℚ) := by exact_mod_cast hle
  push_cast at hleQ
  rw [Nat.cast_sub hlt.le] at hleQ
  simp [Witness.mid] at hleQ
  unfold AdjacentQ tiltQ widthQ shiftQ
  have hmin : min ((b.n : ℚ)/4096) ((a.n : ℚ)/4096) = (b.n : ℚ)/4096 := by
    apply min_eq_left
    have hn : (b.n : ℚ) ≤ a.n := by exact_mod_cast hlt.le
    linarith
  rw [hmin]
  rw [abs_sub_comm ((b.modeAt 32 : ℚ)-(b.gamma : ℚ)) ((a.modeAt 32 : ℚ)-(a.gamma : ℚ))]
  have hntilt : |((b.n : ℚ)/4096-(a.n : ℚ)/4096)| =
      (((a.n : ℚ)-(b.n : ℚ))/4096) := by
    have hn : (b.n : ℚ) < a.n := by exact_mod_cast hlt
    have hneg : (b.n : ℚ)/4096-(a.n : ℚ)/4096 < 0 := by linarith
    rw [abs_of_neg hneg]
    ring
  rw [hntilt]
  field_simp [hbQ]
  nlinarith only [hleQ]

lemma initial_width_of_initial (M : ℕ) (w : Witness)
    (hD : degree9 M = 2*BinaryResearch.center (2*M))
    (h : Initial (degree9 M) w) :
    |(BinaryResearch.center (2*M) : ℚ)-shiftQ w|+1 ≤ widthQ w := by
  rcases h with ⟨_, hi⟩
  have hhalf : degree9 M/2 = BinaryResearch.center (2*M) := by omega
  rw [hhalf] at hi
  have hiQ : (((8*((BinaryResearch.center (2*M) : ℤ)-w.mid).natAbs+8 : ℕ) : ℚ) ≤
      (w.h8 : ℚ)) := by exact_mod_cast hi
  push_cast at hiQ
  simp [Witness.mid] at hiQ
  unfold shiftQ widthQ
  nlinarith only [hiQ]

lemma foldl_range_add (f : ℕ → ℚ) (n : ℕ) :
    (List.range n).foldl (fun s i => s+f i) 0 =
      ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ← ih]

lemma meanQ_eq_coarseMean (M n : ℕ) :
    meanQ M ((n : ℚ)/4096) = coarseMean M n := by
  unfold meanQ coarseMean
  rw [foldl_range_add]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

lemma final_geometry_of_final (M : ℕ) (w : Witness) (h : Final M w) :
    w.n*M^32 ≤ 4096*(M-4)^32 ∧
      shiftQ w-widthQ w ≤
        meanQ M (tiltQ w)-5*((M : ℚ)+1)/128 := by
  rcases h with ⟨hp, hm⟩
  refine ⟨hp, ?_⟩
  unfold shiftQ widthQ tiltQ
  rw [meanQ_eq_coarseMean]
  simpa [Witness.mid] using hm

lemma geometry_of_conditions (M : ℕ) (w : Witness)
    (hc : CoreConditions M w)
    (hm : ∀ i : Fin 33, ModeConditions (degree9 M) w i.val) :
    Geometry M w := by
  rcases hc with ⟨hnlo, hnhi, hh8, hRlo, hRhi, hBlo, hBhi, hxlen, hs16, hr64⟩
  refine ⟨hnlo, hnhi, hh8, hRlo, hRhi, hBlo, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨-, hl, hu⟩ := hm i
    constructor
    · exact_mod_cast hl
    · exact_mod_cast hu
  · have hsQ : (16*s4 M w : ℚ) ≤ ((w.su8^2 : ℕ) : ℚ) := by
      exact_mod_cast hs16
    unfold oldBudgetQ
    by_cases hdelta : 0 ≤ (w.dp : ℚ)+1/2-(w.gamma : ℚ)
    · rw [max_eq_right hdelta]
      have hleN : 2*w.gamma ≤ 2*w.dp+1 := by
        have hr : (2*(w.gamma : ℚ) ≤ 2*(w.dp : ℚ)+1) := by linarith
        exact_mod_cast hr
      rw [s4] at hsQ
      push_cast at hsQ
      rw [Nat.cast_sub hleN] at hsQ
      push_cast at hsQ
      nlinarith only [hsQ]
    · rw [max_eq_left (le_of_not_ge hdelta)]
      have hltN : 2*w.dp+1 < 2*w.gamma := by
        have hr : (w.dp : ℚ)+1/2-(w.gamma : ℚ) < 0 := lt_of_not_ge hdelta
        have hq : (2*(w.dp : ℚ)+1 : ℚ) < 2*(w.gamma : ℚ) := by linarith
        exact_mod_cast hq
      have hzero : 2*w.dp+1-2*w.gamma = 0 := by omega
      rw [s4, hzero] at hsQ
      push_cast at hsQ
      nlinarith only [hsQ]
  · have hrQ : (((w.su8+w.h8+4)^2 : ℕ) : ℚ) ≤ ((64*(w.R2-2) : ℕ) : ℚ) := by
      exact_mod_cast hr64
    have hR2 : 2 ≤ w.R2 := hRlo
    push_cast at hrQ
    rw [Nat.cast_sub hR2] at hrQ
    push_cast at hrQ
    unfold widthQ
    nlinarith only [hrQ]

lemma overlapCheck_at (M : ℕ) :
    ∀ (xs : List Witness) (i : ℕ),
      overlapCheck M xs = true → i+1 < xs.length →
        Adjacent M (atWitness xs i) (atWitness xs (i+1))
  | [], i, _, hi => by simp at hi
  | [a], i, _, hi => by simp at hi
  | a::b::rest, i, h, hi => by
    have hp := Bool.and_eq_true_iff.mp h
    cases i with
    | zero =>
      simpa [overlapCheck, atWitness] using of_decide_eq_true hp.1
    | succ i =>
      have hi' : i+1 < (b::rest).length := by
        simp only [List.length_cons] at hi ⊢
        omega
      have hh := overlapCheck_at M (b::rest) i hp.2 hi'
      simpa [atWitness] using hh

lemma lastWitness_eq_at (a : Witness) : ∀ rest,
    lastWitness a rest = atWitness (a::rest) ((a::rest).length-1)
  | [] => by simp [lastWitness, atWitness]
  | b::rest => by
    rw [lastWitness, lastWitness_eq_at b rest]
    simp [atWitness]

theorem rowGeometry_of_rowCheck (M : ℕ) (xs : List Witness)
    (h : rowCheck M xs = true) : RowGeometry M xs := by
  cases xs with
  | nil => simp [rowCheck] at h
  | cons a rest =>
    simp only [rowCheck] at h
    have h5 := Bool.and_eq_true_iff.mp h
    obtain ⟨hleft, hfinald⟩ := h5
    have h4 := Bool.and_eq_true_iff.mp hleft
    obtain ⟨hleft, hoverlap⟩ := h4
    have h3 := Bool.and_eq_true_iff.mp hleft
    obtain ⟨hleft, hscalard⟩ := h3
    have h2 := Bool.and_eq_true_iff.mp hleft
    obtain ⟨hmetad, hinitd⟩ := h2
    have hmeta : 256 ≤ M ∧ M ≤ 511 ∧ degree9 M =
        2*BinaryResearch.center (2*M) := of_decide_eq_true hmetad
    have hinit : Initial (degree9 M) a := of_decide_eq_true hinitd
    have hfinal : Final M (lastWitness a rest) := of_decide_eq_true hfinald
    have hsbool (i : Fin (a::rest).length) :
        scalarCheck M (degree9 M) (atWitness (a::rest) i.val) = true := by
      apply List.all_eq_true.mp hscalard
      rw [atWitness, List.getD_eq_getElem _ _ i.isLt]
      exact List.getElem_mem i.isLt
    have hgeom (i : Fin (a::rest).length) :
        Geometry M (atWitness (a::rest) i.val) := by
      have hs := hsbool i
      exact geometry_of_conditions M _ (core_of_scalar M (degree9 M) _ hs)
        (fun j => mode_of_scalar M (degree9 M) _ hs j.val j.isLt)
    have hpos (i : Fin (a::rest).length) : 0 < (atWitness (a::rest) i.val).n := by
      have hg := hgeom i
      rcases hg with ⟨hn, _⟩
      omega
    have hfirst : atWitness (a::rest) 0 = a := by simp [atWitness]
    have hlasteq : lastWitness a rest =
        atWitness (a::rest) ((a::rest).length-1) := lastWitness_eq_at a rest
    have hfinconv := final_geometry_of_final M
      (atWitness (a::rest) ((a::rest).length-1)) (by rwa [hlasteq] at hfinal)
    refine ⟨by simp, hgeom, ?_, ?_, ?_, hfinconv.1, hfinconv.2⟩
    · intro i
      have hi : i.val+1 < (a::rest).length := by omega
      have hAI := overlapCheck_at M (a::rest) i.val hoverlap hi
      have hbi : i.val+1 < (a::rest).length := hi
      exact adjacentQ_of_adjacent M _ _
        (hpos ⟨i.val+1, hbi⟩) hAI
    · rw [hfirst]
      exact hinit.1
    · rw [hfirst]
      exact initial_width_of_initial M a hmeta.2.2 hinit

/-- A separate Boolean for source coefficient replay. In particular,
checking the geometry alone cannot discharge this hypothesis. -/
def WitnessReplay (M : ℕ) (w : Witness) : Prop :=
  ∀ i : Fin 33,
    referenceCheck (M-(32-i.val)) (32-i.val) w.n w.B w.R2 (w.modeAt i.val) = true

instance (M : ℕ) (w : Witness) : Decidable (WitnessReplay M w) := by
  unfold WitnessReplay
  infer_instance

def replayCheck (M : ℕ) (xs : List Witness) : Bool :=
  decide (∀ i : Fin xs.length, WitnessReplay M (atWitness xs i.val))

noncomputable section

def tiltR (w : Witness) : ℝ := (w.n : ℝ)/4096
def widthR (w : Witness) : ℝ := (w.h8 : ℝ)/8
def shiftR (w : Witness) : ℝ := (w.modeAt 32 : ℝ)-(w.gamma : ℝ)
def xiR (M : ℕ) (w : Witness) (a : ℕ) : ℝ :=
  w.modeAt (32-(M-a))

lemma tilt_cast (w : Witness) : ((tiltQ w : ℚ) : ℝ) = tiltR w := by
  simp [tiltQ, tiltR]

lemma width_cast (w : Witness) : ((widthQ w : ℚ) : ℝ) = widthR w := by
  simp [widthQ, widthR]

lemma shift_cast (w : Witness) : ((shiftQ w : ℚ) : ℝ) = shiftR w := by
  simp [shiftQ, shiftR]

lemma mean_cast (M : ℕ) (y : ℚ) :
    ((meanQ M y : ℚ) : ℝ) = CentralIntervalChain.fineMean M 9 (y : ℝ) := by
  unfold meanQ CentralIntervalChain.fineMean CentralIntervalChain.fineTerm
    CentralIntervalChain.probability
  push_cast
  rfl

lemma xi_at_row (M : ℕ) (w : Witness) :
    xiR M w M = (w.modeAt 32 : ℝ) := by simp [xiR]

lemma geom_tilt (M : ℕ) (w : Witness) (hg : Geometry M w) :
    (3/8 : ℝ) ≤ tiltR w ∧ tiltR w ≤ 1 := by
  rcases hg with ⟨hn, hn', _⟩
  have ha : (1536 : ℝ) ≤ (w.n : ℝ) := by exact_mod_cast hn
  have hb : (w.n : ℝ) ≤ 4096 := by exact_mod_cast hn'
  unfold tiltR
  constructor <;> linarith

lemma radius_upper (S u h R : ℝ) (hS : 0 ≤ S) (hu : 0 ≤ u)
    (hh : 0 ≤ h) (hs : S ≤ u^2) (hr : (u+h+1/2)^2 ≤ R-2) :
    (Real.sqrt S+h+1/2)^2 ≤ R-2 := by
  have hsq := Real.sq_sqrt hS
  have h0 := Real.sqrt_nonneg S
  have hle : Real.sqrt S ≤ u := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h)
      (show 0 < Real.sqrt S+u by linarith)
    nlinarith only [hp, hsq, hs]
  have hp := mul_nonneg (sub_nonneg.mpr hle)
    (show 0 ≤ u+Real.sqrt S+2*h+1 by linarith)
  nlinarith only [hp, hr]

/-- Build an actual CoarseEnvelope with precisely the stored parameters. -/
def toEnvelope (M : ℕ) (w : Witness) (hM : 32 ≤ M)
    (hg : Geometry M w) (hc : WitnessReplay M w) :
    CoarseEnvelope M (tiltR w) :=
  CoarseEnvelope.ofOldSlack M (tiltR w) ((w.B : ℝ)/2^60)
    (w.R2 : ℝ) (w.gamma : ℝ) (widthR w) (w.dm : ℝ) (w.dp : ℝ)
    (xiR M w)
    (by
      rcases hg with ⟨_, _, _, _, _, hB, _⟩
      have h : (65536 : ℝ) ≤ (w.B : ℝ) := by exact_mod_cast hB
      norm_num at ⊢
      linarith)
    (by positivity)
    (by
      rcases hg with ⟨_, _, _, _, h, _⟩
      exact_mod_cast h)
    (by
      rcases hg with ⟨_, _, h, _⟩
      have hh : (4 : ℝ) ≤ (w.h8 : ℝ) := by exact_mod_cast h
      unfold widthR
      linarith)
    (by positivity) (by positivity) (by positivity)
    (by
      intro a ha ha' j
      let i : Fin 33 := ⟨32-(M-a), by omega⟩
      have hi : 32-i.val = M-a := by dsimp [i]; omega
      have hai : M-(32-i.val) = a := by omega
      have hs := referenceCheck_sound (M-(32-i.val)) (32-i.val)
        w.n w.B w.R2 (w.modeAt i.val) (hc i) j
      rw [hai, hi, Nat.add_sub_of_le ha'] at hs
      exact hs)
    (by
      intro a ha ha'
      rcases hg with ⟨_, _, _, _, _, _, hmode, _⟩
      let i : Fin 33 := ⟨32-(M-a), by omega⟩
      have hi : 32-i.val = M-a := by dsimp [i]; omega
      obtain ⟨hl, hu⟩ := hmode i
      rw [hi] at hu
      rw [xi_at_row]
      constructor
      · change -(w.dm : ℝ) ≤ (w.modeAt 32 : ℝ)-(w.modeAt i.val : ℝ)
        exact_mod_cast hl
      · change (w.modeAt 32 : ℝ)-(w.modeAt i.val : ℝ) ≤
          ((M-a : ℕ) : ℝ)+(w.dp : ℝ)
        exact_mod_cast hu)
    (by
      rcases hg with ⟨_, _, _, _, _, _, _, hs, hr⟩
      apply radius_upper _ ((w.su8 : ℝ)/8) _ _
      · positivity
      · positivity
      · unfold widthR; positivity
      · unfold oldBudgetQ at hs
        have hh := (Rat.cast_le (K := ℝ)).mpr hs
        push_cast at hh
        exact hh
      · unfold widthQ at hr
        unfold widthR
        have hh := (Rat.cast_le (K := ℝ)).mpr hr
        push_cast at hh
        exact hh)

lemma envelope_shift (M : ℕ) (w : Witness) (hM : 32 ≤ M)
    (hg : Geometry M w) (hc : WitnessReplay M w) :
    (toEnvelope M w hM hg hc).xi M-(toEnvelope M w hM hg hc).gamma =
      shiftR w := by
  change xiR M w M-(w.gamma : ℝ) = shiftR w
  rw [xi_at_row]
  rfl

lemma envelope_width (M : ℕ) (w : Witness) (hM : 32 ≤ M)
    (hg : Geometry M w) (hc : WitnessReplay M w) :
    (toEnvelope M w hM hg hc).h = widthR w := rfl

lemma adjacent_real (M : ℕ) (a b : Witness) (h : AdjacentQ M a b) :
    |shiftR b-shiftR a|+
      ((M : ℝ)+1)/2*(|tiltR b-tiltR a|/min (tiltR b) (tiltR a)) ≤
      widthR a+widthR b := by
  unfold AdjacentQ tiltQ shiftQ widthQ at h
  unfold tiltR shiftR widthR
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hh
  exact hh

/-- Positive W-th roots of the rational tilts. No floating root appears
in the certificate; the real root is used only by the analytic theorem. -/
def liftTilt (s : ℕ) (y : ℝ) : ℝ := y ^ (1 / ((2^s : ℕ) : ℝ))

lemma liftTilt_pow (s : ℕ) (y : ℝ) (hy : 0 < y) :
    liftTilt s y ^ (2^s : ℕ) = y := by
  unfold liftTilt
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
  have hw : ((2^s : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show 1 / ((2^s : ℕ) : ℝ) * ((2^s : ℕ) : ℝ) = 1 by field_simp [hw], Real.rpow_one]

lemma liftTilt_one (s : ℕ) : liftTilt s 1 = 1 := by
  simp [liftTilt]

lemma liftTilt_pos (s : ℕ) (y : ℝ) (hy : 0 < y) :
    0 < liftTilt s y := Real.rpow_pos_of_pos hy _

lemma liftTilt_le_one (s : ℕ) (y : ℝ) (hy : 0 < y) (hy1 : y ≤ 1) :
    liftTilt s y ≤ 1 := by
  by_contra! h
  have hp : (1 : ℝ)^(2^s : ℕ) < liftTilt s y ^ (2^s : ℕ) :=
    pow_lt_pow_left₀ h (by norm_num) (by positivity)
  rw [one_pow, liftTilt_pow s y hy] at hp
  linarith

/-- All original-row analytic premises are discharged by the finite
rational geometry and source replay. The conclusion is #345's actual
source family, on the whole center-to-N=128 shoulder band. -/
theorem actual_band_of_replay (s m q : ℕ) (xs : List Witness)
    (hs : 1 ≤ s) (hM : 256 ≤ levelRow s m) (hM' : levelRow s m ≤ 511)
    (hq : q ≤ 2) (hb : if q = 0 then True else 1 ≤ m)
    (hg : RowGeometry (levelRow s m) xs)
    (hc : replayCheck (levelRow s m) xs = true)
    (k : ℕ) (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m (s+9)
      (Real.exp (-(128:ℝ)/(m:ℝ)))-5*(m:ℝ)/128 ≤ (k:ℝ))
    (hkhi : (k:ℝ) ≤ (BinaryResearch.center (2*m):ℝ)-(q:ℝ)/2) :
    let F := sourceFamily m q
    0 < (F.coeff k : ℝ) ∧
    (F.coeff k : ℝ)^2 <
      (2:ℝ)^28*(m:ℝ)^2*((F.coeff k : ℝ)^2-
        (F.coeff (k-1):ℝ)*(F.coeff (k+1):ℝ)) ∧
    F.coeff (k-1)*F.coeff (k+1) < F.coeff k^2 := by
  let M := levelRow s m
  let n := xs.length-1
  rcases hg with ⟨hlen, hlocal, hadjQ, hfirst, hinitQ, hlast, hfinalQ⟩
  have hsource : ∀ i : Fin xs.length, WitnessReplay M (atWitness xs i.val) :=
    of_decide_eq_true hc
  let w (j : ℕ) := atWitness xs (min j n)
  have hwindex (j : ℕ) : min j n < xs.length := by
    have hmin := min_le_right j n
    dsimp [n] at hmin
    omega
  have wg (j : ℕ) : Geometry M (w j) := hlocal ⟨min j n, hwindex j⟩
  have wr (j : ℕ) : WitnessReplay M (w j) := hsource ⟨min j n, hwindex j⟩
  have h32 : 32 ≤ M := by dsimp [M]; omega
  let y (j : ℕ) := tiltR (w j)
  let z (j : ℕ) := liftTilt s (y j)
  let env (j : ℕ) := toEnvelope M (w j) h32 (wg j) (wr j)
  have hy (j : ℕ) : (3/8:ℝ) ≤ y j ∧ y j ≤ 1 := geom_tilt M (w j) (wg j)
  have hypos (j : ℕ) : 0 < y j := by linarith [(hy j).1]
  have hpow (j : ℕ) : (z j)^(2^s : ℕ) = y j :=
    liftTilt_pow s (y j) (hypos j)
  have hshift (j : ℕ) : (env j).xi M-(env j).gamma = shiftR (w j) :=
    envelope_shift M (w j) h32 (wg j) (wr j)
  have hwidth (j : ℕ) : (env j).h = widthR (w j) := rfl
  have hwfirst : w 0 = atWitness xs 0 := by simp [w]
  have hwlast : w n = atWitness xs (xs.length-1) := by simp [w, n]
  have hrootfirst : z 0 = 1 := by
    have h1 : y 0 = 1 := by
      change tiltR (w 0) = 1
      rw [hwfirst]
      unfold tiltR
      rw [hfirst]
      norm_num
    change liftTilt s (y 0) = 1
    rw [h1, liftTilt_one]
  have hMW : M*2^s ≤ m := by
    dsimp [M]
    rw [levelRow_eq_div s m]
    exact Nat.div_mul_le_self _ _
  have hdepth : m < 2^(s+9) := by
    have hlt := CentralIntervalChain.row_lt m (2^s) (by positivity)
    rw [← levelRow_eq_div s m] at hlt
    calc
      m < (M+1)*2^s := hlt
      _ ≤ 512*2^s := Nat.mul_le_mul_right _ (by dsimp [M]; omega)
      _ = 2^(s+9) := by
        rw [pow_add]
        norm_num
        ring
  have hrootlast : z n ≤ Real.exp (-(128:ℝ)/(m:ℝ)) := by
    apply CentralContiguousCover.final_root_bound m M (2^s) hM (by positivity) hMW
    rw [hpow]
    change tiltR (w n) ≤ _
    rw [hwlast]
    exact CentralContiguousCover.final_grid_of_cross M
      (atWitness xs (xs.length-1)).n 4096 hM (by decide) hlast
  have hover (j : ℕ) (hj : j < n) :
      |(env (j+1)).xi M-(env (j+1)).gamma-
        ((env j).xi M-(env j).gamma)|+
      ((M:ℝ)+1)/2*(|y (j+1)-y j|/min (y (j+1)) (y j)) ≤
      (env j).h+(env (j+1)).h := by
    rw [hshift (j+1), hshift j, hwidth j, hwidth (j+1)]
    have hj' : j < xs.length-1 := hj
    have h1 : j ≤ n := by omega
    have h2 : j+1 ≤ n := by omega
    have he := adjacent_real M (atWitness xs j) (atWitness xs (j+1))
      (hadjQ ⟨j, hj'⟩)
    simpa [y, w, min_eq_left h1, min_eq_left h2] using he
  have hi : |(BinaryResearch.center (2*M):ℝ)-
      ((env 0).xi M-(env 0).gamma)|+1 ≤ (env 0).h := by
    rw [hshift 0, hwidth 0, hwfirst]
    unfold shiftR widthR
    unfold shiftQ widthQ at hinitQ
    have hh := (Rat.cast_le (K := ℝ)).mpr hinitQ
    push_cast at hh
    exact hh
  have hf : (env n).xi M-(env n).gamma-(env n).h ≤
      CentralIntervalChain.fineMean M 9 (y n)-5*((M:ℝ)+1)/128 := by
    rw [hshift n, hwidth n, hwlast]
    have hyLast : y n = ((tiltQ (atWitness xs (xs.length-1)) : ℚ) : ℝ) := by
      change tiltR (w n) = _
      rw [hwlast, tilt_cast]
    rw [hyLast, ← mean_cast]
    have hq' : ((shiftQ (atWitness xs (xs.length-1)) -
          widthQ (atWitness xs (xs.length-1)) : ℚ):ℝ) ≤
        ((meanQ M (tiltQ (atWitness xs (xs.length-1))) -
          5*((M:ℚ)+1)/128 : ℚ):ℝ) := by exact_mod_cast hfinalQ
    push_cast at hq'
    simpa only [shift_cast, width_cast] using hq'
  exact actual_central_band_turan s 9 m q n hs hM hq hb hdepth z y env
    (Real.exp (-(128:ℝ)/(m:ℝ)))
    (fun j _ => liftTilt_pos s (y j) (hypos j))
    (fun j _ => liftTilt_le_one s (y j) (hypos j) (hy j).2)
    (fun j _ => (hpow j).symm) (fun j _ => (hy j).1)
    hrootfirst hrootlast hover hi hf k hk hklo hkhi

end

#print axioms toEnvelope
#print axioms actual_band_of_replay

end Swarm.BBFM7.CentralConcreteAssembly
