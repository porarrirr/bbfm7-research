import Swarm.Contributions.BBFM7TerminalBucketInvariant
import Swarm.Contributions.BBFM7TerminalClassPayoff

/-! The cumulative buckets are the actual residue classes used by
literal_joint_terminal_payment. This connects the output of the
unchanged rational checker to the dependent source payoff. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.TerminalCumulativeSoundness
open PositiveCarryReplay PositiveCarryResidue TerminalResidueReplay
open TerminalIntervalSoundness TerminalResidueSemantic TerminalBucketInvariant
open TerminalClassPayoff TerminalResidueMixture FiniteGeometricCompletion
open LiteralJointPrefix SourcePathKernel.JointMoments.AggregateLoss

noncomputable section
local instance : DecidableEq (ℕ → ℕ) := Classical.decEq _

lemma forall₂_length {α β : Type*} (R : α → β → Prop) (xs : List α) (ys : List β)
    (h : List.Forall₂ R xs ys) : xs.length=ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

lemma map_tsum_rel (xs : List (List Triple)) (ys : List (List RTriple))
    (h : TableRel xs ys) : List.Forall₂ Encl3 (xs.map tsum) (ys.map rsum) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hxy _ ih => exact List.Forall₂.cons (tsum_encl _ _ hxy) ih

lemma getD_range_map {α : Type*} (f : ℕ → α) (n i : ℕ) (a : α) (hi : i<n) :
    ((List.range n).map f).getD i a=f i := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]
  rfl

theorem cumulative_entry (bs : List (List Triple)) (ys : List (List RTriple))
    (h : TableRel bs ys) (j : ℕ) (hj : j<ys.length) :
    Encl3 ((cumulative bs).getD j tzero) (rsum ((ys.take (j+1)).map rsum)) := by
  have hlen := forall₂_length (List.Forall₂ Encl3) bs ys h
  unfold cumulative
  rw [getD_range_map _ _ _ _ (by omega)]
  exact tsum_encl _ _ (map_tsum_rel _ _ (forall₂_take _ _ _ h (j+1)))


lemma map_getD_triple (xs : List Triple) (f : Triple → Option (ℚ×ℚ×ℚ)) (j : ℕ)
    (d : Triple) (e : Option (ℚ×ℚ×ℚ)) (h : j<xs.length) :
    (xs.map f).getD j e=f (xs.getD j d) := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map]
  rw [List.getD_eq_getElem?_getD]
  cases hh : xs[j]? with
  | none =>
    have hlt := List.getElem?_eq_none_iff.mp hh
    omega
  | some x => rfl

theorem exact_cumulative (h j : ℕ) (hj : j≤h) (r B : ℕ → ℝ) (eps : ℕ → ℕ) :
    rsum (((exactTable (radix h) r B (PositiveCarryResidue.suffixRatio h r)
      (PositiveCarryResidue.suffixScore h B) eps h).take (j+1)).map rsum)=
      moments ((box (h+1) (radix h)).filter (fun a => forcedCount h eps a≤j))
        (residueWeight h r eps) (residueScore h B eps) := by
  unfold exactTable
  rw [← List.map_take,List.take_range,min_eq_left (by omega),List.map_map,rsum_range]
  simp only [sum3F]
  simp_rw [Function.comp_apply,rsum_range]
  have h1 := final_class_pay h j r B eps (fun _ => (1:ℝ))
  have h2 := final_class_pay h j r B eps id
  have h3 := final_class_pay h j r B eps (fun x => x^2)
  simp only [mul_one] at h1
  simp only [id_eq] at h2
  apply Prod.ext
  · simpa only [sum3F,exactBucket,moments] using h1.symm
  · apply Prod.ext
    · simpa only [sum3F,exactBucket,moments] using h2.symm
    · simpa only [sum3F,exactBucket,moments] using h3.symm

def ratPrefix (rs : List Row) : ℕ → ℝ := fun i => ((rs.getD i default).ac:ℝ)

def psOf (rs : List Row) : List Box :=
  (List.range rs.length).map (PositiveCarryReplay.suffixRatio rs)

def csOf (rs : List Row) : List ℚ :=
  (List.range rs.length).map (PositiveCarryReplay.suffixScore rs)

def realIncrements (h : ℕ) (r B : ℕ → ℝ) : List (ℝ×ℝ) :=
  (List.range (h+1)).map (fun j =>
    (PositiveCarryResidue.suffixRatio h r j,PositiveCarryResidue.suffixScore h B j))

lemma zip_maps {α β γ : Type*} (xs : List α) (f : α → β) (g : α → γ) :
    (xs.map f).zip (xs.map g)=xs.map (fun i => (f i,g i)) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- All the real inputs are literal suffix products and scores, not a
separate free set of moment assumptions. -/
theorem class_raw_enclosed (rs : List Row) (h par j : ℕ) (hn : rs.length=h+1)
    (hj : j≤h) (r : ℕ → ℝ) (eps : ℕ → ℕ)
    (hr : ∀ i≤h,Encl (rs.getD i default).ratio (r i))
    (hB : ∀ i≤h,0≤(rs.getD i default).ac)
    (hP : ∀ i≤h,Encl (PositiveCarryReplay.suffixRatio rs i)
      (PositiveCarryResidue.suffixRatio h r i))
    (hC : ∀ i≤h,0≤PositiveCarryReplay.suffixScore rs i)
    (heC : ∀ i≤h,(PositiveCarryReplay.suffixScore rs i:ℝ)=
      PositiveCarryResidue.suffixScore h (ratPrefix rs) i)
    (he : ∀ i<h,eps i=(par/2^i)%2) :
    Encl3 ((cumulative (residueBuckets rs par (psOf rs) (csOf rs))).getD j tzero)
      (moments ((box (h+1) (radix h)).filter (fun a => forcedCount h eps a≤j))
        (residueWeight h r eps) (residueScore h (ratPrefix rs) eps)) := by
  have hrel := residueBuckets_sound rs par (psOf rs) (csOf rs) r (ratPrefix rs)
    (PositiveCarryResidue.suffixRatio h r)
    (PositiveCarryResidue.suffixScore h (ratPrefix rs)) eps (by omega)
    (fun i hi => hr i (by omega))
    (fun i hi => by unfold psOf; rw [getD_range_map _ _ _ _ hi]; exact hP i (by omega))
    (fun i hi => hB i (by omega))
    (fun i hi => by unfold csOf; rw [getD_range_map _ _ _ _ hi]; exact hC i (by omega))
    (fun _ _ => rfl)
    (fun i hi => by unfold csOf; rw [getD_range_map _ _ _ _ hi]; exact (heC i (by omega)).symm)
    (fun i hi => he i (by omega))
  have hd : rad rs.length=radix h := by
    funext i
    simp [rad,radix,hn]
  rw [hd,show rs.length-1=h by omega] at hrel
  have hc := cumulative_entry _ _ hrel j (by simp [exactTable]; omega)
  rw [exact_cumulative h j hj] at hc
  exact hc

theorem class_replay_entry (rs : List Row) (h par j : ℕ) (hn : rs.length=h+1)
    (hj : j≤h) (a : ℚ×ℚ×ℚ)
    (ha : (classMoments rs par).getD j none=some a) :
    classMoment (psOf rs) (csOf rs)
      ((cumulative (residueBuckets rs par (psOf rs) (csOf rs))).getD j tzero)=some a := by
  have hj' : j<rs.length := by omega
  unfold classMoments at ha
  split at ha
  · simp [List.getD] at ha
  · dsimp only at ha
    split at ha
    · simp [List.getD] at ha
    · have hlen : (cumulative (residueBuckets rs par (psOf rs) (csOf rs))).length=rs.length := by
        unfold cumulative
        simp only [List.length_map,List.length_range]
        -- Each transition has i+1 count rows; the initial table has one.
        have hstep : ∀ i, ((List.range i).foldl (boxStep rs par (psOf rs) (csOf rs))
            (boxStart rs)).length=i+1 := by
          intro i
          induction i with
          | zero => simp [boxStart]
          | succ i ih =>
            rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
            simp [boxStep]
        have ht := hstep (rs.length-1)
        change (residueBuckets rs par (psOf rs) (csOf rs)).length=rs.length
        change ((List.range (rs.length-1)).foldl (boxStep rs par (psOf rs) (csOf rs))
          (boxStart rs)).length=rs.length
        omega
      change ((cumulative (residueBuckets rs par (psOf rs) (csOf rs))).map
        (classMoment (psOf rs) (csOf rs))).getD j none=some a at ha
      rwa [map_getD_triple (cumulative (residueBuckets rs par (psOf rs) (csOf rs)))
        (classMoment (psOf rs) (csOf rs)) j tzero none (by rw [hlen]; exact hj')] at ha


lemma literal_pair_relation (rs : List Row) (h : ℕ) (hn : rs.length=h+1)
    (r : ℕ → ℝ)
    (hP : ∀ i≤h,Encl (PositiveCarryReplay.suffixRatio rs i)
      (PositiveCarryResidue.suffixRatio h r i))
    (hPlt : ∀ i≤h,(PositiveCarryReplay.suffixRatio rs i).hi<1)
    (hC : ∀ i≤h,0≤PositiveCarryReplay.suffixScore rs i)
    (heC : ∀ i≤h,(PositiveCarryReplay.suffixScore rs i:ℝ)=
      PositiveCarryResidue.suffixScore h (ratPrefix rs) i) :
    List.Forall₂ PairEncl ((psOf rs).zip (csOf rs))
      (realIncrements h r (ratPrefix rs)) := by
  unfold psOf csOf realIncrements
  rw [zip_maps,hn]
  apply forall₂_map
  intro i hi
  have hh : i≤h := by have := List.mem_range.mp hi; omega
  exact ⟨hP i hh,hPlt i hh,hC i hh,(heC i hh).symm⟩

/-- Actual source expectation of the adverse square and positive part.
All mathematical cumulative-class hypotheses in #472 have been replaced
by the literal rational classMoment results and their two directed
scalar bounds. The remaining interval input facts concern only the
rows and suffix products, never the dependent source moments. -/
theorem actual_from_class_replay (rs : List Row) (h m tail : ℕ)
    (hn : rs.length=h+1) (z : ℝ) (hz : 0<z) (hm : m<2^(h+1+tail))
    (par : ℕ) (he : ∀ i<h,(m/2^i)%2=(par/2^i)%2)
    (hr : ∀ i≤h,Encl (rs.getD i default).ratio (actualRatio z i))
    (hB : ∀ i≤h,0≤(rs.getD i default).ac)
    (hP : ∀ i≤h,Encl (PositiveCarryReplay.suffixRatio rs i)
      (PositiveCarryResidue.suffixRatio h (actualRatio z) i))
    (hPlt : ∀ i≤h,(PositiveCarryReplay.suffixRatio rs i).hi<1)
    (hC : ∀ i≤h,0≤PositiveCarryReplay.suffixScore rs i)
    (heC : ∀ i≤h,(PositiveCarryReplay.suffixScore rs i:ℝ)=
      PositiveCarryResidue.suffixScore h (ratPrefix rs) i)
    (S : ℝ) (Slo : ℚ) (hS : 0≤S) (hlo : (Slo:ℝ)≤S)
    (A An : ℝ)
    (ha : ∀ j≤h,∃ ml mh V : ℚ,
      (classMoments rs par).getD j none=some (ml,mh,V) ∧
      ((V+(max 0 (mh-Slo))^2:ℚ):ℝ)≤A ∧
      (up ((su (V+(mh-Slo)^2)+(mh-Slo))/2):ℝ)≤An) :
    jointExpect (h+1+tail) m m 0 z
      (fun l => squarePay S (∑ i∈range (h+1),ratPrefix rs i*(l i:ℝ)))≤A ∧
    jointExpect (h+1+tail) m m 0 z
      (fun l => positivePay S (∑ i∈range (h+1),ratPrefix rs i*(l i:ℝ)))≤An := by
  let B := ratPrefix rs
  let r := actualRatio z
  let eps := LiteralJointPrefix.parity m
  let K := m/2^h+1
  let s := box (h+1) (radix h)
  let w := residueWeight h r eps
  let x := residueScore h B eps
  let R := literalIncrements z h B
  have hBall : ∀ i,0≤B i := by
    intro i
    by_cases hi : i≤h
    · change 0≤((rs.getD i default).ac:ℝ)
      exact_mod_cast hB i hi
    · have hh : rs[i]?=none := List.getElem?_eq_none_iff.mpr (by omega)
      simp [B,ratPrefix,List.getD_eq_getElem?_getD,hh]
      rw [show (default:Row).ac=0 by rfl]
  have hp : List.Forall₂ PairEncl ((psOf rs).zip (csOf rs)) R :=
    literal_pair_relation rs h hn r hP hPlt hC heC
  have hclasses : ∀ j≤h,
      (∑ a∈s.filter (fun a => forcedCount h eps a≤j),
        w a*(score K R (squarePay S) (x a)-A))≤0 ∧
      (∑ a∈s.filter (fun a => forcedCount h eps a≤j),
        w a*(score K R (positivePay S) (x a)-An))≤0 := by
    intro j hj
    obtain ⟨ml,mh,V,hval,hA,hAn⟩ := ha j hj
    have ht := class_raw_enclosed rs h par j hn hj r eps hr hB hP hC heC he
    have hacc := class_replay_entry rs h par j hn hj (ml,mh,V) hval
    have hw : ∀ a∈s.filter (fun a => forcedCount h eps a≤j),0≤w a := by
      intro a _
      exact literalResidue_nonneg z hz h eps a
    have hx : ∀ a∈s.filter (fun a => forcedCount h eps a≤j),0≤x a := by
      intro a _
      unfold x residueScore
      apply add_nonneg
      · exact sum_nonneg (fun i _ => mul_nonneg (hBall i) (by positivity))
      · apply sum_nonneg
        intro i _
        unfold PositiveCarryResidue.suffixScore
        exact mul_nonneg (sum_nonneg (fun k _ => mul_nonneg (hBall k) (by positivity))) (by positivity)
    have hh := directed_class_payment _ w x hw hx _ _ R _ ml mh V ht hp hacc K S Slo hS hlo
    constructor
    · refine le_trans (sum_le_sum ?_) hh.1
      intro a ha
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hA _) (hw a ha)
    · refine le_trans (sum_le_sum ?_) hh.2
      intro a ha
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hAn _) (hw a ha)
  have hall (j : ℕ) (_hj : j≤h+1) :
      (∑ a∈s.filter (fun a => forcedCount h eps a≤j),
        w a*(score K R (squarePay S) (x a)-A))≤0 ∧
      (∑ a∈s.filter (fun a => forcedCount h eps a≤j),
        w a*(score K R (positivePay S) (x a)-An))≤0 := by
    by_cases hj : j≤h
    · exact hclasses j hj
    · have heq : s.filter (fun a => forcedCount h eps a≤j)=
          s.filter (fun a => forcedCount h eps a≤h) := by
        ext a
        have hh : forcedCount h eps a≤h := count_le eps a h
        simp [hh,hh.trans (by omega : h≤j)]
      rw [heq]
      exact hclasses h le_rfl
  exact ⟨actual_joint_terminal_payment z hz m h tail hm B hBall (squarePay S)
      (squarePay_mono S hS) A (fun j hj => (hall j hj).1),
    actual_joint_terminal_payment z hz m h tail hm B hBall (positivePay S)
      (positivePay_mono S) An (fun j hj => (hall j hj).2)⟩

end

#print axioms class_raw_enclosed
#print axioms actual_from_class_replay
end Swarm.BBFM7.TerminalCumulativeSoundness
