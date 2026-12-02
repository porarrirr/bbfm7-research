import Swarm.Contributions.BBFM7TerminalResidueSemantic

/-! Connect the literal positive bucket replay to the exact finite
digit-history recurrence. The comparison is componentwise for all
intermediate states, including the empty carry-count rows. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.TerminalBucketInvariant
open PositiveCarryReplay PositiveCarryResidue TerminalResidueReplay
open TerminalIntervalSoundness TerminalResidueSemantic

noncomputable section

def sum3F {α : Type*} (s : Finset α) (f : α → RTriple) : RTriple :=
  (∑ a∈s,(f a).1,∑ a∈s,(f a).2.1,∑ a∈s,(f a).2.2)

lemma rfold_sum (xs : List RTriple) (a : RTriple) :
    xs.foldl addMoments a =
      (a.1+(xs.map Prod.fst).sum,
       a.2.1+(xs.map (fun x => x.2.1)).sum,
       a.2.2+(xs.map (fun x => x.2.2)).sum) := by
  induction xs generalizing a with
  | nil => rcases a with ⟨a1,a2,a3⟩; simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    rcases x with ⟨x1,x2,x3⟩
    rcases a with ⟨a1,a2,a3⟩
    simp [addMoments,add_assoc]

lemma rsum_components (xs : List RTriple) :
    rsum xs=((xs.map Prod.fst).sum,(xs.map (fun x => x.2.1)).sum,
      (xs.map (fun x => x.2.2)).sum) := by
  rw [rsum,rfold_sum]
  simp [rz]

lemma rsum_append (xs ys : List RTriple) :
    rsum (xs++ys)=addMoments (rsum xs) (rsum ys) := by
  simp [rsum_components,addMoments,List.map_append,List.sum_append]

lemma rsum_range (n : ℕ) (f : ℕ → RTriple) :
    rsum ((List.range n).map f)=sum3F (range n) f := by
  induction n with
  | zero => simp [rsum,rz,sum3F]
  | succ n ih =>
    rw [List.range_succ,List.map_append,rsum_append,ih]
    simp [rsum,rz,addMoments,sum3F,Finset.sum_range_succ]

lemma sum3F_partition (n k : ℕ) (f : ℕ → RTriple) :
    sum3F (range n) f=addMoments
      (sum3F ((range n).filter (fun a => a<k)) f)
      (sum3F ((range n).filter (fun a => ¬a<k)) f) := by
  have h (g : ℕ → ℝ) : (∑ a∈range n,g a)=
      (∑ a∈(range n).filter (fun a => a<k),g a)+
      (∑ a∈(range n).filter (fun a => ¬a<k),g a) := by
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro a _
    by_cases ha : a<k <;> simp [ha]
  simp only [sum3F,addMoments,h]

lemma rsum_take_range (n k : ℕ) (f : ℕ → RTriple) :
    rsum (((List.range n).map f).take k)=
      sum3F ((range n).filter (fun a => a<k)) f := by
  rw [← List.map_take,List.take_range,rsum_range]
  have h : range (min k n)=(range n).filter (fun a => a<k) := by
    ext a
    simp only [mem_range,mem_filter,lt_min_iff,and_comm]
  rw [h]

lemma rsum_drop_range (n k : ℕ) (f : ℕ → RTriple) :
    rsum (((List.range n).map f).drop k)=
      sum3F ((range n).filter (fun a => ¬a<k)) f := by
  let xs := (List.range n).map f
  have hh := rsum_append (xs.take k) (xs.drop k)
  rw [List.take_append_drop] at hh
  change rsum ((List.range n).map f)=_ at hh
  rw [rsum_range] at hh
  have ht := rsum_take_range n k f
  change rsum (xs.take k)=_ at ht
  rw [ht,sum3F_partition n k f] at hh
  rcases hL : sum3F ((range n).filter (fun a => a<k)) f with ⟨a,b,c⟩
  rcases hR : sum3F ((range n).filter (fun a => ¬a<k)) f with ⟨d,e,g⟩
  rcases hx : rsum (xs.drop k) with ⟨u,v,w⟩
  rw [hL,hR,hx] at hh
  simp only [addMoments,Prod.mk.injEq,add_left_cancel_iff] at hh
  rcases hh with ⟨h1,h2,h3⟩
  simp [h1,h2,h3]

lemma bucket_poly (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (i c b : ℕ) (A L K : ℝ) :
    bucketPay D r B P C eps i c b (fun x => A*x^2+L*x+K)=
      A*(bucketPay D r B P C eps i c b (fun x => x^2))+
      L*(bucketPay D r B P C eps i c b id)+
      K*(bucketPay D r B P C eps i c b (fun _ => 1)) := by
  unfold bucketPay
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases h : prefixCount eps a i=c ∧ a i=b
  · simp [h]
    ring
  · simp [h]

lemma bucket_shift_first (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (i c b : ℕ) (t : ℝ) :
    bucketPay D r B P C eps i c b (fun x => x+t)=
      bucketPay D r B P C eps i c b id+
        t*bucketPay D r B P C eps i c b (fun _ => 1) := by
  simpa only [zero_mul,one_mul,zero_add] using bucket_poly D r B P C eps i c b 0 1 t

lemma bucket_shift_second (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (i c b : ℕ) (t : ℝ) :
    bucketPay D r B P C eps i c b (fun x => (x+t)^2)=
      bucketPay D r B P C eps i c b (fun x => x^2)+
        (2*t)*bucketPay D r B P C eps i c b id+
        t^2*bucketPay D r B P C eps i c b (fun _ => 1) := by
  have he : (fun x : ℝ => (x+t)^2)=fun x => 1*x^2+(2*t)*x+t^2 := by
    funext x
    ring
  rw [he,bucket_poly,one_mul]

/-- Each sum of exact buckets transforms by the same positive moment
update as the interval checker. -/
lemma aggregate_shift_first (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (i c : ℕ) (s : Finset ℕ) (t : ℝ) :
    (∑ b∈s,bucketPay D r B P C eps i c b (fun x => x+t))=
      (sum3F s (exactBucket D r B P C eps i c)).2.1+
      t*(sum3F s (exactBucket D r B P C eps i c)).1 := by
  simp_rw [bucket_shift_first,Finset.sum_add_distrib,← Finset.mul_sum]
  rfl

lemma aggregate_shift_second (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (i c : ℕ) (s : Finset ℕ) (t : ℝ) :
    (∑ b∈s,bucketPay D r B P C eps i c b (fun x => (x+t)^2))=
      (sum3F s (exactBucket D r B P C eps i c)).2.2+
      2*t*(sum3F s (exactBucket D r B P C eps i c)).2.1+
      t^2*(sum3F s (exactBucket D r B P C eps i c)).1 := by
  simp_rw [bucket_shift_second,Finset.sum_add_distrib,← Finset.mul_sum]
  rfl

theorem exact_step (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (i c b : ℕ) (hb : b<D (i+1)) :
    let lo := (range (D i)).filter (fun a => a≤2*b+eps i)
    let hi := (range (D i)).filter (fun a => ¬a≤2*b+eps i)
    exactBucket D r B P C eps (i+1) c b =
      addMoments
        (shiftMoments (B (i+1)*(b:ℝ)) (r (i+1)^b)
          (sum3F lo (exactBucket D r B P C eps i c)))
        (shiftMoments (B (i+1)*(b:ℝ)+C (i+1)) (r (i+1)^b*P (i+1))
          (if c=0 then rz else sum3F hi (exactBucket D r B P C eps i (c-1)))) := by
  intro lo hi
  have h1 := bucket_step D r B P C eps i c b hb (fun _ => (1:ℝ))
  have h2 := bucket_step D r B P C eps i c b hb id
  have h3 := bucket_step D r B P C eps i c b hb (fun x => x^2)
  simp only [id_eq] at h2
  by_cases hc : c=0
  · subst c
    simp only [Nat.lt_irrefl,and_false,ite_false,Finset.sum_const_zero,mul_zero,add_zero] at h1 h2 h3
    rw [← Finset.sum_filter] at h1 h2 h3
    rw [aggregate_shift_first] at h2
    rw [aggregate_shift_second] at h3
    apply Prod.ext
    · simpa [exactBucket,addMoments,shiftMoments,rz,sum3F,lo] using h1
    · apply Prod.ext
      · simpa [exactBucket,addMoments,shiftMoments,rz,sum3F,lo] using h2
      · simpa [exactBucket,addMoments,shiftMoments,rz,sum3F,lo] using h3
  · have hp : 0<c := Nat.pos_of_ne_zero hc
    simp only [hp,and_true] at h1 h2 h3
    rw [← Finset.sum_filter,← Finset.sum_filter] at h1 h2 h3
    rw [aggregate_shift_first,aggregate_shift_first] at h2
    rw [aggregate_shift_second,aggregate_shift_second] at h3
    apply Prod.ext
    · simpa [exactBucket,addMoments,shiftMoments,hc,sum3F,lo,hi] using h1
    · apply Prod.ext
      · simpa [exactBucket,addMoments,shiftMoments,hc,sum3F,lo,hi] using h2
      · simpa [exactBucket,addMoments,shiftMoments,hc,sum3F,lo,hi] using h3

lemma exact_zero_count (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (i c b : ℕ) (hc : i<c) :
    exactBucket D r B P C eps i c b=rz := by
  simp [exactBucket,bucket_zero_count D r B P C eps i c b hc,rz]

lemma exact_base (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (b : ℕ) (hb : b<D 0) :
    exactBucket D r B P C eps 0 0 b=shiftMoments (B 0*(b:ℝ)) (r 0^b) ro := by
  simp [exactBucket,bucket_base D r B P C eps 0 b hb,shiftMoments,ro]

def exactTable (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ) (i : ℕ) :
    List (List RTriple) :=
  (List.range (i+1)).map (fun c => (List.range (D i)).map
    (exactBucket D r B P C eps i c))

def TableRel := List.Forall₂ (List.Forall₂ Encl3)

lemma forall₂_map {α β γ : Type*} (R : β → γ → Prop)
    (xs : List α) (f : α → β) (g : α → γ)
    (h : ∀ x∈xs,R (f x) (g x)) :
    List.Forall₂ R (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons x xs ih =>
    exact List.Forall₂.cons (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

lemma forall₂_getD {α β : Type*} (R : α → β → Prop)
    (xs : List α) (ys : List β) (h : List.Forall₂ R xs ys)
    (a : α) (b : β) (hab : R a b) (i : ℕ) :
    R (xs.getD i a) (ys.getD i b) := by
  induction h generalizing i with
  | nil => simpa [List.getD] using hab
  | cons hxy htail ih =>
    cases i with
    | zero => simpa only [List.getD_cons_zero] using hxy
    | succ i => simpa only [List.getD_cons_succ] using ih i

lemma forall₂_take {α β : Type*} (R : α → β → Prop) (xs : List α) (ys : List β)
    (h : List.Forall₂ R xs ys) (k : ℕ) :
    List.Forall₂ R (xs.take k) (ys.take k) := by
  induction h generalizing k with
  | nil => simp
  | cons hxy htail ih =>
    cases k with
    | zero => exact List.Forall₂.nil
    | succ k => exact List.Forall₂.cons hxy (ih k)

lemma forall₂_drop {α β : Type*} (R : α → β → Prop) (xs : List α) (ys : List β)
    (h : List.Forall₂ R xs ys) (k : ℕ) :
    List.Forall₂ R (xs.drop k) (ys.drop k) := by
  induction h generalizing k with
  | nil => simp
  | cons hxy htail ih =>
    cases k with
    | zero => exact List.Forall₂.cons hxy htail
    | succ k => exact ih k

lemma exact_row (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ) (i c : ℕ) :
    (exactTable D r B P C eps i).getD c []=
      if c ≤ i then (List.range (D i)).map (exactBucket D r B P C eps i c) else [] := by
  unfold exactTable
  rw [List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases hc : c ≤ i
  · rw [List.getElem?_range (by omega),Option.map_some,Option.getD_some,ite_eq_left hc]
  · have hn : (List.range (i+1))[c]?=none := by
      apply List.getElem?_eq_none
      simp
      omega
    rw [hn,Option.map_none,Option.getD_none,ite_eq_right hc]

lemma row_take (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ) (i c k : ℕ) :
    rsum (((exactTable D r B P C eps i).getD c []).take k)=
      sum3F ((range (D i)).filter (fun a => a<k)) (exactBucket D r B P C eps i c) := by
  rw [exact_row]
  by_cases hc : c ≤ i
  · rw [ite_eq_left hc,rsum_take_range]
  · simp [hc,rsum,rz,sum3F,exact_zero_count D r B P C eps i c _ (by omega)]

lemma row_drop (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ) (i c k : ℕ) :
    rsum (((exactTable D r B P C eps i).getD c []).drop k)=
      sum3F ((range (D i)).filter (fun a => ¬a<k)) (exactBucket D r B P C eps i c) := by
  rw [exact_row]
  by_cases hc : c ≤ i
  · rw [ite_eq_left hc,rsum_drop_range]
  · simp [hc,rsum,rz,sum3F,exact_zero_count D r B P C eps i c _ (by omega)]

def boxStart (rs : List Row) : List (List Triple) :=
  let r0 := rs.getD 0 default
  [(List.range (rad rs.length 0)).map (fun a : ℕ =>
    shift tone (point (r0.ac*(a:ℚ))) (roundBox (bpow r0.ratio a)))]

def boxStep (rs : List Row) (parity : ℕ) (ps : List Box) (cs : List ℚ)
    (v : List (List Triple)) (j : ℕ) : List (List Triple) :=
  let i := j+1
  let e := (parity/2^j)%2
  let r := rs.getD i default
  let P := ps.getD i bone
  let C := cs.getD i 0
  (List.range (i+1)).map (fun cnt =>
    let below := v.getD cnt []
    let above := if cnt=0 then [] else v.getD (cnt-1) []
    (List.range (rad rs.length i)).map (fun b =>
      let k := 2*b+e+1
      let x := r.ac*(b:ℚ)
      let w := bpow r.ratio b
      tadd (shift (tsum (below.take k)) (point x) (roundBox w))
        (shift (tsum (above.drop k)) (point (x+C)) (roundBox (exactMul w P)))))

lemma boxStart_sound (rs : List Row) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (hr : Encl (rs.getD 0 default).ratio (r 0))
    (hB : 0≤(rs.getD 0 default).ac)
    (he : B 0=((rs.getD 0 default).ac:ℝ)) :
    TableRel (boxStart rs) (exactTable (rad rs.length) r B P C eps 0) := by
  unfold TableRel boxStart exactTable
  simp only [Nat.zero_add,List.range_succ,List.range_zero,List.nil_append,List.map_cons,List.map_nil]
  apply List.Forall₂.cons _ List.Forall₂.nil
  apply forall₂_map
  intro a ha
  rw [exact_base _ _ _ _ _ _ a (List.mem_range.mp ha),he]
  have h := shift3 tone ro _ _ _ _ one3
    (point_encl ((rs.getD 0 default).ac*(a:ℚ)) (mul_nonneg hB (by positivity)))
    (round_encl _ _ (pow_encl _ _ hr a))
  push_cast at h
  exact h

lemma boxStep_sound (rs : List Row) (parity : ℕ) (ps : List Box) (cs : List ℚ)
    (r B P C : ℕ → ℝ) (eps : ℕ → ℕ) (v : List (List Triple)) (j : ℕ)
    (hv : TableRel v (exactTable (rad rs.length) r B P C eps j))
    (hr : Encl (rs.getD (j+1) default).ratio (r (j+1)))
    (hP : Encl (ps.getD (j+1) bone) (P (j+1)))
    (hB : 0≤(rs.getD (j+1) default).ac)
    (hC : 0≤cs.getD (j+1) 0)
    (heB : B (j+1)=((rs.getD (j+1) default).ac:ℝ))
    (heC : C (j+1)=(cs.getD (j+1) 0:ℝ))
    (he : eps j=(parity/2^j)%2) :
    TableRel (boxStep rs parity ps cs v j)
      (exactTable (rad rs.length) r B P C eps (j+1)) := by
  unfold TableRel boxStep exactTable
  apply forall₂_map
  intro cnt _
  apply forall₂_map
  intro b hb
  let k := 2*b+eps j+1
  have hbelow := forall₂_getD (List.Forall₂ Encl3) _ _ hv [] []
    List.Forall₂.nil cnt
  have htake := tsum_encl _ _ (forall₂_take Encl3 _ _ hbelow k)
  rw [row_take] at htake
  have habove :
      List.Forall₂ Encl3 (if cnt=0 then [] else v.getD (cnt-1) [])
        (if cnt=0 then [] else (exactTable (rad rs.length) r B P C eps j).getD (cnt-1) []) := by
    by_cases hc : cnt=0
    · simp [hc]
    · rw [ite_eq_right hc,ite_eq_right hc]
      exact forall₂_getD (List.Forall₂ Encl3) _ _ hv [] [] List.Forall₂.nil (cnt-1)
  have hdrop := tsum_encl _ _ (forall₂_drop Encl3 _ _ habove k)
  have hs : rsum ((if cnt=0 then [] else
      (exactTable (rad rs.length) r B P C eps j).getD (cnt-1) []).drop k)=
      if cnt=0 then rz else sum3F ((range (rad rs.length j)).filter (fun a => ¬a<k))
        (exactBucket (rad rs.length) r B P C eps j (cnt-1)) := by
    by_cases hc : cnt=0
    · simp [hc,rsum]
    · simp only [hc,ite_false,row_drop]
  rw [hs] at hdrop
  have hx := point_encl ((rs.getD (j+1) default).ac*(b:ℚ))
    (mul_nonneg hB (by positivity))
  have hxc := point_encl ((rs.getD (j+1) default).ac*(b:ℚ)+cs.getD (j+1) 0)
    (add_nonneg (mul_nonneg hB (by positivity)) hC)
  have hw := pow_encl _ _ hr b
  have h := add3 _ _ _ _
    (shift3 _ _ _ _ _ _ htake hx (round_encl _ _ hw))
    (shift3 _ _ _ _ _ _ hdrop hxc (round_encl _ _ (exact_mul_encl _ _ _ _ hw hP)))
  have hcut : ∀ a : ℕ,a<k ↔ a≤2*b+eps j := by intro a; dsimp [k]; omega
  simp only [hcut] at h
  push_cast at h
  rw [← heB,← heC] at h
  rw [exact_step (rad rs.length) r B P C eps j cnt b (List.mem_range.mp hb)]
  simpa only [← he,k] using h

/-- Induction over the ORIGINAL foldl. No hypothesis about an
intermediate real bucket or the result of the DP is assumed. -/
theorem residueBuckets_sound (rs : List Row) (par : ℕ) (ps : List Box) (cs : List ℚ)
    (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (hn : 0<rs.length)
    (hr : ∀ i<rs.length,Encl (rs.getD i default).ratio (r i))
    (hP : ∀ i<rs.length,Encl (ps.getD i bone) (P i))
    (hB : ∀ i<rs.length,0≤(rs.getD i default).ac)
    (hC : ∀ i<rs.length,0≤cs.getD i 0)
    (heB : ∀ i<rs.length,B i=((rs.getD i default).ac:ℝ))
    (heC : ∀ i<rs.length,C i=(cs.getD i 0:ℝ))
    (he : ∀ j<rs.length-1,eps j=(par/2^j)%2) :
    TableRel (residueBuckets rs par ps cs)
      (exactTable (rad rs.length) r B P C eps (rs.length-1)) := by
  have aux : ∀ i<rs.length,TableRel
      ((List.range i).foldl (boxStep rs par ps cs) (boxStart rs))
      (exactTable (rad rs.length) r B P C eps i) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact boxStart_sound rs r B P C eps (hr 0 hn) (hB 0 hn) (heB 0 hn)
    | succ i ih =>
      intro hi
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact boxStep_sound rs par ps cs r B P C eps _ i (ih (by omega))
        (hr _ hi) (hP _ hi) (hB _ hi) (hC _ hi) (heB _ hi) (heC _ hi) (he i (by omega))
  exact aux (rs.length-1) (by omega)

end

#print axioms exact_step
#print axioms residueBuckets_sound
end Swarm.BBFM7.TerminalBucketInvariant
