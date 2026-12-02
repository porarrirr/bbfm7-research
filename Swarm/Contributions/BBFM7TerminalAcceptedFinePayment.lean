import Swarm.Contributions.BBFM7TerminalPhysicalRows

/-! The successful ORIGINAL classCosts fold bounds the actual physical
fine-prefix signed displacement. No new scalar certificate is introduced. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.TerminalAcceptedFinePayment
open PositiveCarryReplay PositiveCarryResidue TerminalResidueReplay
open TerminalResidueMixture TerminalIntervalSoundness TerminalCumulativeSoundness
open TerminalPhysicalRows LiteralJointPrefix
open SourcePathKernel.JointMoments.AggregateLoss

noncomputable section

abbrev costOf (Slo Shi : ℚ) (x : ℚ×ℚ×ℚ) : ℚ×ℚ :=
  let (_,mh,v) := x
  let d := mh-Slo
  (su (Shi^2+v+(max 0 d)^2),up ((su (v+d^2)+d)/2))

abbrev costStep (Slo Shi : ℚ) (acc : Option (ℚ×ℚ))
    (x : Option (ℚ×ℚ×ℚ)) : Option (ℚ×ℚ) :=
  match acc,x with
  | some a,some x =>
    let c := costOf Slo Shi x
    some (max a.1 c.1,max a.2 c.2)
  | _,_ => none

abbrev parityStep (rs : List Row) (Slo Shi : ℚ)
    (acc : Option (ℚ×ℚ)) (e : ℕ) : Option (ℚ×ℚ) :=
  (classMoments rs e).foldl (costStep Slo Shi) acc

abbrev rawCosts (rs : List Row) (H : ℕ) (zl zu : ℚ) : Option (ℚ×ℚ) :=
  (List.range (2^(H-1))).foldl
    (parityStep (rs.take H) (4/(1-zl)) (4/(1-zu))) (some (0,0))

def CostLE (a b : ℚ×ℚ) : Prop := a.1≤b.1 ∧ a.2≤b.2

lemma cost_refl (a : ℚ×ℚ) : CostLE a a := ⟨le_rfl,le_rfl⟩
lemma cost_trans (a b c : ℚ×ℚ) (h₁ : CostLE a b) (h₂ : CostLE b c) :
    CostLE a c := ⟨h₁.1.trans h₂.1,h₁.2.trans h₂.2⟩

lemma cost_none (Slo Shi : ℚ) (xs : List (Option (ℚ×ℚ×ℚ))) :
    xs.foldl (costStep Slo Shi) none=none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> exact ih

theorem cost_fold_sound (Slo Shi : ℚ) (xs : List (Option (ℚ×ℚ×ℚ)))
    (a : Option (ℚ×ℚ)) (out : ℚ×ℚ)
    (ha : xs.foldl (costStep Slo Shi) a=some out) :
    (∃ v,a=some v ∧ CostLE v out) ∧
      ∀ x∈xs,∃ v,x=some v ∧ CostLE (costOf Slo Shi v) out := by
  induction xs generalizing a with
  | nil =>
    exact ⟨⟨out,ha,cost_refl out⟩,by simp⟩
  | cons x xs ih =>
    cases a with
    | none => rw [cost_none] at ha; contradiction
    | some a =>
      cases x with
      | none =>
        change xs.foldl (costStep Slo Shi) none=some out at ha
        rw [cost_none] at ha
        contradiction
      | some x =>
        let c := costOf Slo Shi x
        let v := (max a.1 c.1,max a.2 c.2)
        have hh : xs.foldl (costStep Slo Shi) (some v)=some out := ha
        obtain ⟨⟨y,hy,hyo⟩,ht⟩ := ih _ hh
        have he : v=y := Option.some.inj hy
        subst y
        refine ⟨⟨a,rfl,cost_trans _ _ _ ⟨le_max_left _ _,le_max_left _ _⟩ hyo⟩,?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with heq | hmem
        · subst q
          exact ⟨x,rfl,cost_trans _ _ _ ⟨le_max_right _ _,le_max_right _ _⟩ hyo⟩
        · exact ht q hmem

theorem parity_fold_sound (rs : List Row) (Slo Shi : ℚ)
    (es : List ℕ) (a : Option (ℚ×ℚ)) (out : ℚ×ℚ)
    (ha : es.foldl (parityStep rs Slo Shi) a=some out) :
    (∃ v,a=some v ∧ CostLE v out) ∧
    ∀ e∈es,∀ x∈classMoments rs e,∃ v,x=some v ∧ CostLE (costOf Slo Shi v) out := by
  induction es generalizing a with
  | nil => exact ⟨⟨out,ha,cost_refl out⟩,by simp⟩
  | cons e es ih =>
    have hh : es.foldl (parityStep rs Slo Shi) (parityStep rs Slo Shi a e)=some out := ha
    obtain ⟨⟨mid,hm,hmout⟩,ht⟩ := ih _ hh
    obtain ⟨⟨v,hv,hvm⟩,hclass⟩ := cost_fold_sound Slo Shi _ a mid hm
    refine ⟨⟨v,hv,cost_trans _ _ _ hvm hmout⟩,?_⟩
    intro e' he' x hx
    rcases List.mem_cons.mp he' with heq | hmem
    · subst e'
      obtain ⟨q,hq,hqm⟩ := hclass x hx
      exact ⟨q,hq,cost_trans _ _ _ hqm hmout⟩
    · exact ht e' hmem x hx

/-- Extract the all-class raw maxima from the original, unchanged
classCosts result, before the conservative scaling and coarse payment. -/
theorem original_costs_extract (rs : List Row) (H : ℕ) (zl zu : ℚ)
    (out : ℚ×ℚ) (ha : classCosts rs H zl zu=some out) :
    2≤H ∧ H≤6 ∧ ∃ a : ℚ×ℚ, rawCosts rs H zl zu=some a ∧
      CostLE (0,0) a ∧
      out=(up (a.1/sl M+1/10^9+sumQ ((rs.drop H).map coarseSq)),
           up (a.2/sl M+1/10^9+sumQ ((rs.drop H).map coarseFirst))) ∧
      ∀ e<2^(H-1),∀ x∈classMoments (rs.take H) e,
        ∃ v,x=some v ∧ CostLE (costOf (4/(1-zl)) (4/(1-zu)) v) a := by
  unfold classCosts at ha
  dsimp at ha
  split at ha
  · contradiction
  · rename_i hg
    have hH : 2≤H ∧ H≤6 := by omega
    replace ha : (match rawCosts rs H zl zu with
      | none => none
      | some (A,An) => some
          (up (A/sl M+1/10^9+sumQ ((rs.drop H).map coarseSq)),
           up (An/sl M+1/10^9+sumQ ((rs.drop H).map coarseFirst))))=some out := by
      rw [← ha]
      congr 1
      unfold rawCosts parityStep
      congr 1
      funext acc e
      congr 1
      funext a b
      rcases a with _ | ⟨A, An⟩ <;> rcases b with _ | ⟨_, mh, v⟩ <;> rfl
    cases hc : rawCosts rs H zl zu with
    | none => simp [hc] at ha
    | some a =>
      rw [hc] at ha
      have hh := parity_fold_sound (rs.take H) (4/(1-zl)) (4/(1-zu))
        (List.range (2^(H-1))) (some (0,0)) a hc
      obtain ⟨⟨v,hv,hva⟩,hall⟩ := hh
      have he : (0,0)=v := Option.some.inj hv
      subst v
      refine ⟨hH.1,hH.2,a,rfl,hva,(Option.some.inj ha).symm,?_⟩
      intro e he
      exact hall e (List.mem_range.mpr he)

lemma residueBuckets_length (rs : List Row) (e : ℕ) (ps : List Box) (cs : List ℚ)
    (hn : 0<rs.length) : (residueBuckets rs e ps cs).length=rs.length := by
  have h : ∀ i,((List.range i).foldl
      (TerminalBucketInvariant.boxStep rs e ps cs)
      (TerminalBucketInvariant.boxStart rs)).length=i+1 := by
    intro i
    induction i with
    | zero => simp [TerminalBucketInvariant.boxStart]
    | succ i ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      simp [TerminalBucketInvariant.boxStep]
  have hh := h (rs.length-1)
  change ((List.range (rs.length-1)).foldl
    (TerminalBucketInvariant.boxStep rs e ps cs)
    (TerminalBucketInvariant.boxStart rs)).length=rs.length
  omega

/-- All class outputs being accepted implies that both actual guards in
classMoments succeeded, including every suffix upper ratio below one. -/
theorem class_guards (rs : List Row) (e : ℕ) (hn : 0<rs.length)
    (hall : ∀ x∈classMoments rs e,x≠none) :
    (classMoments rs e).length=rs.length ∧
      ∀ j<rs.length,(PositiveCarryReplay.suffixRatio rs j).hi<1 := by
  unfold classMoments at hall
  by_cases hg : (rs.isEmpty || !(rs.all (fun r => decide
      (0<r.ratio.lo ∧ r.ratio.lo≤r.ratio.hi ∧ r.ratio.hi<1 ∧ 0≤r.ac)))) = true
  · rw [ite_eq_left hg] at hall
    exact False.elim (hall none (by simp) rfl)
  · rw [ite_eq_right hg] at hall
    let ps := (List.range rs.length).map (PositiveCarryReplay.suffixRatio rs)
    by_cases hp : (ps.all (fun p => decide (0<p.lo ∧ p.lo≤p.hi ∧ p.hi<1))) = false
    · rw [ite_eq_left hp] at hall
      exact False.elim (hall none (by simp) rfl)
    · rw [ite_eq_right hp] at hall
      constructor
      · unfold classMoments
        rw [ite_eq_right hg,ite_eq_right hp]
        simp only [List.length_map,cumulative,List.length_range]
        exact residueBuckets_length rs e _ _ hn
      · intro j hj
        have ht : (ps.all (fun p => decide (0<p.lo ∧ p.lo≤p.hi ∧ p.hi<1)))=true := by
          cases ht0 : ps.all (fun p => decide (0<p.lo ∧ p.lo≤p.hi ∧ p.hi<1)) with
          | false => exact False.elim (hp ht0)
          | true => rfl
        have hm : PositiveCarryReplay.suffixRatio rs j∈ps :=
          List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
        have hv := (List.all_eq_true.mp ht) _ hm
        exact (of_decide_eq_true hv).2.2

lemma parity_reduce (m h i : ℕ) (hi : i<h) :
    (m/2^i)%2=((m%2^h)/2^i)%2 := by
  have hp : 2^h=2^i*2^(h-i) := by
    rw [← pow_add,show i+(h-i)=h by omega]
  rw [hp,Nat.mod_mul_right_div_self]
  have hq : 2^(h-i)=2*2^(h-i-1) := by
    conv_lhs => rw [show h-i=(h-i-1)+1 by omega]
    rw [pow_succ']
  rw [hq,Nat.mod_mul_right_mod]

lemma getD_mem {α : Type*} (xs : List α) (j : ℕ) (a : α) (hj : j<xs.length) :
    xs.getD j a∈xs := by
  rw [← List.getElem_eq_getD a]
  exact List.getElem_mem hj

/-- The original rational classCosts value entails actual fine-prefix
signed payments on the entire continuous tilt cell. In particular the
all-class source moment premise is no longer an independent hypothesis.
The coarse and full Fourier integral ledger is a separate obligation. -/
theorem fine_payment_of_classCosts (zl zu : ℚ) (m H tail : ℕ) (z : ℝ)
    (hl0 : 0≤zl) (hl : (zl:ℝ)≤z) (hu : z≤(zu:ℝ)) (hu1 : zu<1)
    (hz : 0<z) (hm : m<2^(H+tail))
    (out : ℚ×ℚ) (ha : classCosts (rows zl zu) H zl zu=some out) :
    ∃ a : ℚ×ℚ,
      rawCosts (rows zl zu) H zl zu=some a ∧ CostLE (0,0) a ∧
      out=(up (a.1/sl M+1/10^9+sumQ (((rows zl zu).drop H).map coarseSq)),
           up (a.2/sl M+1/10^9+sumQ (((rows zl zu).drop H).map coarseFirst))) ∧
      jointExpect (H+tail) m m 0 z
        (fun l => ((∑ i∈range H,physicalScore z i*(l i:ℝ))-4/(1-z))^2)≤(a.1:ℝ)^2 ∧
      jointExpect (H+tail) m m 0 z
        (fun l => positivePay (4/(1-z)) (∑ i∈range H,physicalScore z i*(l i:ℝ)))≤(a.2:ℝ) := by
  obtain ⟨hH,hH',a,hraw,ha0,hout,hall⟩ :=
    original_costs_extract (rows zl zu) H zl zu out ha
  let h := H-1
  let rs := (rows zl zu).take H
  let par := m%2^h
  let S := 4/(1-z)
  let Slo : ℚ := 4/(1-zl)
  let Shi : ℚ := 4/(1-zu)
  have hlen : rs.length=h+1 := by
    simp [rs,rows,List.length_take,min_eq_left (by omega : H≤9),h]
    omega
  have hHh : h+1=H := by dsimp [h]; omega
  have hpar : par<2^(H-1) := Nat.mod_lt _ (by positivity)
  have hlist : ∀ x∈classMoments rs par,
      ∃ v,x=some v ∧ CostLE (costOf Slo Shi v) a := hall par hpar
  have hvalid : ∀ x∈classMoments rs par,x≠none := by
    intro x hx hn
    obtain ⟨v,hv,_⟩ := hlist x hx
    rw [hn] at hv
    contradiction
  obtain ⟨hclen,hPlt⟩ := class_guards rs par (by omega) hvalid
  have hrow (i : ℕ) (hi : i≤h) : rs.getD i default=rawRow zl zu i := by
    unfold rs rows
    rw [← List.map_take,List.take_range,min_eq_left (by omega : H≤9)]
    exact getD_range_map _ _ _ _ (by omega)
  have hr (i : ℕ) (_hi : i≤h) := rawRow_sound zl zu z i hl0 hl hu hu1.le
  have hR : ∀ i≤h,Encl (rs.getD i default).ratio (actualRatio z i) := by
    intro i hi
    rw [hrow i hi]
    exact (hr i hi).1
  have hB : ∀ i≤h,0≤(rs.getD i default).ac := by
    intro i hi
    rw [hrow i hi]
    exact (hr i hi).2.1
  have hP (i : ℕ) := suffix_input_sound rs h hlen (actualRatio z) hR hB i
  have hz1 : z<1 := hu.trans_lt (by exact_mod_cast hu1)
  have hzl1 : (zl:ℝ)<1 := hl.trans_lt hz1
  have hzu1 : (zu:ℝ)<1 := by exact_mod_cast hu1
  have hS0 : 0≤S := div_nonneg (by norm_num) (sub_pos.mpr hz1).le
  have hSlo : (Slo:ℝ)≤S := by
    dsimp [Slo,S]
    push_cast
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    linarith only [hl]
  have hShi : S≤(Shi:ℝ) := by
    dsimp [Shi,S]
    push_cast
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    linarith only [hu]
  have hclass : ∀ j≤h,∃ ml mh V : ℚ,
      (classMoments rs par).getD j none=some (ml,mh,V) ∧
      ((V+(max 0 (mh-Slo))^2:ℚ):ℝ)≤(a.1:ℝ)^2-S^2 ∧
      (up ((su (V+(mh-Slo)^2)+(mh-Slo))/2):ℝ)≤(a.2:ℝ) := by
    intro j hj
    let x := (classMoments rs par).getD j none
    obtain ⟨⟨ml,mh,V⟩,hx,hc⟩ := hlist x (getD_mem _ j none (by omega))
    let q := Shi^2+V+(max 0 (mh-Slo))^2
    have hqle : (q:ℝ)≤(a.1:ℝ)^2 := by
      by_cases hq : 0≤q
      · have hs : (su q:ℝ)≤(a.1:ℝ) := by exact_mod_cast hc.1
        have hh := (sqrt_bounds q hq).2.trans hs
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
        rwa [Real.sq_sqrt (by exact_mod_cast hq)] at hsq
      · exact (by exact_mod_cast le_of_lt (lt_of_not_ge hq) : (q:ℝ)≤0).trans (sq_nonneg _)
    have hS2 := pow_le_pow_left₀ hS0 hShi 2
    have hA : ((V+(max 0 (mh-Slo))^2:ℚ):ℝ)≤(a.1:ℝ)^2-S^2 := by
      dsimp [q] at hqle
      push_cast at hqle
      push_cast
      linarith only [hqle,hS2]
    exact ⟨ml,mh,V,hx,hA,by exact_mod_cast hc.2⟩
  have hf := actual_from_class_replay rs h m tail hlen z hz
    (by rwa [hHh]) par (fun i hi => parity_reduce m h i hi)
    hR hB (fun i _ => (hP i).1) (fun i hi => hPlt i (by omega))
    (fun i _ => (hP i).2.1) (fun i _ => (hP i).2.2)
    S Slo hS0 hSlo ((a.1:ℝ)^2-S^2) (a.2:ℝ) hclass
  rw [hHh] at hf
  let D := fun l : ℕ→ℕ => ∑ i∈range H,physicalScore z i*(l i:ℝ)
  let E := fun l : ℕ→ℕ => ∑ i∈range H,ratPrefix rs i*(l i:ℝ)
  have hD (l : ℕ→ℕ) : 0≤D l := by
    apply sum_nonneg
    intro i hi
    exact mul_nonneg (hr i (by have := mem_range.mp hi; omega)).2.2.1 (by positivity)
  have hDE (l : ℕ→ℕ) : D l≤E l := by
    apply sum_le_sum
    intro i hi
    have hi' : i≤h := by have := mem_range.mp hi; omega
    unfold ratPrefix
    rw [hrow i hi']
    exact mul_le_mul_of_nonneg_right (hr i hi').2.2.2 (by positivity)
  have hsq (l : ℕ→ℕ) : (D l-S)^2≤squarePay S (E l)+S^2 := by
    have hh : (D l-S)^2≤squarePay S (D l)+S^2 := by
      unfold squarePay adverseSquare
      rw [max_eq_right (hD l)]
      have hx := le_max_right 0 (D l*(D l-2*S))
      nlinarith only [hx]
    exact hh.trans (add_le_add_left (squarePay_mono S hS0 (hDE l)) (S^2))
  have hsq' := joint_mono (H+tail) m m 0 le_rfl z hz.le
    (fun l => (D l-S)^2) (fun l => squarePay S (E l)+S^2) hsq
  rw [joint_add _ _ _ _ le_rfl z hz.le,joint_const _ _ _ _ le_rfl z hz.le] at hsq'
  refine ⟨a,hraw,ha0,hout,?_,?_⟩
  · exact hsq'.trans (by dsimp [E] at *; linarith only [hf.1])
  · exact (joint_mono (H+tail) m m 0 le_rfl z hz.le
      (fun l => positivePay S (D l)) (fun l => positivePay S (E l))
      (fun l => positivePay_mono S (hDE l))).trans hf.2

/-- Successful cell acceptance forces the original classCosts computation
to have a value. No independent arithmetic or moment premise is inserted. -/
theorem accept_costs (l u H a : ℕ)
    (ha : classAccept l u H a=true) :
    u≤256 ∧ ∃ out, classCosts (rows (zAt l) (zAt u)) H (zAt l) (zAt u)=some out := by
  unfold classAccept at ha
  split at ha
  · rename_i hguard
    have hu : u≤256 := hguard.2.1
    refine ⟨hu,?_⟩
    cases hm : classMargin (zAt l) (zAt u) H (cutoff a) with
    | none => simp [hm] at ha
    | some q =>
      unfold classMargin at hm
      cases hb : classBounds (zAt l) (zAt u) H with
      | none => simp [hb] at hm
      | some b =>
        unfold classBounds at hb
        cases hc : classCosts (rows (zAt l) (zAt u)) H (zAt l) (zAt u) with
        | none => simp [hc] at hb
        | some c => exact ⟨c,rfl⟩
  · contradiction

/-- The actual fine-prefix bound for every accepted continuous cell.
The only acceptance input is the original closed Boolean theorem. -/
theorem accepted_cell_fine_payment (l u H a m tail : ℕ) (z : ℝ)
    (haccept : classAccept l u H a=true)
    (hl : (zAt l:ℝ)≤z) (hu : z≤(zAt u:ℝ))
    (hm : m<2^(H+tail)) :
    ∃ out v : ℚ×ℚ,
      classCosts (rows (zAt l) (zAt u)) H (zAt l) (zAt u)=some out ∧
      rawCosts (rows (zAt l) (zAt u)) H (zAt l) (zAt u)=some v ∧
      CostLE (0,0) v ∧
      out=(up (v.1/sl M+1/10^9+sumQ (((rows (zAt l) (zAt u)).drop H).map coarseSq)),
           up (v.2/sl M+1/10^9+sumQ (((rows (zAt l) (zAt u)).drop H).map coarseFirst))) ∧
      jointExpect (H+tail) m m 0 z
        (fun ls => ((∑ i∈range H,physicalScore z i*(ls i:ℝ))-4/(1-z))^2)≤(v.1:ℝ)^2 ∧
      jointExpect (H+tail) m m 0 z
        (fun ls => positivePay (4/(1-z)) (∑ i∈range H,physicalScore z i*(ls i:ℝ)))≤(v.2:ℝ) := by
  obtain ⟨hu256,out,hout⟩ := accept_costs l u H a haccept
  have hl0 : 0≤zAt l := by unfold zAt; positivity
  have hz : 0<z := by
    have hp : 0<(zAt l:ℝ) := by unfold zAt; push_cast; positivity
    exact hp.trans_le hl
  have hu1 : zAt u<1 := by
    unfold zAt
    have hh : (u:ℚ)≤256 := by exact_mod_cast hu256
    linarith
  obtain ⟨v,hv,hv0,ho,hsq,hp⟩ :=
    fine_payment_of_classCosts (zAt l) (zAt u) m H tail z hl0 hl hu hu1 hz hm out hout
  exact ⟨out,v,hout,hv,hv0,ho,hsq,hp⟩

/-- Any registered cell with a successful acceptance certificate. -/
theorem registered_cell_fine_payment (c : Cell) (_hc : c∈cells)
    (haccept : classAccept c.l c.u c.h c.a=true)
    (m tail : ℕ) (z : ℝ) (hl : (zAt c.l:ℝ)≤z) (hu : z≤(zAt c.u:ℝ))
    (hm : m<2^(c.h+tail)) :
    ∃ out v : ℚ×ℚ,
      classCosts (rows (zAt c.l) (zAt c.u)) c.h (zAt c.l) (zAt c.u)=some out ∧
      rawCosts (rows (zAt c.l) (zAt c.u)) c.h (zAt c.l) (zAt c.u)=some v ∧
      CostLE (0,0) v ∧
      out=(up (v.1/sl M+1/10^9+sumQ (((rows (zAt c.l) (zAt c.u)).drop c.h).map coarseSq)),
           up (v.2/sl M+1/10^9+sumQ (((rows (zAt c.l) (zAt c.u)).drop c.h).map coarseFirst))) ∧
      jointExpect (c.h+tail) m m 0 z
        (fun ls => ((∑ i∈range c.h,physicalScore z i*(ls i:ℝ))-4/(1-z))^2)≤(v.1:ℝ)^2 ∧
      jointExpect (c.h+tail) m m 0 z
        (fun ls => positivePay (4/(1-z)) (∑ i∈range c.h,physicalScore z i*(ls i:ℝ)))≤(v.2:ℝ) := by
  exact accepted_cell_fine_payment c.l c.u c.h c.a m tail z
    haccept hl hu hm

/-- The actual registered chain covers every REAL tilt, including both
endpoints. Closed cell membership is not inferred from sampled points. -/
theorem chain_cover (l : ℕ) (cs : List Cell) (hc : chain l cs=true)
    (hne : cs≠[]) (z : ℝ) (hl : (zAt l:ℝ)≤z) (hu : z≤(zAt 256:ℝ)) :
    ∃ c∈cs,(zAt c.l:ℝ)≤z ∧ z≤(zAt c.u:ℝ) := by
  induction cs generalizing l with
  | nil => exact False.elim (hne rfl)
  | cons c cs ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hcl : (zAt c.l:ℝ)≤z := by rwa [← hc.1.1]
    by_cases hcu : z≤(zAt c.u:ℝ)
    · exact ⟨c,by simp,hcl,hcu⟩
    · have ht : cs≠[] := by
        intro he
        subst cs
        have hlast : c.u=256 := by simpa [chain] using hc.2
        exact hcu (by rwa [hlast])
      obtain ⟨d,hd,hdl,hdu⟩ := ih c.u hc.2 ht (le_of_lt (lt_of_not_ge hcu))
      exact ⟨d,List.mem_cons_of_mem _ hd,hdl,hdu⟩

theorem moderate_cell_cover (z : ℝ) (hl : 1/3≤z) (hu : z≤8/9) :
    ∃ c∈cells,(zAt c.l:ℝ)≤z ∧ z≤(zAt c.u:ℝ) := by
  apply chain_cover 0 cells cell_geometry (by decide) z
  · simpa [zAt] using hl
  · norm_num [zAt] at *
    exact hu

end

#print axioms moderate_cell_cover
#print axioms registered_cell_fine_payment
#print axioms original_costs_extract
#print axioms fine_payment_of_classCosts
end Swarm.BBFM7.TerminalAcceptedFinePayment
