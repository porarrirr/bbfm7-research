import Swarm.Contributions.BBFM7CellMarginFold

/-! Consume the concrete #437 one-slab theorems over the exact #434
moving partitions. Every middle empty slab is handled by a positive
rounded integral, not a false interval containment assertion. -/

open Finset Set MeasureTheory
open scoped BigOperators Interval

namespace Swarm.BBFM7.CellArcTransport

open ReferenceVariance OuterReferenceMoments OuterDependentMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.SignedError
open SlabSourceBounds SlabQuadrature SignedSlabPayments SignedGaussianClosure
open SignedMarginAssembly LiteralHighTail128
open ConcreteAngularTable ConcreteAngularWitness ConcreteAngularIntegral
open ConcreteLowArcIntegral LiteralTableMoments LiteralLowArcTable
open DirectedScalarReplay DirectedCoverageCross DirectedSlabGeometry
open LiteralMarginLedger CellMarginMoments CellMarginFold

noncomputable section
set_option maxHeartbeats 8000000

abbrev S (c : Cell) : ℝ := c.lam*R c.m c.lam

structure ArcGeometry (c : Cell) (U : Option ℚ) : Prop where
  hv : 0<V c.m c.lam
  hvu : 0<vu c
  smin0 : 0≤smin c
  smin_le : (smin c:ℝ)≤S c
  smax_ge : ∀ v,smax c U=some v→S c≤(v:ℝ)
  lowDpos : ∀ i<9,0<lowD c (lowBu i)
  wholeDpos : 0<lowD c bcut
  midDpos : ∀ i<29,0<damp (groups (rows c) (some (midEnd i))) c.N 0 (vu c)

lemma lowAl_cast (i : ℕ) : (lowAl i:ℝ)=lowGrid i := by
  unfold lowAl lowGrid bcut DirectedSlabGeometry.B
  push_cast
  ring

lemma lowBu_cast (i : ℕ) :
    (lowBu i:ℝ)=min DirectedSlabGeometry.B (lowGrid (i+1)) := by
  unfold lowBu lowGrid bcut DirectedSlabGeometry.B
  push_cast [Rat.cast_min]
  ring

lemma midBreak_cast (i : ℕ) : (midBreak i:ℝ)=midGrid i := by
  unfold midBreak midGrid bcut DirectedSlabGeometry.B
  split <;> push_cast <;> ring

lemma midEnd_cast (i : ℕ) (hi : i<29) :
    (midEnd i:ℝ)=min 2 (midGrid (i+1)) := by
  interval_cases i <;> norm_num [midEnd,midBreak,midGrid,bcut,DirectedSlabGeometry.B]

lemma midBreak_le (i : ℕ) (hi : i<29) : midBreak i≤midEnd i := by
  interval_cases i <;> norm_num [midBreak,midEnd,bcut]

lemma midEnd_nonneg (i : ℕ) (hi : i<29) : 0≤midEnd i := by
  interval_cases i <;> norm_num [midBreak,midEnd,bcut]

lemma midBreak_lt_two (i : ℕ) (hi : i<28) : midBreak i<2 := by
  interval_cases i <;> norm_num [midBreak,bcut]

lemma midEnd_eq_midGrid_succ (i : ℕ) (hi : i<28) :
    (midEnd i:ℝ)=midGrid (i+1) := by
  interval_cases i <;> norm_num [midEnd,midBreak,midGrid,bcut,DirectedSlabGeometry.B]

lemma midBreak_nonneg (i : ℕ) (hi : i<29) : 0≤midBreak i := by
  interval_cases i <;> norm_num [midBreak,bcut]

lemma lowBu_nonneg (i : ℕ) : 0≤lowBu i := by
  unfold lowBu bcut
  exact le_min (by norm_num) (by positivity)

lemma upper_map_real (c : Cell) (U : Option ℚ) (hg : ArcGeometry c U) :
    ∀ v : ℝ,(smax c U).map (fun x => (x:ℝ))=some v→S c≤v :=
  map_upper (smax c U) (S c) hg.smax_ge

structure Envelope (c : Cell) (beta a : ℚ) (b : Option ℚ) (l u : ℝ) : Prop where
  ha : 0≤a
  hab : ∀ v,b=some v→a≤v
  hal : (a:ℝ)≤l
  hlu : l≤u
  hub : ∀ v,b=some v→u≤(v:ℝ)
  hcut : u/R c.m c.lam≤(beta:ℝ)*c.lam

lemma cutoff_of_upper (c : Cell) (U : Option ℚ) (hg : ArcGeometry c U)
    (beta : ℝ) (u : ℝ) (hu : u≤beta*S c) :
    u/R c.m c.lam≤beta*c.lam := by
  apply (div_le_iff₀ (Real.sqrt_pos.2 hg.hv)).2
  simpa [S,mul_assoc] using hu

/-- Construct the actual 9 low intervals, with the checker rational
endpoints. This does not use the count as a discrete sampled value. -/
theorem low_envelope (c : Cell) (U : Option ℚ) (hg : ArcGeometry c U)
    (i : ℕ) (hi : i<9) :
    let l := lowEdge (smin c:ℝ) (S c) i
    let u := lowEdge (smin c:ℝ) (S c) (i+1)
    Envelope c (lowBu i) (lowLower c i) (lowUpper c U i) l u ∧
    u/R c.m c.lam≤9*c.lam/32 := by
  let l := lowEdge (smin c:ℝ) (S c) i
  let u := lowEdge (smin c:ℝ) (S c) (i+1)
  have p := (low_partition (smin c:ℝ) (S c) (by exact_mod_cast hg.smin0)
    hg.smin_le ((smax c U).map (fun x => (x:ℝ))) (upper_map_real c U hg)).2.2 i hi
  have ha : 0≤lowLower c i := by
    unfold lowLower lowAl bcut
    exact mul_nonneg (by positivity) hg.smin0
  have hal : (lowLower c i:ℝ)≤l := by
    unfold lowLower
    push_cast
    rw [lowAl_cast]
    exact p.2.1
  have hcut : u/R c.m c.lam≤(lowBu i:ℝ)*c.lam := by
    apply cutoff_of_upper c U hg
    rw [lowBu_cast]
    exact p.2.2.2
  have hub : ∀ v,lowUpper c U i=some v→u≤(v:ℝ) := by
    intro v h
    apply p.2.2.1
    unfold lowUpper at h
    by_cases hi8 : i<8
    · have hv : lowBu i*smin c=v := by simpa [hi8] using h
      simp [hi8,←hv,lowBu_cast,low_grid_le _ (show i+1≤8 by omega),Rat.cast_mul]
    · simp only [ite_eq_right hi8] at h ⊢
      cases hs : smax c U with
      | none => simp [hs] at h
      | some x =>
        have hx : bcut*x=v := by simpa [hs] using h
        simp [←hx,bcut,DirectedSlabGeometry.B,Rat.cast_mul]
  have hab : ∀ v,lowUpper c U i=some v→lowLower c i≤v := by
    intro v h
    exact_mod_cast hal.trans (p.1.trans (hub v h))
  refine ⟨⟨ha,hab,hal,p.1,hub,hcut⟩,?_⟩
  have hB : (lowBu i:ℝ)≤9/32 := by
    rw [lowBu_cast]
    exact min_le_left _ _
  have hl : 0≤c.lam := by
    by_contra! h
    have hs : S c<0 := mul_neg_of_neg_of_pos h (Real.sqrt_pos.2 hg.hv)
    exact (not_lt_of_ge ((show (0:ℝ)≤smin c by exact_mod_cast hg.smin0).trans hg.smin_le)) hs
  exact hcut.trans (by nlinarith only [mul_le_mul_of_nonneg_right hB hl])

lemma whole_envelope (c : Cell) (U : Option ℚ) (hg : ArcGeometry c U) :
    Envelope c bcut 0 (wholeUpper c U) 0 (R c.m c.lam*(9*c.lam/32)) := by
  have hS : 0≤S c := (show (0:ℝ)≤smin c by exact_mod_cast hg.smin0).trans hg.smin_le
  have hright : R c.m c.lam*(9*c.lam/32)=(9/32:ℝ)*S c := by dsimp [S]; ring
  have hlu : (0:ℝ)≤R c.m c.lam*(9*c.lam/32) := by rw [hright]; positivity
  have hub : ∀ v,wholeUpper c U=some v→R c.m c.lam*(9*c.lam/32)≤(v:ℝ) := by
    intro v h
    unfold wholeUpper at h
    cases hs : smax c U with
    | none => simp [hs] at h
    | some x =>
      have hx : bcut*x=v := by simpa [hs] using h
      rw [←hx,Rat.cast_mul,hright]
      rw [show bcut=(9/32:ℚ) by rfl]
      norm_num
      exact hg.smax_ge x hs
  exact ⟨by norm_num,fun v h => by exact_mod_cast hlu.trans (hub v h),
    by norm_num,hlu,hub,cutoff_of_upper c U hg _ _ (by rw [hright]; norm_num [bcut])⟩

/-- Direct low fold on the three physical error integrands. The
only analytic inputs are deterministic moment bounds and actual
scaled moments, supplied by the source cell theorems. -/
theorem actual_low_fold (c : Cell) (hc : CellOK c) (U : Option ℚ)
    (hg : ArcGeometry c U) (b4 b3 bx scale : ℝ)
    (hb4 : 0≤b4) (hbx : 0≤bx) (hs : 0<scale)
    (hAn0 : 0≤(L c U).An) (hAp0 : 0≤(L c U).Ap)
    (h4 : maxMoment (depth c.m) c.m (ztilt c.lam) fourthWeight≤24*b4*(R c.m c.lam)^4)
    (h3 : maxMoment (depth c.m) c.m (ztilt c.lam) cubicWeight≤6*b3*(R c.m c.lam)^3)
    (hx : scale*maxMoment (depth c.m) c.m (ztilt c.lam) cubicWeight≤
      6*bx*c.lam*(R c.m c.lam)^4)
    (hAn : E c.m c.lam (adverse c.m c.lam scale)≤((L c U).An:ℝ))
    (hAp : E c.m c.lam (fun p => (adverse c.m c.lam scale p)^2)≤((L c U).Ap:ℝ)^2) :
    (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorFourth c.m c.lam s)+
    (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorPair c.m c.lam s)+
    (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorCross c.m c.lam s)≤
      b4*((L c U).e6:ℝ)+(b3^2/2)*((L c U).e8:ℝ)+bx*((L c U).ep:ℝ) := by
  let x := lowEdge (smin c:ℝ) (S c)
  have hgeom := low_partition (smin c:ℝ) (S c) (by exact_mod_cast hg.smin0)
    hg.smin_le ((smax c U).map (fun x => (x:ℝ))) (upper_map_real c U hg)
  have h0 : x 0=0 := hgeom.1
  have h9 : x 9=R c.m c.lam*(9*c.lam/32) := by
    dsimp [x]
    rw [hgeom.2.1]
    unfold DirectedSlabGeometry.B S
    ring
  have hsum4 := slab_sum_le (errorFourth c.m c.lam) (fourth_cont c.m c.lam)
    x (fun i => b4*((lowTriple c U i).1:ℝ)) 9 (by
      intro i hi
      obtain ⟨e,hsmall⟩ := low_envelope c U hg i hi
      exact literal_fourth_arc c hc (lowBu i) (lowLower c i) (lowUpper c U i)
        (x i) (x (i+1)) b4 (lowBu_nonneg _) hg.hvu hg.hv (hg.lowDpos i hi)
        e.ha e.hab e.hal e.hlu e.hub e.hcut hsmall hb4 h4)
  have hsum6 := slab_sum_le (errorPair c.m c.lam) (pair_cont c.m c.lam)
    x (fun i => (b3^2/2)*((lowTriple c U i).2.1:ℝ)) 9 (by
      intro i hi
      obtain ⟨e,hsmall⟩ := low_envelope c U hg i hi
      exact literal_pair_arc c hc (lowBu i) (lowLower c i) (lowUpper c U i)
        (x i) (x (i+1)) b3 (lowBu_nonneg _) hg.hvu hg.hv (hg.lowDpos i hi)
        e.ha e.hab e.hal e.hlu e.hub e.hcut hsmall h3)
  have hsumx := slab_sum_le (errorCross c.m c.lam) (cross_cont c.m c.lam)
    x (fun i => bx*((lowTriple c U i).2.2:ℝ)) 9 (by
      intro i hi
      obtain ⟨e,hsmall⟩ := low_envelope c U hg i hi
      exact literal_cross_arc c hc (lowBu i) (lowLower c i)
        (L c U).An (L c U).Ap (lowUpper c U i) (x i) (x (i+1)) scale bx
        (lowBu_nonneg _) hg.hvu hg.hv (hg.lowDpos i hi)
        e.ha e.hab e.hal e.hlu e.hub e.hcut hsmall hs hbx hAn0 hAp0 hAn hAp hx)
  rw [h0,h9,←Finset.mul_sum] at hsum4 hsum6 hsumx
  have e := whole_envelope c U hg
  have hsm : R c.m c.lam*(9*c.lam/32)/R c.m c.lam≤9*c.lam/32 := by
    have hh : R c.m c.lam*(9*c.lam/32)/R c.m c.lam≤(9/32:ℝ)*c.lam := by
      simpa [bcut] using e.hcut
    convert hh using 1
    ring
  have hwhole4 := literal_fourth_arc c hc bcut 0 (wholeUpper c U) 0
    (R c.m c.lam*(9*c.lam/32)) b4 (by norm_num [bcut]) hg.hvu hg.hv
    hg.wholeDpos e.ha e.hab e.hal e.hlu e.hub e.hcut hsm hb4 h4
  have hwhole6 := literal_pair_arc c hc bcut 0 (wholeUpper c U) 0
    (R c.m c.lam*(9*c.lam/32)) b3 (by norm_num [bcut]) hg.hvu hg.hv
    hg.wholeDpos e.ha e.hab e.hal e.hlu e.hub e.hcut hsm h3
  have hwholex := literal_cross_arc c hc bcut 0 (L c U).An (L c U).Ap (wholeUpper c U)
    0 (R c.m c.lam*(9*c.lam/32)) scale bx (by norm_num [bcut]) hg.hvu hg.hv
    hg.wholeDpos e.ha e.hab e.hal e.hlu e.hub e.hcut hsm hs hbx hAn0 hAp0 hAn hAp hx
  have hxg := hwholex.trans (mul_le_mul_of_nonneg_left
    (show (up (min ((L c U).An*moment (lowD c bcut) 0 (wholeUpper c U) 6)
      ((L c U).Ap*sqrtUp (moment (lowD c bcut) 0 (wholeUpper c U) 6*
        lowReward c bcut 0 (wholeUpper c U) 3 2))):ℝ)≤
      (up ((L c U).An*moment (lowD c bcut) 0 (wholeUpper c U) 6):ℝ) by
        exact_mod_cast up_mono _ _ (min_le_left _ _)) hbx)
  apply combine_low_minima c U b4 b3 bx hb4 hbx _ _ _ hwhole4 hwhole6 hxg
  · rw [lowTotal_eq]
    push_cast
    exact hsum4
  · rw [lowTotal_eq]
    push_cast
    exact hsum6
  · rw [lowTotal_eq]
    push_cast
    exact hsumx

/-- Middle arc, with explicit guard for the zero-length clipped cells. -/
theorem actual_middle_fold (c : Cell) (hc : CellOK c) (U : Option ℚ)
    (hg : ArcGeometry c U) (k : ℕ) :
    (∫ s in (R c.m c.lam*(9*c.lam/32))..(R c.m c.lam*(2*c.lam)),
      normalizedTailIntegrand c.m k c.lam s)≤(midTotal c U:ℝ) := by
  let x := midEdge (smin c:ℝ) (S c)
  have hgeom := middle_partition (smin c:ℝ) (S c) (by exact_mod_cast hg.smin0)
    hg.smin_le ((smax c U).map (fun x => (x:ℝ))) (upper_map_real c U hg)
  have h0 : x 0=R c.m c.lam*(9*c.lam/32) := by
    dsimp [x]
    rw [hgeom.1]
    unfold DirectedSlabGeometry.B S
    ring
  have h29 : x 29=R c.m c.lam*(2*c.lam) := by
    dsimp [x]
    rw [hgeom.2.1]
    dsimp [S]
    ring
  have hsum := slab_sum_le (normalizedTailIntegrand c.m k c.lam) (mid_cont c.m k c.lam)
    x (fun i => (midPay c U i:ℝ)) 29 (by
      intro i hi
      have hB := midEnd_nonneg i hi
      have ha : 0≤midLower c i := mul_nonneg (midBreak_nonneg i hi) hg.smin0
      have hab : ∀ v,midUpper c U i=some v→midLower c i≤v := by
        intro v h
        unfold midUpper at h
        by_cases hh : midBreak i<2
        · have he : midEnd i*smin c=v := by simpa [hh] using h
          rw [←he]
          exact mul_le_mul_of_nonneg_right (midBreak_le i hi) hg.smin0
        · simp only [ite_eq_right hh] at h
          have hi' : i=28 := by
            interval_cases i <;> first | rfl | (exfalso; norm_num [midBreak,bcut] at hh)
          subst i
          cases hs : smax c U with
          | none => simp [hs] at h
          | some y =>
            have he : 2*y=v := by simpa [hs] using h
            have hsmy : smin c≤y := by exact_mod_cast hg.smin_le.trans (hg.smax_ge y hs)
            rw [←he]
            rw [show midLower c 28=2*smin c by norm_num [midLower,midBreak,bcut] ]
            exact mul_le_mul_of_nonneg_left hsmy (show (0:ℚ)≤2 by norm_num)
      have p := hgeom.2.2 i hi
      rcases p.2 with hzero | ⟨hal,hub,hcut⟩
      · dsimp [x]
        rw [hzero,intervalIntegral.integral_same]
        simpa [midPay] using actual_reward_nonneg c hc (midEnd i) 0 hB hg.hvu (hg.midDpos i hi)
          (midLower c i) (midUpper c U i) ha hab 1
      · have hlower : (midLower c i:ℝ)≤x i := by
          unfold midLower
          push_cast
          rw [midBreak_cast]
          exact hal
        have hupper : ∀ v,midUpper c U i=some v→x (i+1)≤(v:ℝ) := by
          intro v hv
          apply hub
          unfold midUpper at hv
          by_cases hi28 : i=28
          · subst i
            have hfalse : ¬midBreak 28<2 := by norm_num [midBreak,bcut]
            simp only [ite_eq_right hfalse] at hv
            cases hs : smax c U with
            | none => simp [hs] at hv
            | some y =>
              have hy : 2*y=v := by simpa [hs] using hv
              have hyR : (2:ℝ)*(y:ℝ)=(v:ℝ) := by exact_mod_cast hy
              simp [hyR]
          · have hi28' : i<28 := by omega
            have hlt := midBreak_lt_two i hi28'
            have hv0 : midEnd i*smin c=v := by simpa [hlt] using hv
            simp only [show i<28 from hi28',ite_true]
            congr 1
            rw [← hv0]
            push_cast
            rw [midEnd_eq_midGrid_succ i hi28']
        have hsmall : x (i+1)/R c.m c.lam≤(midEnd i:ℝ)*c.lam := by
          apply cutoff_of_upper c U hg
          rw [midEnd_cast i hi]
          exact hcut
        exact literal_middle_arc c hc k (midEnd i) (midLower c i) (midUpper c U i)
          (x i) (x (i+1)) hB hg.hvu hg.hv (hg.midDpos i hi)
          ha hab hlower p.1 hupper hsmall)
  rw [h0,h29] at hsum
  unfold midTotal
  rw [sumQ_range]
  exact hsum

end
#print axioms low_envelope
#print axioms actual_low_fold
#print axioms actual_middle_fold

end Swarm.BBFM7.CellArcTransport
