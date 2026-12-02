import Swarm.Contributions.BBFM7AdjointRatioGuard

/-! Literal signed-deficit closure for both branches of the existing
directed checker. The only real inputs are the actual scale, pivot
interval, and count band. No hdom, hres, hF, hH, comparison moment,
strict-ratio guard, or independent-source hypothesis is a premise. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.AdjointCarryTransport

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.JointFourier.CenteredBits
open OuterReferenceMoments ReferenceVariance
open RetainedFourier.GoodPath
open ExcessDecoder FiniteCarryResidual SourceDeficitWindow SourceDeficitPayment
open DirectedScalarReplay DirectedFiniteDominator
open ClippedGeometricLaw FiniteMeanCompletion
open UnboundedSourceDeficit UnboundedCoarseTable
open LiteralRowTransport

noncomputable section
set_option maxHeartbeats 8000000

lemma levelRow_closed (i m : ℕ) : levelRow i m=m/2^i := by
  induction i generalizing m with
  | zero => simp [levelRow]
  | succ i ih =>
    rw [levelRow,ih,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 2]

lemma physical_time (pivot q : ℕ) (lam u : ℝ)
    (hp : lam*(2:ℝ)^pivot=u) (hq : 12≤pivot+q) :
    lam*(2:ℝ)^(pivot+q-12)=u*(2:ℝ)^q/4096 := by
  have h : pivot+q-12+12=pivot+q := by omega
  calc
    _=lam*(2:ℝ)^(pivot+q-12+12)/4096 := by rw [pow_add]; norm_num; ring
    _=_ := by rw [h,pow_add,← mul_assoc,hp]

lemma pivot_depth_literal (m pivot : ℕ) (lam u : ℝ) (hl : 0<lam)
    (hp : lam*(2:ℝ)^pivot=u) (hu : u≤1)
    (hn : 128≤(m:ℝ)*lam) :
    pivot+7≤Nat.log 2 m+1 := by
  have he : lam*(2:ℝ)^(pivot+6)=64*u := by
    rw [pow_add,←mul_assoc,hp]
    norm_num
    ring
  have h : lam*(2:ℝ)^(pivot+6)≤lam*(m:ℝ) := by
    rw [he]
    linarith only [hu,hn]
  have hm : (2:ℕ)^(pivot+6)≤m := by
    have h' := le_of_mul_le_mul_left h hl
    exact_mod_cast h'
  have hh := Nat.le_log_of_pow_le (by decide : 1<2) hm
  omega

lemma table_fields (a b U : ℚ) (cut m j : ℕ)
    (hc : 1≤cut) (hc' : cut≤4) (hj : j<cut+13) :
    K (uterms (table a b) cut m) j=m ∧
    R (uterms (table a b) cut m) j=((row a b j).rho:ℝ) ∧
    K (terms (table a b) cut U) j=(⌊U/(row a b j).tl⌋:ℤ).toNat ∧
    R (terms (table a b) cut U) j=((row a b j).rho:ℝ) := by
  interval_cases cut <;> interval_cases j <;> exact ⟨rfl,rfl,rfl,rfl⟩

lemma table_finite_length (a b U : ℚ) (cut : ℕ)
    (hc : 1≤cut) (hc' : cut≤4) :
    (terms (table a b) cut U).length=cut+13 := by
  simp [terms,selected_exact a b cut hc hc']

lemma remainder_membership (a b : ℚ) (cut : ℕ) (r : Row)
    (hr : r∈remainder (table a b) cut) :
    ∃ q<19, cut+12<q ∧ r=row a b q := by
  have h := List.mem_filter.mp hr
  rcases List.mem_map.mp h.1 with ⟨q,hq,rfl⟩
  refine ⟨q,List.mem_range.mp hq,?_,rfl⟩
  simpa [row_index] using h.2

lemma literal_row_loss (a b : ℚ) (q i : ℕ) (lam u : ℝ)
    (ha : 0≤a) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ))
    (ht : lam*(2:ℝ)^i=u*(2:ℝ)^q/4096) :
    lossCoeff lam (Real.exp (-lam)) i≤weight a b q := by
  have h := (row_sound a b u q ha hau hub).ac_le
  rw [literal_lossCoeff,pow_succ]
  rw [show lam*((2:ℝ)^i*2)=2*(lam*(2:ℝ)^i) by ring,ht]
  exact h

lemma literal_row_rho (a b : ℚ) (q i : ℕ) (lam u : ℝ)
    (ha : 0≤a) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ))
    (ht : lam*(2:ℝ)^i=u*(2:ℝ)^q/4096) :
    rho (levelTilt i (Real.exp (-lam)))≤((row a b q).rho:ℝ) := by
  rw [levelTilt_exp_neg,D_eq,ht]
  exact (row_sound a b u q ha hau hub).rho_le

lemma literal_row_pl (a b : ℚ) (q i : ℕ) (lam u : ℝ)
    (ha : 0≤a) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ))
    (ht : lam*(2:ℝ)^i=u*(2:ℝ)^q/4096) :
    ((row a b q).pl:ℝ)≤SmallTilt.prob (levelTilt i (Real.exp (-lam))) := by
  change _≤probability (levelTilt i (Real.exp (-lam)))
  rw [levelTilt_exp_neg,D_eq,probability_exp_neg,ht]
  exact (row_sound a b u q ha hau hub).pl_le

lemma literal_row_tl_pos (a b : ℚ) (q : ℕ) (ha : 0<a) :
    0<(row a b q).tl := by
  change 0<a*((2:ℚ)^q/4096)
  positivity

lemma literal_row_capacity (m i : ℕ) (lam : ℝ) (hl : 0<lam)
    (U tl : ℚ) (htl : 0<tl) (ht : (tl:ℝ)≤lam*(2:ℝ)^i)
    (hN : (m:ℝ)*lam≤(U:ℝ)) :
    levelRow i m≤(⌊U/tl⌋:ℤ).toNat := by
  have hcap : (levelRow i m:ℝ)*(2:ℝ)^i≤(m:ℝ) := by
    rw [levelRow_closed]
    exact_mod_cast Nat.div_mul_le_self m (2^i)
  have hprod := mul_le_mul_of_nonneg_left hcap hl.le
  have htlR : 0<(tl:ℝ) := by exact_mod_cast htl
  have h : (levelRow i m:ℝ)≤(U:ℝ)/(tl:ℝ) := by
    apply (le_div_iff₀ htlR).2
    have h1 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (levelRow i m))
    nlinarith only [h1,hprod,hN]
  have hQ : (levelRow i m:ℚ)≤U/tl := by exact_mod_cast h
  have hZ : (levelRow i m:ℤ)≤⌊U/tl⌋ := Int.le_floor.mpr (by exact_mod_cast hQ)
  omega

lemma actualFine_nonneg (s cut : ℕ) (lam z : ℝ) (a b : ℚ)
    (hl : 0≤lam) (hz : 0<z) (hz1 : z≤1)
    (hc : 1≤cut) (hc' : cut≤4) (l : ℕ → ℕ) :
    0≤actualFine s cut lam z a b l := by
  unfold actualFine
  exact add_nonneg (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (lossCoeff_nonneg lam z hl hz hz1 i) (Nat.cast_nonneg _)))
    (mul_nonneg (carryCoeff_nonneg a b cut hc hc') (predecessor_nonneg s l))

lemma actualCoarse_nonneg (D s d : ℕ) (lam z : ℝ)
    (hl : 0≤lam) (hz : 0<z) (hz1 : z≤1) (l : ℕ → ℕ) :
    0≤actualCoarse D s d lam z l := by
  unfold actualCoarse
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (lossCoeff_nonneg lam z hl hz hz1 _) (Nat.cast_nonneg _))

lemma positive_sqrtDown (N : ℚ) (hN : 128≤N) :
    0<(sqrtDown N:ℝ) := by
  have h := (sqrtRound_sound N (by linarith)).2
  have h1 : (1:ℝ)≤Real.sqrt (N:ℝ) := by
    have hh : (1:ℝ)≤(N:ℝ) := by exact_mod_cast (show (1:ℚ)≤N by linarith)
    simpa using Real.sqrt_le_sqrt hh
  unfold sqrtUp at h
  push_cast at h
  norm_num [grid] at h
  linarith only [h,h1]

def deficitScale (U : Option ℚ) (n : ℝ) : ℝ :=
  match U with
  | some _ => 1
  | none => Real.sqrt n

/-- The literal three signed-deficit outputs of #422. Both finite and
none branches, every cut 1..4, every actual row with N>=128.

The row enclosure is constructed by the pinned #428 row_sound,
the strict ratio guard is proved uniformly, and the omitted fine,
predecessor, finite coarse and arbitrary-depth none coarse payments
are all supplied on the actual conditional law. This is a source
moment endpoint, not yet a signed Fourier integral or cell acceptance.
-/
theorem actual_cell_dominator (m pivot cut : ℕ) (lam u : ℝ)
    (a b N : ℚ) (U : Option ℚ)
    (hl : 0<lam) (_hl8 : lam≤1/8)
    (hpiv : lam*(2:ℝ)^pivot=u) (hu0 : 1/2<u) (hu1 : u≤1)
    (ha : 0<a) (hb : b≤1) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ))
    (hN : 128≤N) (hN' : (N:ℝ)≤(m:ℝ)*lam)
    (hU : ∀ U0, U=some U0 → (m:ℝ)*lam≤(U0:ℝ) ∧ U0≤400)
    (hc : 1≤cut) (hc' : cut≤4) :
    let q := dominator (table a b) N cut 4 U
    let D := Nat.log 2 m+1
    let z := Real.exp (-lam)
    let v := deficitScale U ((m:ℝ)*lam)
    actualNorm D m z (fun l => lam*meanLoss D z l-4)/v≤(q.1:ℝ) ∧
    jointExpect D m m 0 z (fun l => max 0 (lam*meanLoss D z l-4))/v≤(q.2.1:ℝ) ∧
    actualNorm D m z (fun l => max 0 (lam*meanLoss D z l-4))/v≤(q.2.2:ℝ) := by
  let D := Nat.log 2 m+1
  let z := Real.exp (-lam)
  let n := (m:ℝ)*lam
  let s := pivot-12
  let padn := 12-pivot
  let d := cut+13-padn
  let rs := table a b
  have hN128 : 128≤n := (show (128:ℝ)≤N by exact_mod_cast hN).trans hN'
  have hm : 0<m := by
    rcases Nat.eq_zero_or_pos m with he|he
    · have h0 : (128:ℝ)≤(m:ℝ)*lam := hN128
      rw [he,Nat.cast_zero,zero_mul] at h0
      norm_num at h0
    · exact he
  have hD := pivot_depth_literal m pivot lam u hl hpiv hu1 hN128
  have hlen : padn+d=cut+13 := by dsimp [padn,d]; omega
  have hsp : s=0 ∨ padn=0 := by dsimp [s,padn]; omega
  have hstart : s+d=pivot+cut+1 := by dsimp [s,d,padn]; omega
  have hsd : s+d≤D := by omega
  have hs : s≤D := by omega
  have hz : 0<z := Real.exp_pos _
  have hz1 : z≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hb0 : 0≤b := by exact_mod_cast (show (0:ℝ)≤b by linarith only [hu0,hub])
  have hsfine : s=0 ∨ lam*(2:ℝ)^s≤1/4096 := by
    by_cases hh : s=0
    · exact Or.inl hh
    · right
      have ht := physical_time pivot 0 lam u hpiv (by dsimp [s] at hh; omega)
      simp only [Nat.add_zero,pow_zero,mul_one] at ht
      change lam*(2:ℝ)^(pivot-12)≤1/4096
      rw [ht]
      linarith only [hu1]
  have htail : 64≤lam*(2:ℝ)^(pivot+7) := by
    rw [pow_add,←mul_assoc,hpiv]
    norm_num
    linarith only [hu0]
  have hrow (i : ℕ) (hi : i<d) :
      lossCoeff lam z (s+i)≤weight a b (padn+i) := by
    have hq : 12≤pivot+(padn+i) := by dsimp [padn]; omega
    have ht := physical_time pivot (padn+i) lam u hpiv hq
    rw [show pivot+(padn+i)-12=s+i by dsimp [s,padn]; omega] at ht
    exact literal_row_loss a b (padn+i) (s+i) lam u ha.le hau hub ht
  have hrowR (i : ℕ) (hi : i<d) :
      rho (levelTilt (s+i) z)≤((row a b (padn+i)).rho:ℝ) := by
    have hq : 12≤pivot+(padn+i) := by dsimp [padn]; omega
    have ht := physical_time pivot (padn+i) lam u hpiv hq
    rw [show pivot+(padn+i)-12=s+i by dsimp [s,padn]; omega] at ht
    exact literal_row_rho a b (padn+i) (s+i) lam u ha.le hau hub ht
  have hrowtl (i : ℕ) (hi : i<d) :
      ((row a b (padn+i)).tl:ℝ)≤lam*(2:ℝ)^(s+i) := by
    have hq : 12≤pivot+(padn+i) := by dsimp [padn]; omega
    have ht := physical_time pivot (padn+i) lam u hpiv hq
    rw [show pivot+(padn+i)-12=s+i by dsimp [s,padn]; omega] at ht
    rw [ht]
    exact (row_sound a b u (padn+i) ha.le hau hub).tl_le
  have hrem (r : Row) (hr : r∈remainder rs cut) :
      physical pivot r<D ∧ 0<r.tl ∧ (r.tl:ℝ)≤lam*(2:ℝ)^(physical pivot r) ∧
      lam*(2:ℝ)^(physical pivot r)≤(r.tu:ℝ) ∧
      (r.pl:ℝ)≤SmallTilt.prob (levelTilt (physical pivot r) z) ∧
      lossCoeff lam z (physical pivot r)≤(r.ac:ℝ) := by
    rcases remainder_membership a b cut r hr with ⟨j,hj,hj',rfl⟩
    have hi : physical pivot (row a b j)=pivot+j-12 := by simp [physical,row_index]
    rw [hi]
    have ht := physical_time pivot j lam u hpiv (by omega)
    have h := row_sound a b u j ha.le hau hub
    refine ⟨by omega,literal_row_tl_pos a b j ha,?_,?_,?_,?_⟩
    · rw [ht]; exact h.tl_le
    · rw [ht]; exact h.le_tu
    · exact literal_row_pl a b j _ lam u ha.le hau hub ht
    · exact literal_row_loss a b j _ lam u ha.le hau hub ht
  have haRows : ∀ r∈rs,0≤r.ac := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨j,_,rfl⟩
    change 0≤max 0 _
    exact le_max_left _ _
  have htRows : ∀ r∈rs,0<r.tl := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨j,_,rfl⟩
    exact literal_row_tl_pos a b j ha
  have hrRows := selected_ratio_guard a b cut hc hc' hb0 hb
  have hf := actual_fine_residual D m s cut lam hl a b hc hc' hb0 hb hs hsfine
  let F := actualFine s cut lam z a b
  let H := actualCoarse D s d lam z
  have hF0 (l : ℕ → ℕ) : 0≤F l :=
    actualFine_nonneg s cut lam z a b hl.le hz hz1 hc hc' l
  have hH0 (l : ℕ → ℕ) : 0≤H l :=
    actualCoarse_nonneg D s d lam z hl.le hz hz1 l
  cases U with
  | some U0 =>
    have hband := hU U0 rfl
    have hU0 : 0≤U0 := by exact_mod_cast (show (0:ℝ)≤U0 by linarith only [hband.1,hN128])
    have hlen' : padn+d=(terms rs cut U0).length :=
      hlen.trans (table_finite_length a b U0 cut hc hc').symm
    have hK (i : ℕ) (hi : i<d) : levelRow (s+i) m≤K (terms rs cut U0) (padn+i) := by
      have hh := table_fields a b U0 cut m (padn+i) hc hc' (by omega)
      rw [hh.2.2.1]
      exact literal_row_capacity m (s+i) lam hl U0 _ (literal_row_tl_pos a b (padn+i) ha)
        (hrowtl i hi) hband.1
    have hR (i : ℕ) (hi : i<d) : rho (levelTilt (s+i) z)≤R (terms rs cut U0) (padn+i) := by
      rw [(table_fields a b U0 cut m (padn+i) hc hc' (by omega)).2.2.2]
      exact hrowR i hi
    have hdom (l : ℕ → ℕ) (hcap : CapOK D m l) :
        scaledLoss D lam z l≤score (padn+d) (C (terms rs cut U0))
          (initial rs cut U0:ℝ) (windowExcess m s padn d l)+F l := by
      have hco := actual_finite_coarse_payment D m s d cut pivot lam hl a b U0 hc hc'
        hstart hD hband.1 hband.2 htail l hcap
        (fun r hr => ⟨(hrem r hr).1,(hrem r hr).2.1,(hrem r hr).2.2.1,(hrem r hr).2.2.2.2.2⟩)
      exact actual_finite_hdom D m s padn d cut lam z a b U0 l hc hc'
        hlen hsp hsd hrow hco
    have hh := actual_finite_dominator_budget D m s padn d lam z hl.le hz hz1
      hsd rs N U0 cut hU0 haRows htRows hrRows hlen' hK hR F hF0 hdom hf.1
    simpa [deficitScale] using hh
  | none =>
    have hrt := positive_sqrtDown N hN
    have hroot : (sqrtDown N:ℝ)≤Real.sqrt n :=
      (sqrtRound_sound N (by linarith)).1.trans (Real.sqrt_le_sqrt hN')
    have hr : 0<Real.sqrt n := Real.sqrt_pos.2 (by linarith only [hN128])
    have hlen' : padn+d=(uterms rs cut m).length :=
      hlen.trans (table_length a b cut m hc hc').symm
    have hK (i : ℕ) (hi : i<d) : levelRow (s+i) m≤K (uterms rs cut m) (padn+i) := by
      rw [(table_fields a b 0 cut m (padn+i) hc hc' (by omega)).1,levelRow_closed]
      exact Nat.div_le_self _ _
    have hR (i : ℕ) (hi : i<d) : rho (levelTilt (s+i) z)≤R (uterms rs cut m) (padn+i) := by
      rw [(table_fields a b 0 cut m (padn+i) hc hc' (by omega)).2.1]
      exact hrowR i hi
    have hdom (l : ℕ → ℕ) (_ : CapOK D m l) :
        scaledLoss D lam z l≤score (padn+d) (C (uterms rs cut m))
          (uinitial rs cut:ℝ) (windowExcess m s padn d l)+F l+H l :=
      actual_none_hdom D m s padn d cut lam z a b l hc hc' hlen hsp hsd hrow
    have hH := actual_none_coarse_payment D m s d cut pivot lam hl hm a b N hc hc'
      hstart hD htail hrt hroot false hrem
    have hH1 := actual_none_coarse_payment D m s d cut pivot lam hl hm a b N hc hc'
      hstart hD htail hrt hroot true hrem
    have hnorm : actualNorm D m z H≤Real.sqrt n*(highPay rs N cut false:ℝ) := by
      have hh := (div_le_iff₀ hr).mp hH
      simpa [lossMoment,mul_comm] using hh
    have hmean : jointExpect D m m 0 z H≤Real.sqrt n*(highPay rs N cut true:ℝ) := by
      have hh := (div_le_iff₀ hr).mp hH1
      simpa [lossMoment,mul_comm] using hh
    exact actual_unbounded_dominator_budget D m s padn d lam z n hl.le hz hz1
      hsd rs N cut hrt hroot haRows hrRows hlen' hK hR F H hF0 hH0 hdom hf.2 hnorm hmean

/-- Closed pivot boxes cover every possible small-tilt phase. -/
lemma integer_cover (k : ℕ) (hk : 0<k) (x : ℝ) (hx : 0≤x) (hx' : x≤(k:ℝ)) :
    ∃ i<k, (i:ℝ)≤x ∧ x≤(i:ℝ)+1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : x≤(k:ℝ)
    · by_cases hk0 : k=0
      · subst k
        refine ⟨0,by omega,by simpa using hx,?_⟩
        simp at h
        linarith
      · obtain ⟨i,hi,h1,h2⟩ := ih (by omega) h
        exact ⟨i,by omega,h1,h2⟩
    · exact ⟨k,by omega,le_of_not_ge h,by simpa using hx'⟩

theorem pivot_cell (u : ℝ) (hu0 : 1/2≤u) (hu1 : u≤1) :
    ∃ i<128, (((128+(i:ℚ))/256:ℚ):ℝ)≤u ∧
      u≤(((129+(i:ℚ))/256:ℚ):ℝ) := by
  obtain ⟨i,hi,h1,h2⟩ := integer_cover 128 (by decide) (256*u-128)
    (by linarith only [hu0]) (by norm_num; linarith only [hu1])
  refine ⟨i,by exact_mod_cast hi,?_,?_⟩ <;> push_cast <;> linarith only [h1,h2]

#print axioms actual_cell_dominator
#print axioms pivot_cell

end
end Swarm.BBFM7.AdjointCarryTransport
