import Swarm.Contributions.BBFM7ConcreteDeficitGuards
import Swarm.Contributions.BBFM7LiteralCarryNoneEndpoint

/-! Concrete instantiation of #433 at the literal physical depth and
every outward pivot cell. The endpoints below have no source-moment,
carry, geometric-ratio, row-transport or capacity premises. Their only
inputs are the real parameter region and closed cell containment. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.ConcreteDeficitEndpoint

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.AllTiltDisplacement
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open ReferenceVariance OuterReferenceMoments
open ExcessDecoder SourceDeficitPayment
open DirectedScalarReplay DirectedFiniteDominator FiniteMeanCompletion
open LiteralCarryAdjoint LiteralCarryResidual LiteralCarryNoneEndpoint
open LiteralRowTransport ConcreteDeficitGuards

noncomputable section

def physicalStart (pivot : ℕ) : ℕ := pivot-12
def padding (pivot : ℕ) : ℕ := 12-pivot
def physicalLength (pivot cut : ℕ) : ℕ := cut+13-padding pivot
def depth (m : ℕ) : ℕ := Nat.log 2 m+1

lemma start_pad (pivot : ℕ) : physicalStart pivot=0 ∨ padding pivot=0 := by
  unfold physicalStart padding
  omega

lemma pad_length (pivot cut : ℕ) :
    padding pivot+physicalLength pivot cut=cut+13 := by
  unfold padding physicalLength
  exact Nat.add_sub_cancel' (by omega : 12-pivot≤cut+13)

lemma last_physical (pivot cut : ℕ) (hc : cut≤4) :
    physicalStart pivot+physicalLength pivot cut+(19-(cut+13))=pivot+7 := by
  unfold physicalStart physicalLength padding
  omega

/-- Every present table row, including the omitted selected suffix,
is an actual dyadic stride. No assumption that the depth is 19. -/
theorem physical_scale (pivot i : ℕ) (lam u : ℝ)
    (hp : scaleAt lam pivot=u) :
    scaleAt lam (physicalStart pivot+i)=
      u*(2:ℝ)^(padding pivot+i)/4096 := by
  have he : physicalStart pivot+i+12=pivot+(padding pivot+i) := by
    unfold physicalStart padding
    omega
  calc
    _=lam*(2:ℝ)^(physicalStart pivot+i+12)/4096 := by
      unfold scaleAt
      rw [pow_add]
      ring
    _=_ := by
      rw [he,pow_add,←mul_assoc]
      exact congrArg (fun x : ℝ => x*(2:ℝ)^(padding pivot+i)/4096) hp

lemma actual_depth (m pivot : ℕ) (lam u : ℝ) (hl : 0<lam)
    (hN : 128≤(m:ℝ)*lam) (hp : scaleAt lam pivot=u) (hu : u≤1) :
    pivot+7≤depth m := by
  have h : lam*(2:ℝ)^(pivot+6)=64*u := by
    change lam*(2:ℝ)^pivot=u at hp
    rw [pow_add,←mul_assoc,hp]
    norm_num
    ring
  have hh : lam*(2:ℝ)^(pivot+6)≤lam*(m:ℝ) := by linarith only [hN,h,hu]
  have hmR : (2:ℝ)^(pivot+6)≤(m:ℝ) := by
    by_contra! hbad
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left hbad hl)
  have hm : (2:ℕ)^(pivot+6)≤m := by exact_mod_cast hmR
  exact Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) hm)

lemma fine_geometry (pivot : ℕ) (lam u : ℝ)
    (hp : scaleAt lam pivot=u) (hu : u≤1) :
    physicalStart pivot=0 ∨ scaleAt lam (physicalStart pivot)≤1/4096 := by
  rcases start_pad pivot with h|h
  · exact Or.inl h
  · right
    have ht := physical_scale pivot 0 lam u hp
    rw [h] at ht
    simp only [Nat.add_zero,pow_zero,mul_one] at ht
    linarith only [ht,hu]

lemma tail_geometry (pivot cut : ℕ) (lam u : ℝ)
    (hc : cut≤4) (hp : scaleAt lam pivot=u) (hu : 1/2≤u) :
    64≤scaleAt lam (physicalStart pivot+physicalLength pivot cut+(19-(cut+13))) := by
  rw [last_physical pivot cut hc]
  have ht : scaleAt lam (pivot+7)=128*u := by
    unfold scaleAt at hp ⊢
    rw [pow_add,←mul_assoc,hp]
    norm_num
    ring
  linarith only [ht,hu]

lemma row_tl_pos (a b : ℚ) (ha : 0<a) (j : ℕ) :
    0<(row a b j).tl := by
  change 0<a*((2:ℚ)^j/4096)
  positivity

structure ActualRow (r : Row) (lam : ℝ) (i : ℕ) : Prop where
  tl_pos : 0<r.tl
  tl_le : (r.tl:ℝ)≤scaleAt lam i
  tu_ge : scaleAt lam i≤(r.tu:ℝ)
  pl_le : (r.pl:ℝ)≤SmallTilt.prob (levelTilt i (Real.exp (-lam)))
  rho_le : rho (levelTilt i (Real.exp (-lam)))≤(r.rho:ℝ)
  loss_le : lossCoeff lam (Real.exp (-lam)) i≤(r.ac:ℝ)

theorem actual_row (a b : ℚ) (pivot i : ℕ) (lam u : ℝ)
    (ha : 0<a) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ))
    (hp : scaleAt lam pivot=u) :
    ActualRow (row a b (padding pivot+i)) lam (physicalStart pivot+i) := by
  let j := padding pivot+i
  let k := physicalStart pivot+i
  have hs := row_sound a b u j ha.le hau hub
  have ht : scaleAt lam k=u*(2:ℝ)^j/4096 := physical_scale pivot i lam u hp
  rw [←ht] at hs
  refine ⟨row_tl_pos a b ha j,hs.tl_le,hs.le_tu,?_,?_,?_⟩
  · change ((row a b j).pl:ℝ)≤probability (levelTilt k (Real.exp (-lam)))
    rw [levelTilt_exp_neg,ReferenceVariance.D_eq,probability_exp_neg]
    exact hs.pl_le
  · rw [levelTilt_exp_neg,ReferenceVariance.D_eq]
    exact hs.rho_le
  · rw [literal_loss_formula,scale_succ]
    exact hs.ac_le

lemma K_terms_row (a b U : ℚ) (cut j : ℕ)
    (hc1 : 1≤cut) (hc4 : cut≤4) (hj : j<cut+13) :
    K (terms (table a b) cut U) j=(⌊U/(row a b j).tl⌋:ℤ).toNat := by
  interval_cases cut <;> interval_cases j <;> rfl

lemma R_terms_row (a b U : ℚ) (cut j : ℕ)
    (hc1 : 1≤cut) (hc4 : cut≤4) (hj : j<cut+13) :
    R (terms (table a b) cut U) j=((row a b j).rho:ℝ) := by
  interval_cases cut <;> interval_cases j <;> rfl

lemma K_uterms_row (a b : ℚ) (cut m j : ℕ)
    (hc1 : 1≤cut) (hc4 : cut≤4) (hj : j<cut+13) :
    K (uterms (table a b) cut m) j=m := by
  interval_cases cut <;> interval_cases j <;> rfl

lemma R_uterms_row (a b : ℚ) (cut m j : ℕ)
    (hc1 : 1≤cut) (hc4 : cut≤4) (hj : j<cut+13) :
    R (uterms (table a b) cut m) j=((row a b j).rho:ℝ) := by
  interval_cases cut <;> interval_cases j <;> rfl

lemma actual_capacity_floor (m i : ℕ) (lam : ℝ) (hl : 0<lam)
    (U : ℚ) (r : Row) (hU : (m:ℝ)*lam≤(U:ℝ))
    (ht : 0<r.tl) (htl : (r.tl:ℝ)≤scaleAt lam i) :
    levelRow i m≤(⌊U/r.tl⌋:ℤ).toNat := by
  have hm : (levelRow i m:ℝ)*(2:ℝ)^i≤(m:ℝ) := by
    exact_mod_cast level_capacity i m
  have htlR : (0:ℝ)<r.tl := by exact_mod_cast ht
  have hcap : (levelRow i m:ℝ)≤(U:ℝ)/(r.tl:ℝ) := by
    apply (le_div_iff₀ htlR).2
    calc
      _≤(levelRow i m:ℝ)*scaleAt lam i :=
        mul_le_mul_of_nonneg_left htl (Nat.cast_nonneg _)
      _=((levelRow i m:ℝ)*(2:ℝ)^i)*lam := by unfold scaleAt; ring
      _≤(m:ℝ)*lam := mul_le_mul_of_nonneg_right hm hl.le
      _≤_ := hU
  have hQ : (levelRow i m:ℚ)≤U/r.tl := by exact_mod_cast hcap
  have hf : (levelRow i m:ℤ)≤⌊U/r.tl⌋ := Int.le_floor.mpr (by exact_mod_cast hQ)
  omega

lemma levelRow_le_root (i m : ℕ) : levelRow i m≤m := by
  induction i generalizing m with
  | zero => exact le_rfl
  | succ i ih =>
    exact (ih (m/2)).trans (Nat.div_le_self _ _)

/-- All actual physical coarse rows use exactly the corresponding
table entries. -/
theorem actual_coarse_row (a b : ℚ) (pivot cut j : ℕ) (lam u : ℝ)
    (ha : 0<a) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ))
    (hp : scaleAt lam pivot=u) :
    ActualRow (row a b (cut+13+j)) lam
      (physicalStart pivot+physicalLength pivot cut+j) := by
  have h := actual_row a b pivot (physicalLength pivot cut+j) lam u ha hau hub hp
  have he : padding pivot+(physicalLength pivot cut+j)=cut+13+j := by
    have hh := pad_length pivot cut
    omega
  rw [he,←Nat.add_assoc] at h
  exact h

/-- Finite bands: no hdom, hres, hrow, hK, hR, hr, htail, or
fine-prefix hypothesis. The cell containment is the original
continuous parameter condition, not a signed-deficit assumption. -/
theorem actual_finite_cell_deficit (m pivot cut : ℕ) (lam u : ℝ)
    (a b N U : ℚ)
    (hl : 0<lam) (hN : 128≤(m:ℝ)*lam)
    (hp : scaleAt lam pivot=u) (hu0 : 1/2≤u) (hu1 : u≤1)
    (ha : 0<a) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ)) (hb : b≤1)
    (hU : (m:ℝ)*lam≤(U:ℝ)) (hU4 : (U:ℝ)≤400)
    (hc1 : 1≤cut) (hc4 : cut≤4) :
    let z := Real.exp (-lam)
    let q := dominator (table a b) N cut 4 (some U)
    actualNorm (depth m) m z (fun l => lam*meanLoss (depth m) z l-4)≤(q.1:ℝ) ∧
    jointExpect (depth m) m m 0 z (fun l => max 0 (lam*meanLoss (depth m) z l-4))≤(q.2.1:ℝ) ∧
    actualNorm (depth m) m z (fun l => max 0 (lam*meanLoss (depth m) z l-4))≤(q.2.2:ℝ) := by
  let s := physicalStart pivot
  let p := padding pivot
  let d := physicalLength pivot cut
  have hb0 : 0≤b := by exact_mod_cast (show (0:ℝ)≤b by linarith only [hu0,hub])
  have hlen : p+d=cut+13 := pad_length pivot cut
  have hdepth : s+d+(19-(cut+13))≤depth m := by
    change physicalStart pivot+physicalLength pivot cut+(19-(cut+13))≤depth m
    rw [last_physical pivot cut hc4]
    exact actual_depth m pivot lam u hl hN hp hu1
  have hr := selected_table_ratio a b cut hc1 hc4 hb0 hb
  have hK (i : ℕ) (hi : i<d) :
      levelRow (s+i) m≤K (terms (table a b) cut U) (p+i) := by
    rw [K_terms_row a b U cut (p+i) hc1 hc4 (by omega)]
    have h := actual_row a b pivot i lam u ha hau hub hp
    exact actual_capacity_floor m (s+i) lam hl U (row a b (p+i)) hU h.tl_pos h.tl_le
  have hR (i : ℕ) (hi : i<d) :
      rho (levelTilt (s+i) (Real.exp (-lam)))≤R (terms (table a b) cut U) (p+i) := by
    rw [R_terms_row a b U cut (p+i) hc1 hc4 (by omega)]
    exact (actual_row a b pivot i lam u ha hau hub hp).rho_le
  exact actual_finite_dominator_with_carry (depth m) m s p d lam hl a b N U cut
    hc1 hc4 ha hb0 hb (start_pad pivot) hlen hdepth
    (fine_geometry pivot lam u hp hu1) (tail_geometry pivot cut lam u hc4 hp hu0)
    hU hU4 hr hK hR
    (fun i _ => (actual_row a b pivot i lam u ha hau hub hp).loss_le)
    (fun j _ => let h := actual_coarse_row a b pivot cut j lam u ha hau hub hp
      ⟨h.tl_pos,h.tl_le,h.loss_le⟩)

/-- Unbounded band, with the actual full-depth joint law and no
conditional moment or transport witness. -/
theorem actual_unbounded_cell_deficit (m pivot cut : ℕ) (lam u : ℝ)
    (a b N : ℚ)
    (hl : 0<lam) (hN : 128≤(m:ℝ)*lam)
    (hp : scaleAt lam pivot=u) (hu0 : 1/2≤u) (hu1 : u≤1)
    (ha : 0<a) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ)) (hb : b≤1)
    (hNl : 128≤N) (hNu : (N:ℝ)≤(m:ℝ)*lam)
    (hc1 : 1≤cut) (hc4 : cut≤4) :
    let z := Real.exp (-lam)
    let q := dominator (table a b) N cut 4 none
    let n := (m:ℝ)*lam
    actualNorm (depth m) m z (fun l => lam*meanLoss (depth m) z l-4)/Real.sqrt n≤(q.1:ℝ) ∧
    jointExpect (depth m) m m 0 z (fun l => max 0 (lam*meanLoss (depth m) z l-4))/Real.sqrt n≤(q.2.1:ℝ) ∧
    actualNorm (depth m) m z (fun l => max 0 (lam*meanLoss (depth m) z l-4))/Real.sqrt n≤(q.2.2:ℝ) := by
  let s := physicalStart pivot
  let p := padding pivot
  let d := physicalLength pivot cut
  have hm : 0<m := by
    by_contra! h
    have he : m=0 := by omega
    simp [he] at hN
    norm_num at hN
  have hb0 : 0≤b := by exact_mod_cast (show (0:ℝ)≤b by linarith only [hu0,hub])
  have hlen : p+d=cut+13 := pad_length pivot cut
  have hdepth : s+d+(19-(cut+13))≤depth m := by
    change physicalStart pivot+physicalLength pivot cut+(19-(cut+13))≤depth m
    rw [last_physical pivot cut hc4]
    exact actual_depth m pivot lam u hl hN hp hu1
  have hr := selected_table_ratio a b cut hc1 hc4 hb0 hb
  have hrt := sqrtDown_pos_of_ge128 N hNl
  have hroot : (sqrtDown N:ℝ)≤Real.sqrt ((m:ℝ)*lam) :=
    (sqrtRound_sound N (by linarith)).1.trans (Real.sqrt_le_sqrt hNu)
  have hK (i : ℕ) (hi : i<d) :
      levelRow (s+i) m≤K (uterms (table a b) cut m) (p+i) := by
    rw [K_uterms_row a b cut m (p+i) hc1 hc4 (by omega)]
    exact levelRow_le_root _ _
  have hR (i : ℕ) (hi : i<d) :
      rho (levelTilt (s+i) (Real.exp (-lam)))≤R (uterms (table a b) cut m) (p+i) := by
    rw [R_uterms_row a b cut m (p+i) hc1 hc4 (by omega)]
    exact (actual_row a b pivot i lam u ha hau hub hp).rho_le
  exact actual_unbounded_dominator_with_carry (depth m) m s p d lam hl hm a b N cut
    hc1 hc4 hrt hroot (start_pad pivot) hlen hdepth
    (fine_geometry pivot lam u hp hu1) (tail_geometry pivot cut lam u hc4 hp hu0)
    hr hK hR
    (fun i _ => (actual_row a b pivot i lam u ha hau hub hp).loss_le)
    (fun j _ => let h := actual_coarse_row a b pivot cut j lam u ha hau hub hp
      ⟨h.tl_pos,h.tl_le,h.tu_ge,h.pl_le,h.loss_le⟩)

#print axioms actual_finite_cell_deficit
#print axioms actual_unbounded_cell_deficit

end
end Swarm.BBFM7.ConcreteDeficitEndpoint
