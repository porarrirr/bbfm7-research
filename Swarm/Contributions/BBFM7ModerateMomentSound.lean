import Swarm.Contributions.BBFM7ModerateFullMoment
import Swarm.Contributions.BBFM7ModerateMomentFold

/-! Directed real soundness of the unchanged momentAt and momentBudget.
There are no extra moment, independence, or numerical acceptance premises. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModerateMomentSound
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open SingleGeometricLedger SingleGeometricTransport
open ModeratePrefixBudget ModerateFullMoment ModerateMomentFold
noncomputable section
set_option maxHeartbeats 4000000

/-- Directed rounding, including a potentially negative signed shift.
It is essential to prove sqrt(v+delta^2)+delta >= 0 before enlarging
the reciprocal of the lower rounded row root. -/
theorem directed_rounding (mv tail : ℚ × ℚ) (S : ℚ) (M m : ℕ)
    (hM : 0<M) (hm : M≤m) (hv : 0≤mv.2) (a b : ℝ) (hb0 : 0≤b)
    (ha : a ≤ (Real.sqrt ((mv.2:ℝ)+((mv.1:ℝ)-(S:ℝ))^2)+
      ((mv.1:ℝ)-(S:ℝ)))/(2*Real.sqrt (m:ℝ))+(tail.2:ℝ))
    (hb : b ≤ Real.sqrt ((mv.2:ℝ)+(max 0 ((mv.1:ℝ)-(S:ℝ)))^2)/
      Real.sqrt (m:ℝ)+(tail.1:ℝ)) :
    b^2 ≤ (roundQ mv tail S M:ℝ) ∧ a ≤ (roundP mv tail S M:ℝ) := by
  let delta : ℚ := mv.1-S
  let x : ℚ := mv.2+(max 0 delta)^2
  let y : ℚ := mv.2+delta^2
  have hd : (delta:ℝ) = (mv.1:ℝ)-(S:ℝ) := by
    unfold delta
    push_cast
    rfl
  have hx : 0≤x := add_nonneg hv (sq_nonneg _)
  have hy : 0≤y := add_nonneg hv (sq_nonneg _)
  have hxR : (x:ℝ) = (mv.2:ℝ)+(max 0 (delta:ℝ))^2 := by
    unfold x
    rw [Rat.cast_add,Rat.cast_pow,Rat.cast_max,Rat.cast_zero]
  have hyR : (y:ℝ) = (mv.2:ℝ)+(delta:ℝ)^2 := by
    unfold y
    push_cast
    rfl
  have ha' : a ≤ (Real.sqrt (y:ℝ)+(delta:ℝ))/(2*Real.sqrt (m:ℝ))+
      (tail.2:ℝ) := by
    rw [hyR,hd]
    exact ha
  have hb' : b ≤ Real.sqrt (x:ℝ)/Real.sqrt (m:ℝ)+(tail.1:ℝ) := by
    rw [hxR,hd]
    exact hb
  have hsl := (sqrt_enclosure (M:ℚ) (by positivity)).1
  push_cast at hsl
  have hsl0 := sl_nat_pos M hM
  have hroot : (sl (M:ℚ):ℝ) ≤ Real.sqrt (m:ℝ) :=
    hsl.trans (Real.sqrt_le_sqrt (by exact_mod_cast hm))
  have hr0 : 0 < Real.sqrt (m:ℝ) := hsl0.trans_le hroot
  have hsuX := (sqrt_enclosure x hx).2.le
  have hsuY := (sqrt_enclosure y hy).2.le
  have hsuX0 : 0≤(su x:ℝ) := (Real.sqrt_nonneg _).trans hsuX
  have hvR : 0≤(mv.2:ℝ) := by exact_mod_cast hv
  have hy0 : (delta:ℝ)^2 ≤ (y:ℝ) := by
    rw [hyR]
    linarith only [hvR]
  have hdelta := Real.sqrt_le_sqrt hy0
  rw [Real.sqrt_sq_eq_abs] at hdelta
  have hnum0 : 0≤Real.sqrt (y:ℝ)+(delta:ℝ) := by
    linarith only [hdelta,neg_abs_le (delta:ℝ)]
  have hnum : Real.sqrt (y:ℝ)+(delta:ℝ) ≤ (su y:ℝ)+(delta:ℝ) := by
    linarith only [hsuY]
  have hnumHi0 := hnum0.trans hnum
  have hBroot := (div_le_div_of_nonneg_right hsuX hr0.le).trans
    (div_le_div_of_nonneg_left hsuX0 hsl0 hroot)
  have hB : b ≤ (su x:ℝ)/(sl (M:ℚ):ℝ)+(tail.1:ℝ) :=
    hb'.trans (by linarith only [hBroot])
  have hAroot := (div_le_div_of_nonneg_right hnum
      (mul_pos (by norm_num : (0:ℝ)<2) hr0).le).trans
    (div_le_div_of_nonneg_left hnumHi0
      (mul_pos (by norm_num : (0:ℝ)<2) (by exact_mod_cast hsl0))
      (mul_le_mul_of_nonneg_left hroot (by norm_num)))
  have hA : a ≤ ((su y:ℝ)+(delta:ℝ))/(2*(sl (M:ℚ):ℝ))+(tail.2:ℝ) :=
    ha'.trans (by linarith only [hAroot])
  constructor
  · have hround := up_real ((su x/sl (M:ℚ)+tail.1)^2)
    push_cast at hround
    exact (pow_le_pow_left₀ hb0 hB 2).trans hround
  · have hround := up_real ((su y+delta)/(2*sl (M:ℚ))+tail.2)
    push_cast at hround
    exact hA.trans hround

/-- The actual dependent source loss, with the moderate saddle shift. -/
def adverse (d : ℕ) (z : ℝ) (l : ℕ → ℕ) : ℝ :=
  max 0 (meanLoss d z l-4/(1-z))

def sourceQ (d m : ℕ) (z : ℝ) : ℝ :=
  jointExpect d m m 0 z (fun l => (adverse d z l)^2)/(m:ℝ)

def sourceP (d m : ℕ) (z : ℝ) : ℝ :=
  jointExpect d m m 0 z (fun l => adverse d z l)/Real.sqrt (m:ℝ)

/-- Successful evaluation itself supplies all required comparison boxes.
For U=none the imported prefix theorem uses actual finite cap m/2^i. -/
theorem momentAt_sound (n m M h : ℕ) (U : Option ℕ) (lo hi : ℚ)
    (z : ℝ) (hh : h≤9) (hM : 0<M) (hm : M≤m)
    (hl : 0≤(lo:ℝ)) (hzl : (lo:ℝ)≤z) (hzh : z≤(hi:ℝ))
    (hz : 0<z) (hz1 : z≤8/9) (hU : ∀ N : ℕ, U=some N → m≤N)
    (q p : ℚ)
    (hs : momentAt (rows lo hi) (comparisonMoments (rows lo hi) U)
      (4/(1-lo)) M U h = some (q,p)) :
    sourceQ (9+n) m z ≤ (q:ℝ) ∧ sourceP (9+n) m z ≤ (p:ℝ) := by
  obtain ⟨mv,b,hb,hmu,hvar,hv,hq,hp⟩ := momentAt_state lo hi M U h hh q p hs
  let d := 9+n
  let F := adverse d z
  let t := tailFold (rows lo hi) M U h
  let S : ℚ := 4/(1-lo)
  let A := sourceP d m z
  let B := Real.sqrt (jointExpect d m m 0 z (fun l => (F l)^2))/Real.sqrt (m:ℝ)
  have hmu' : (mv.1:ℝ) = meanUpper h (prefixWeight lo hi h)
      (fun i => (b i).meanHi) := hmu
  have hvar' : (mv.2:ℝ) = varUpper h (prefixWeight lo hi h)
      (fun i => (b i).varHi) := hvar
  have ht := tailFold_state (row lo hi) M U h hh
  have ht1 : (t.1:ℝ) = (∑ j ∈ range (9-h),
      ((tailPayment M U (row lo hi (h+j))).1:ℝ))+1/10^9 := ht.1
  have ht2 : (t.2:ℝ) = (∑ j ∈ range (9-h),
      ((tailPayment M U (row lo hi (h+j))).2:ℝ))+1/10^9 := ht.2
  have hS : (S:ℝ) = 4/(1-(lo:ℝ)) := by
    unfold S
    push_cast
    rfl
  have hfull := actual_full_payoffs n m M h U lo hi z b hh hM hm hl hzl hzh hz hz1 hU hb
  dsimp only at hfull
  rw [← hmu',← hvar',← hS,← ht1,← ht2] at hfull
  have hA : A ≤ (Real.sqrt ((mv.2:ℝ)+((mv.1:ℝ)-(S:ℝ))^2)+
      ((mv.1:ℝ)-(S:ℝ)))/(2*Real.sqrt (m:ℝ))+(t.2:ℝ) := by
    dsimp [A, sourceP, d, adverse]
    simpa only [add_sub_assoc] using hfull.1
  have hB : B ≤ Real.sqrt ((mv.2:ℝ)+(max 0 ((mv.1:ℝ)-(S:ℝ)))^2)/
      Real.sqrt (m:ℝ)+(t.1:ℝ) := hfull.2
  have hB0 : 0≤B := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hr := directed_rounding mv t S M m hM hm hv A B hB0 hA hB
  have hE : 0≤jointExpect d m m 0 z (fun l => (F l)^2) :=
    OuterDependentMoments.joint_nonneg_all d m m 0 le_rfl z hz.le _
      (fun l => sq_nonneg _)
  have hBsq : B^2 = sourceQ d m z := by
    unfold B sourceQ
    rw [div_pow, Real.sq_sqrt hE, Real.sq_sqrt (Nat.cast_nonneg m)]
  rw [hBsq,← hq,← hp] at hr
  exact hr

private theorem min_fold_sound (A B : ℝ) (xs : List (ℚ × ℚ)) (a : ℚ × ℚ)
    (ha : A≤(a.1:ℝ) ∧ B≤(a.2:ℝ))
    (hx : ∀ x∈xs, A≤(x.1:ℝ) ∧ B≤(x.2:ℝ)) :
    let v := xs.foldl (fun acc p => (min acc.1 p.1,min acc.2 p.2)) a
    A≤(v.1:ℝ) ∧ B≤(v.2:ℝ) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    have h := hx x List.mem_cons_self
    apply ih (min a.1 x.1,min a.2 x.2)
    · constructor
      · change A≤((min a.1 x.1:ℚ):ℝ)
        rw [Rat.cast_min]
        exact le_min ha.1 h.1
      · change B≤((min a.2 x.2:ℚ):ℝ)
        rw [Rat.cast_min]
        exact le_min ha.2 h.2
    · exact fun y hy => hx y (List.mem_cons_of_mem _ hy)

/-- The actual componentwise minimum remains a simultaneous upper bound,
even when the two components choose different successful prefix lengths. -/
theorem momentBudget_sound (n m M : ℕ) (U : Option ℕ) (lo hi : ℚ) (z : ℝ)
    (hM : 0<M) (hm : M≤m) (hl : 0≤(lo:ℝ)) (hzl : (lo:ℝ)≤z)
    (hzh : z≤(hi:ℝ)) (hz : 0<z) (hz1 : z≤8/9)
    (hU : ∀ N : ℕ, U=some N → m≤N) (q p : ℚ)
    (hs : momentBudget (rows lo hi) lo M U = some (q,p)) :
    sourceQ (9+n) m z≤(q:ℝ) ∧ sourceP (9+n) m z≤(p:ℝ) := by
  let rs := rows lo hi
  let f := fun i => momentAt rs (comparisonMoments rs U) (4/(1-lo)) M U (i+1)
  let xs := (List.range rs.length).filterMap f
  have hlen : rs.length=9 := by rfl
  have hmb : momentBudget (rows lo hi) lo M U = (match xs with
    | [] => none
    | a::ys => some (ys.foldl (fun acc p => (min acc.1 p.1,min acc.2 p.2)) a)) := rfl
  have hall : ∀ x∈xs, sourceQ (9+n) m z≤(x.1:ℝ) ∧
      sourceP (9+n) m z≤(x.2:ℝ) := by
    intro x hx
    obtain ⟨i,hi',he⟩ := List.mem_filterMap.mp hx
    have hi9 : i<9 := by
      have hi0 := List.mem_range.mp hi'
      rw [hlen] at hi0
      exact hi0
    have hf : momentAt (rows lo hi) (comparisonMoments (rows lo hi) U)
        (4/(1-lo)) M U (i+1)=some (x.1,x.2) := he
    exact momentAt_sound n m M (i+1) U lo hi z (by omega) hM hm
      hl hzl hzh hz hz1 hU x.1 x.2 hf
  rw [hmb] at hs
  cases he : xs with
  | nil =>
    rw [he] at hs
    contradiction
  | cons a ys =>
    rw [he] at hs
    have ha : a∈xs := by rw [he]; exact List.mem_cons_self
    have hys : ∀ x∈ys, x∈xs := by
      intro x hx
      rw [he]
      exact List.mem_cons_of_mem _ hx
    have hb := min_fold_sound (sourceQ (9+n) m z) (sourceP (9+n) m z)
      ys a (hall a ha) (fun x hx => hall x (hys x hx))
    have hv : ys.foldl (fun acc p => (min acc.1 p.1,min acc.2 p.2)) a =
        (q,p) := Option.some.inj hs
    dsimp only at hb
    rw [hv] at hb
    exact hb

end
#print axioms directed_rounding
#print axioms momentAt_sound
#print axioms momentBudget_sound
end Swarm.BBFM7.ModerateMomentSound
