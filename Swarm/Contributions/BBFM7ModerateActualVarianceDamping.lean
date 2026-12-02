import Swarm.Contributions.BBFM7ModerateExactDamping
import Swarm.Contributions.BBFM7ModerateLiteralPolarBudget
import Swarm.Contributions.BBFM7AllPathReserve

/-! Apply the directed variance and angular bounds to the literal
dependent source. The only numerical guards are the original cell's
evaluated guards; no supplied variance or damping comparison. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModerateActualVarianceDamping
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.AllPathReserve
open SingleGeometricLedger ModerateExactVariance ModerateExactDamping
noncomputable section

theorem reference_variance_eq (d m : ℕ) (z : ℝ) :
    refVariance d m z = varianceSum d m z := by
  unfold refVariance varianceSum term
  apply Finset.sum_congr rfl
  intro i _
  rw [levelRow_div,levelTilt_pow]
  rfl

theorem literal_variance (n m M : ℕ) (lo hi : ℚ) (z : ℝ)
    (hM : 2048 ≤ M) (hm : M ≤ m) (hz : 0 < z) (hz1 : z ≤ 8/9)
    (hlo : 0 ≤ (lo:ℝ)) (hlz : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (hg : ∀ i < 9, rowGood (row lo hi i) = true) :
    (m:ℝ)*(vl M lo hi:ℝ) ≤ refVariance (9+n) m z ∧
      refVariance (9+n) m z ≤ (m:ℝ)*(vu lo hi:ℝ) := by
  rw [reference_variance_eq]
  apply full_variance_from_decay n m M lo hi z hM hm hlo hlz hzh hg
  intro j
  have h := ModerateNormalizedSuffix.depth_nine_decay j z hz hz1
  rw [levelTilt_pow] at h
  exact h


private lemma probability_eq_prob (x : ℝ) :
    probability x = ModerateLedgerPolarRows.prob x := rfl

private lemma variance_eq_var (p : ℝ) :
    variance p = ModerateLedgerPolarRows.var p := rfl

private lemma unclipped (t p w : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    clipped t 1 (p,w) = angular t (p,w) := by
  unfold clipped
  exact min_eq_left ((angular_le_half t (p,w) hp hp1).trans (by norm_num))

private lemma list_range_sum (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
    simp

theorem group_total_eq (m d : ℕ) (z t : ℝ) (lag : ℕ → ℕ) (hz : 0 ≤ z) :
    groupTotal t 1 (dyadicLayers m d 0 z lag) =
      ∑ i ∈ range (d+1), groupRow m z t i := by
  unfold groupTotal dyadicLayers
  rw [List.map_map,list_range_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [Function.comp_apply,groupPay]
  let x := z^(2^i:ℕ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hp := probability_bounds x hx
  have hq := probability_bounds (x^2) (sq_nonneg x)
  change ((m/2^i:ℕ):ℝ)*min
    (2*clipped t 1 (probability x,(2:ℝ)^i))
    (clipped t 1 (probability (x^2),2*(2:ℝ)^i)) = _
  rw [unclipped _ _ _ hp.1 hp.2,unclipped _ _ _ hq.1 hq.2]
  simp only [groupRow,angular,probability_eq_prob,variance_eq_var,x]
  rw [← pow_mul z (2^i) 2]
  ring_nf

private lemma raw_norm (bs : List (ℝ × ℝ)) (t : ℝ)
    (hbs : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1) :
    ‖rawProd bs t‖ ≤ retained 0 (factors bs t) := by
  let fs := factors bs t
  have hvalid : ∀ a ∈ fs, Valid a := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact valid_bernoulli b.1 (b.2*t) (hbs b hb).1 (hbs b hb).2
  have hv := valid_fold fs hvalid
  have hc : ‖cis (bitsMean bs*t)‖ = 1 := by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I _
  rw [rawProd_centered,norm_mul,hc,one_mul]
  change ‖(fs.map toComplex).prod‖ ≤ retained 0 fs
  rw [← complex_fold,← damp_fold]
  have hs : ‖toComplex (RetainedFourier.fold fs)‖^2 =
      (RetainedFourier.fold fs).re^2+(RetainedFourier.fold fs).im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [toComplex]
    ring
  have h := abs_le_of_sq_le_sq (hs.trans_le hv.2.1) hv.1
  simpa only [abs_of_nonneg (norm_nonneg _)] using h

/-- Actual modulus for any low or exterior slab, with the exact ledger
rate d. No supplied pathwise damping or reference variance premise. -/
theorem literal_modulus (n m M : ℕ) (lo hi a : ℚ) (z t : ℝ) (lag : ℕ → ℕ)
    (hM : 2048 ≤ M) (hm : M ≤ m) (hz : 0 < z) (hz1 : z ≤ 8/9)
    (hlo : 0 ≤ (lo:ℝ)) (hlz : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (ht : 0 ≤ t) (hta : t ≤ (a:ℝ))
    (hg : ∀ i < 9, rowGood (row lo hi i) = true)
    (hvu : 0 < (vu lo hi:ℝ))
    (hd : 0 ≤ (damp M a (vu lo hi) (rows lo hi):ℝ))
    (hcap : CapOK (9+n) m lag) :
    ‖charProduct (9+n) m z (centeredPoint z t) lag‖ ≤
      Real.exp (-(damp M a (vu lo hi) (rows lo hi):ℝ)*refVariance (9+n) m z*t^2) := by
  let d := 8+n
  have he : d+1=9+n := by dsimp [d]; omega
  have hlag : ∀ i ≤ d, lag i ≤ m/2^i := fun i hi =>
    hcap i (by omega)
  have hzle : z ≤ 1 := by linarith
  have hcap' : CapOK (d+1) m lag := by rw [he]; exact hcap
  have hraw := rawProd_path (d+1) m z 1 t lag hz.le hcap'
  simp only [one_mul] at hraw
  change rawProd (actualBits (d+1) m z lag) t = _ at hraw
  rw [← he,← hraw,actualBits_dyadic]
  let ls := dyadicLayers m d 0 z lag
  have hbs := path_probs ls (dyadic_layers_ok m d 0 z lag hz.le hzle hlag (Nat.zero_le _))
  have hnorm := raw_norm (pathBits ls) t hbs
  have hD := dyadic_allpath_damping m d 0 z lag hz.le hzle hlag (Nat.zero_le _) t 1
    (by norm_num) 0
  simp only [Nat.cast_zero,add_zero,zero_mul] at hD
  have hG := raw_reserve_sound n m M lo hi a z t hM hm hlo hlz hzh ht hta hg
  rw [← he,← group_total_eq m d z t lag hz.le] at hG
  have hV := (literal_variance n m M lo hi z hM hm hz hz1 hlo hlz hzh hg).2
  have hE := normalized_damp_sound m M lo hi a (refVariance (9+n) m z) t
    (groupTotal t 1 ls) hvu hd hV hG
  rw [← he] at hE
  exact hnorm.trans (hD.trans (Real.exp_le_exp.mpr (by linarith only [hE])))

end
#print axioms reference_variance_eq
#print axioms literal_variance
#print axioms group_total_eq
#print axioms literal_modulus
end Swarm.BBFM7.ModerateActualVarianceDamping
