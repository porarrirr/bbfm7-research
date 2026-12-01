import Swarm.Contributions.BBFM7AggregateLoss
import Swarm.Contributions.BBFM7ActualCenteredBits

/-! Literal two-stride exponential moment. Split the actual finite
excess law into parity pairs before charging the coarse geometric tail.
No independence or preceding-row log-concavity is used. -/

namespace Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss.ParityMGF

open Finset
open Swarm.BBFM7.SourcePathKernel.JointFourier.CenteredBits
noncomputable section

lemma sum_pairs (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (2*n), f i) =
      ∑ j ∈ range n, (f (2*j)+f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

lemma weighted_pad (w f : ℕ → ℝ) (n N : ℕ) (hn : n ≤ N)
    (hz : ∀ i, n ≤ i → w i=0) :
    weighted w f N = weighted w f n := by
  unfold weighted
  symm
  apply Finset.sum_subset (Finset.range_mono hn)
  intro i _ hi
  have hni : n ≤ i := by simpa only [Finset.mem_range, not_lt] using hi
  rw [hz i hni, zero_mul]

lemma weighted_pairs (w f : ℕ → ℝ) (n : ℕ) :
    weighted w f (2*n) =
      ∑ j ∈ range n, (w (2*j)*f (2*j)+w (2*j+1)*f (2*j+1)) :=
  sum_pairs (fun i => w i*f i) n

lemma pair_payment (a b r u : ℝ) (hr : 0 ≤ r) (hu : 1 ≤ u)
    (h : b ≤ r*a) :
    a+b*u ≤ ((1+r*u)/(1+r))*(a+b) := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0 < 1+r by linarith)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

/-- Exact finite pairing followed by a two-stride geometric tail.
The factor (1+r*u)/(1+r) pays the odd bit, and the second factor
pays only the collapsed pair index. Zero padding is harmless. -/
theorem parity_geometric_mgf (w : ℕ → ℝ) (r s u : ℝ) (n : ℕ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 1 ≤ u)
    (hguard : 0 < 1-s*u^2)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, n+1 ≤ i → w i=0)
    (h1 : ∀ i, w (i+1) ≤ r*w i)
    (h2 : ∀ i, w (i+2) ≤ s*w i) :
    (1-s*u^2)*weighted w (fun i => u^i) (n+1) ≤
      ((1+r*u)/(1+r))*(1-s)*weighted w (fun _ => 1) (n+1) := by
  let W : ℕ → ℝ := fun j => w (2*j)+w (2*j+1)
  let C : ℝ := (1+r*u)/(1+r)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW : ∀ j, 0 ≤ W j := fun j => add_nonneg (hw _) (hw _)
  have hWs (i : ℕ) : W (i+1) ≤ s*W i := by
    dsimp [W]
    rw [show 2*(i+1)=2*i+2 by omega,
      show 2*i+2+1=(2*i+1)+2 by omega]
    linarith only [h2 (2*i), h2 (2*i+1)]
  have hsum : weighted W (fun _ => 1) (n+1) =
      weighted w (fun _ => 1) (n+1) := by
    calc
      _ = weighted w (fun _ => 1) (2*(n+1)) := by
        rw [weighted_pairs]
        simp only [weighted, W, mul_one]
      _ = _ := weighted_pad w _ _ _ (by omega) hz
  have hpair : weighted w (fun i => u^i) (n+1) ≤
      C*weighted W (fun i => (u^2)^i) (n+1) := by
    calc
      _ = weighted w (fun i => u^i) (2*(n+1)) :=
        (weighted_pad w _ _ _ (by omega) hz).symm
      _ = ∑ j ∈ range (n+1),
          (w (2*j)*u^(2*j)+w (2*j+1)*u^(2*j+1)) :=
        weighted_pairs w _ _
      _ ≤ ∑ j ∈ range (n+1), C*(W j*(u^2)^j) := by
        apply Finset.sum_le_sum
        intro j _
        have he : u^(2*j)=(u^2)^j := pow_mul u 2 j
        have ho : u^(2*j+1)=(u^2)^j*u := by rw [pow_succ, he]
        rw [he, ho]
        calc
          _ = (w (2*j)+w (2*j+1)*u)*(u^2)^j := by ring
          _ ≤ (C*W j)*(u^2)^j :=
            mul_le_mul_of_nonneg_right
              (pair_payment _ _ r u hr hu (h1 (2*j))) (by positivity)
          _ = _ := by ring
      _ = C*weighted W (fun i => (u^2)^i) (n+1) := by
        unfold weighted
        rw [Finset.mul_sum]
  have htail := geometric_mgf_payment W s (u^2) n hs
    (by nlinarith only [hu, sq_nonneg (u-1)]) hW hWs
  rw [hsum] at htail
  calc
    _ ≤ (1-s*u^2)*(C*weighted W (fun i => (u^2)^i) (n+1)) :=
      mul_le_mul_of_nonneg_left hpair hguard.le
    _ = C*((1-s*u^2)*weighted W (fun i => (u^2)^i) (n+1)) := by ring
    _ ≤ C*((1-s)*weighted w (fun _ => 1) (n+1)) :=
      mul_le_mul_of_nonneg_left htail hC
    _ = _ := by dsimp [C]; ring

def strideRatio (z : ℝ) : ℝ := rho z ^ 2 * rho (z^2)

lemma strideRatio_nonneg (z : ℝ) : 0 ≤ strideRatio z :=
  mul_nonneg (sq_nonneg _) (rho_nonneg _)

/-- Directly on the actual source law, not an abstract surrogate. -/
theorem actual_parity_mgf (m a b : ℕ) (ha : a ≤ m) (z u : ℝ)
    (hz : 0 < z) (hu : 1 ≤ u) (hguard : 0 < 1-strideRatio z*u^2) :
    (1-strideRatio z*u^2)*weighted (excessWeight m a b z)
        (fun i => u^i) (a-b+1) ≤
      ((1+rho z*u)/(1+rho z))*(1-strideRatio z)*
        weighted (excessWeight m a b z) (fun _ => 1) (a-b+1) := by
  apply parity_geometric_mgf _ _ _ _ _ (rho_nonneg z)
    (strideRatio_nonneg z) hu hguard
    (excessWeight_nonneg m a b z hz.le)
  · intro i hi
    simp [excessWeight, show ¬ i ≤ a-b by omega]
  · exact excessWeight_step m a b ha z hz
  · intro i
    simpa [multiRatio, strideRatio] using
      actual_excess_multiscale_pointwise 1 m a b i 2 ha z hz

/-- The pair payment improves the linearized conditional log-MGF. -/
def localBudget (z a2 T : ℝ) : ℝ :=
  T*(rho z/((1+rho z)*(1-a2*T))+
    2*strideRatio z/(1-strideRatio z-2*a2*T))

theorem conditional_exp_cap (m a b : ℕ) (ha : a ≤ m) (z t a2 T : ℝ)
    (hz : 0 < z) (ht : 0 ≤ t) (hta : t ≤ a2) (hT : 0 ≤ T)
    (hg : 2*a2*T < 1-strideRatio z) :
    conditional m a b z (fun l => Real.exp (t*T*(l:ℝ))) ≤
      Real.exp (t*T*((m-a:ℕ):ℝ)+t*localBudget z a2 T) := by
  let r := rho z
  let s := strideRatio z
  let x := t*T
  let y := a2*T
  let u := Real.exp x
  let w := excessWeight m a b z
  let n := a-b+1
  let W := weighted w (fun _ => 1) n
  let A := weighted w (fun i => u^i) n
  have hr : 0 ≤ r := rho_nonneg z
  have hs : 0 ≤ s := strideRatio_nonneg z
  have hx : 0 ≤ x := mul_nonneg ht hT
  have hxy : x ≤ y := mul_le_mul_of_nonneg_right hta hT
  have hg' : 2*y < 1-s := by simpa [y,s,mul_assoc] using hg
  have hD0 : 0 < 1-s-2*y := by linarith
  have hD : 0 < 1-s-2*x := by linarith
  have hx1 : 0 < 1-x := by linarith
  have hy1 : 0 < 1-y := by linarith
  have hx2 : 0 < 1-2*x := by linarith
  have hr1 : 0 < 1+r := by linarith
  have hu : 1 ≤ u := by
    dsimp [u]
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hx
  have hW : 0 < W := normalizer_pos m a b ha z hz.le
  have hb1 : u ≤ 1/(1-x) := exp_upper_recip x (by linarith)
  have hb2 : u^2*(1-2*x) ≤ 1 := by
    have h := (le_div_iff₀ hx2).mp (exp_upper_recip (2*x) (by linarith))
    rw [show 2*x=x+x by ring,Real.exp_add] at h
    nlinarith only [h]
  have hcmp : 1-s-2*x ≤ (1-2*x)*(1-s*u^2) := by
    have hh := mul_le_mul_of_nonneg_left hb2 hs
    nlinarith only [hh]
  have hpos : 0 < 1-s*u^2 := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hx2.le hn
    linarith only [hh,hcmp,hD]
  have hm : (1-s*u^2)*A ≤ ((1+r*u)/(1+r))*(1-s)*W :=
    actual_parity_mgf m a b ha z u hz hu hpos
  let C : ℝ := (1+r*u)/(1+r)
  let D : ℝ := (1-s)/(1-s*u^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hDnonneg : 0 ≤ D := by dsimp [D]; exact div_nonneg (by linarith) hpos.le
  have hratio : A/W ≤ C*D := by
    dsimp [D]
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hW hpos).2
    simpa only [C,mul_comm A (1-s*u^2)] using hm
  have hcapC : C ≤ Real.exp (r*x/((1+r)*(1-y))) := by
    calc
      _ ≤ (1+r*(1/(1-x)))/(1+r) := by
        apply div_le_div_of_nonneg_right _ hr1.le
        exact add_le_add_right (mul_le_mul_of_nonneg_left hb1 hr) 1
      _ = 1+r*x/((1+r)*(1-x)) := by
        field_simp [ne_of_gt hx1,ne_of_gt hr1]; ring
      _ ≤ 1+r*x/((1+r)*(1-y)) := by
        apply add_le_add_right
        exact div_le_div_of_nonneg_left (mul_nonneg hr hx)
          (mul_pos hr1 hy1)
          (mul_le_mul_of_nonneg_left (by linarith only [hxy]) hr1.le)
      _ ≤ _ := by nlinarith only [Real.add_one_le_exp (r*x/((1+r)*(1-y)))]
  have hcapD : D ≤ Real.exp (2*s*x/(1-s-2*y)) := by
    calc
      _ ≤ ((1-2*x)*(1-s))/(1-s-2*x) := by
        apply (div_le_div_iff₀ hpos hD).2
        have h := mul_le_mul_of_nonneg_right hcmp (show 0 ≤ 1-s by linarith)
        nlinarith only [h]
      _ = 1+2*s*x/(1-s-2*x) := by field_simp [ne_of_gt hD]; ring
      _ ≤ 1+2*s*x/(1-s-2*y) := by
        apply add_le_add_right
        exact div_le_div_of_nonneg_left (by positivity) hD0 (by linarith only [hxy])
      _ ≤ _ := by nlinarith only [Real.add_one_le_exp (2*s*x/(1-s-2*y))]
  have hb : A/W ≤ Real.exp (t*localBudget z a2 T) := by
    calc
      _ ≤ C*D := hratio
      _ ≤ Real.exp (r*x/((1+r)*(1-y)))*
          Real.exp (2*s*x/(1-s-2*y)) :=
        mul_le_mul hcapC hcapD hDnonneg (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        dsimp [localBudget,r,s,x,y]
        ring
  let F := Real.exp (t*T*((m-a:ℕ):ℝ))
  have he : (fun i : ℕ => Real.exp (t*T*((m-a+i:ℕ):ℝ))) =
      (fun i => F*u^i) := by
    funext i
    rw [Nat.cast_add, show t*T*(((m-a:ℕ):ℝ)+(i:ℝ)) =
      t*T*((m-a:ℕ):ℝ)+x*(i:ℝ) by dsimp [x]; ring,Real.exp_add]
    congr 1
    dsimp [u]
    rw [← Real.exp_nat_mul x i]
    congr 1
    ring
  change weighted w (fun i => Real.exp (t*T*((m-a+i:ℕ):ℝ))) n / W ≤ _
  rw [he,weighted_scale,mul_div_assoc]
  calc
    F*(A/W) ≤ F*Real.exp (t*localBudget z a2 T) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]

end
#print axioms actual_parity_mgf
#print axioms conditional_exp_cap
end Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss.ParityMGF
