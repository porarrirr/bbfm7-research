import Swarm.Contributions.BBFM7CentralChordInduction
import Mathlib.Data.Nat.Choose.Sum

open Polynomial Finset BinaryShape BinaryResearch
open Swarm.BBFM7.CentralChord

namespace Swarm.BBFM7.LinearResidualChord
noncomputable section
set_option maxHeartbeats 0
set_option linter.deprecated false

/-- Exact centered interval expansion of a symmetric unimodal mask.
The weights are its lower-half first differences. -/
def layer (H : ℤ[X]) (d a : ℕ) : ℤ[X] :=
  C (firstDifference H a) * (X^a * uniform (d+1-2*a))

lemma layer_coeff (H : ℤ[X]) (d a k : ℕ) (ha : 2*a≤d) :
    (layer H d a).coeff k =
      if a≤k ∧ k+a≤d then firstDifference H a else 0 := by
  rw [layer, coeff_C_mul, coeff_X_pow_mul']
  by_cases h : a≤k
  · rw [if_pos h, uniform_coeff]
    by_cases hk : k+a≤d
    · have hs : k-a<d+1-2*a := by omega
      simp [h,hk,hs]
    · have hs : ¬ k-a<d+1-2*a := by omega
      simp [h,hk,hs]
  · simp [h]

lemma layer_weight_nonneg (H : ℤ[X]) (d a : ℕ)
    (hH : HasShape H d) (ha : 2*a≤d) :
    0≤firstDifference H a := by
  have h := intCoeff_mono H d hH ((a:ℤ)-1) (by omega)
  rw [show (a:ℤ)-1+1=a by ring] at h
  exact sub_nonneg.mpr h

lemma sum_weights (H : ℤ[X]) (q : ℕ) :
    (∑ a ∈ range (q+1), firstDifference H a)=H.coeff q := by
  induction q with
  | zero => simp [firstDifference,intCoeff]
  | succ q ih =>
    rw [sum_range_succ,ih,firstDifference,
      show ((q+1:ℕ):ℤ)-1=(q:ℤ) by omega,intCoeff_nat,intCoeff_nat]
    ring

theorem centered_layers (H : ℤ[X]) (d : ℕ) (hH : HasShape H d) :
    H=∑ a ∈ range (d/2+1),layer H d a := by
  ext k
  rw [finsetSum_coeff]
  by_cases hk : k≤d
  · let q:=min k (d-k)
    have hq : q≤d/2 := by
      dsimp [q]
      by_cases h : k≤d-k
      · rw [min_eq_left h]; omega
      · rw [min_eq_right (by omega)]; omega
    have hqa : ∀ a : ℕ, a≤q ↔ a≤k ∧ k+a≤d := by
      intro a
      dsimp [q]
      rw [le_min_iff]
      omega
    have hs : range (q+1) ⊆ range (d/2+1) := range_mono (by omega)
    have he : (∑ a ∈ range (q+1),(layer H d a).coeff k)=
        ∑ a ∈ range (d/2+1),(layer H d a).coeff k := by
      apply sum_subset hs
      intro a ha hn
      have ham := mem_range.mp ha
      have hna : ¬ a≤q := by
        simp only [mem_range] at hn
        omega
      rw [layer_coeff H d a k (by omega),if_neg (fun h => hna ((hqa a).mpr h))]
    rw [← he]
    have hsum : (∑ a ∈ range (q+1),(layer H d a).coeff k)=
        ∑ a ∈ range (q+1),firstDifference H a := by
      apply sum_congr rfl
      intro a ha
      have hle : a≤q := by have := mem_range.mp ha; omega
      rw [layer_coeff H d a k (by omega),if_pos ((hqa a).mp hle)]
    rw [hsum,sum_weights]
    by_cases h : k≤d-k
    · dsimp [q]; rw [min_eq_left h]
    · dsimp [q]; rw [min_eq_right (by omega)]
      exact hH.symm k hk
  · rw [hH.support k (by omega)]
    symm
    apply sum_eq_zero
    intro a ha
    have ham := mem_range.mp ha
    rw [layer_coeff H d a k (by omega),if_neg (by omega)]

lemma curvature_eq_diff (P : ℤ[X]) (z : ℤ) :
    curvature P z=firstDifference P z-firstDifference P (z+1) := by
  unfold curvature firstDifference
  rw [show z+1-1=z by ring]
  ring

lemma curvature_sum (s : Finset ℕ) (P : ℕ → ℤ[X]) (z : ℤ) :
    curvature (∑ a ∈ s,P a) z=∑ a ∈ s,curvature (P a) z := by
  simp only [curvature_eq_diff, firstDifference_sum, sum_sub_distrib]

lemma layer_curvature (H P : ℤ[X]) (d a : ℕ) (ha : 2*a≤d) (z : ℤ) :
    curvature (layer H d a*P) z =
      firstDifference H a *
        (firstDifference P (z+a-d)-firstDifference P (z-a+1)) := by
  rw [layer,show C (firstDifference H a)*(X^a*uniform (d+1-2*a))*P=
    C (firstDifference H a)*(X^a*(uniform (d+1-2*a)*P)) by ring]
  rw [curvature_eq_diff,firstDifference_scale_shift,firstDifference_scale_shift,
    ← mul_sub,show z+1-a=z-a+1 by ring,← curvature_eq_diff,uniform_curvature]
  have hcast : ((d+1-2*a:ℕ):ℤ)=(d:ℤ)+1-2*(a:ℤ) := by omega
  rw [hcast,show z-(a:ℤ)-(d+1-2*(a:ℤ))+1=z+a-d by ring]

/-- A single actual interval layer pays its full chord margin. No
exponential loss from peeling only a fixed small binomial factor. -/
theorem mask_layer_margin (H P : ℤ[X]) (d a : ℕ)
    (hH : HasShape H d) (ha : 2*a≤d) (lo hi z : ℤ)
    (hP : Chord (firstDifference P) lo hi)
    (hlo : lo≤2*z+1-d) (hhi : 2*z+1-d≤hi) :
    firstDifference H a *
      (firstDifference P (z+a-d)-firstDifference P (z-a+1)) ≤
        curvature (H*P) z := by
  have he : H*P=∑ b ∈ range (d/2+1),layer H d b*P := by
    rw [← sum_mul,← centered_layers H d hH]
  rw [he,curvature_sum,← layer_curvature H P d a ha z]
  exact Finset.single_le_sum (f:=fun b => curvature (layer H d b*P) z)
    (fun b hb => by
      have hbm := mem_range.mp hb
      have hb2 : 2*b≤d := by
        have hle : b≤d/2 := Nat.le_of_lt_succ hbm
        have hm := (Nat.le_div_iff_mul_le (by norm_num : 0<2)).mp hle
        omega
      rw [layer_curvature H P d b hb2 z]
      apply mul_nonneg (layer_weight_nonneg H d b hH hb2)
      exact sub_nonneg.mpr (hP (z+b-d) (z-b+1) (by omega) (by omega) (by omega)))
    (mem_range.mpr (by
      have hadiv : a≤d/2 := by
        apply (Nat.le_div_iff_mul_le (by norm_num : 0<2)).mpr
        omega
      exact Nat.lt_succ_of_le hadiv))

def residualBlock (m j : ℕ) : ℤ[X] :=
  tailFactor m j*(1+X)^(2*j-1)*(numB j).comp (X^2)

lemma residualBlock_mul (m j : ℕ) (hj : 1≤j) :
    (1+X)*residualBlock m j=sourceBlock m j := by
  unfold residualBlock sourceBlock
  have hp : (1+X : ℤ[X])^(2*j)=(1+X)^(2*j-1)*(1+X) := by
    nth_rw 1 [show 2*j=(2*j-1)+1 by omega]
    rw [pow_succ]
  rw [hp]
  ring

/-- The verified source midpoint chord survives the division of a high
source block by one Bernoulli factor. The width is unchanged. -/
theorem upper_residual_chord (m j W : ℕ) (hjm : j≤m)
    (hr : m-j+3≤2*j)
    (h : Chord (firstDifference (numB j))
      (2*(center j:ℤ)+1-W) (2*(center j:ℤ)+1)) :
    Chord (firstDifference (residualBlock m j))
      (2*(center (2*m):ℤ)-2*W) (2*(center (2*m):ℤ)) := by
  let R := 2*j-(m-j)-3
  let Q : ℤ[X] := (1+X)^2*(numB j).comp (X^2)
  have hQ := dyadic_twice_chord _ _ _ h
  change Chord (firstDifference Q) _ _ at hQ
  have hB := binomial_chord Q _ _ hQ R
  have hU := chord_uniform_product _ _ _ hB (Ico j m)
  have he : residualBlock m j=(∏ i ∈ Ico j m, uniform (2*jumpLength i))*((1+X)^R*Q) := by
    rw [residualBlock,← filled_tail m j hjm]
    have hp : (1+X : ℤ[X])^(2*j-1)=(1+X)^(m-j)*(1+X)^R*(1+X)^2 := by
      rw [←pow_add,←pow_add]
      congr 1
      dsimp [R]
      omega
    rw [hp]
    dsimp [Q]
    ring
  rw [he]
  have hs := uniform_tail_sum m j
  have hc := tail_center m j hjm
  have hd := center_double j
  have hdegree : 4*center j+(R+2)+(∑ i ∈ Ico j m,(2*jumpLength i-1))=
      2*center (2*m)-1 := by dsimp [R]; omega
  have hdegreez := congrArg (fun n : ℕ => (n:ℤ)) hdegree
  push_cast [Nat.cast_sub (show 1≤2*center (2*m) by omega)] at hdegreez
  convert hU using 1 <;> omega

lemma shape_one : HasShape (1 : ℤ[X]) 0 := by
  constructor
  · intro k hk
    simp [coeff_one,show k≠0 by omega]
  · intro k hk
    have : k=0 := by omega
    subst k
    simp
  · intro k
    simp [coeff_one]
    split_ifs <;> norm_num
  · intro k hk
    omega

/-- Exact four-point layer weight of the entire odd binomial mask. -/
def topWeight (m : ℕ) : ℤ :=
  firstDifference ((1+X : ℤ[X])^(2*m-3)) (m-3:ℕ)

theorem topWeight_large (m : ℕ) (hm : 4≤m) :
    (2:ℤ)^(2*m)≤8*(m:ℤ)^2*topWeight m := by
  let d:=2*m-3
  let a:=m-3
  let B : ℤ := d.choose a
  let T : ℤ := d.choose (m-2)
  have ha : 1≤a := by dsimp [a]; omega
  have hd : a≤d := by dsimp [a,d]; omega
  have hchoose : (d.choose a:ℤ)*(a:ℤ) =
      (d.choose (a-1):ℤ)*((m:ℤ)+1) := by
    have hn : d.choose a*a=d.choose (a-1)*(m+1) := by
      have h := Nat.choose_succ_right_eq d (a-1)
      rw [Nat.sub_add_cancel ha] at h
      have hdif : d-(a-1)=m+1 := by dsimp [d,a]; omega
      rwa [hdif] at h
    exact_mod_cast hn
  have hnext : (d.choose (a+1):ℤ)*((a+1:ℕ):ℤ)=
      (d.choose a:ℤ)*((d-a:ℕ):ℤ) := by
    exact_mod_cast Nat.choose_succ_right_eq d a
  have hW : (m:ℤ)+1>0 := by positivity
  have hw : ((m:ℤ)+1)*topWeight m=4*B := by
    have he : (topWeight m)=B-(d.choose (a-1):ℤ) := by
      unfold topWeight firstDifference
      change intCoeff ((1+X : ℤ[X])^d) (a:ℤ)-
        intCoeff ((1+X : ℤ[X])^d) ((a:ℤ)-1)=_
      rw [show (a:ℤ)-1=((a-1:ℕ):ℤ) by omega,intCoeff_nat,intCoeff_nat,
        coeff_one_add_X_pow,coeff_one_add_X_pow]
    rw [he]
    have h2 : (a:ℤ)=(m:ℤ)-3 := by dsimp [a]; omega
    rw [h2] at hchoose
    dsimp [B]
    nlinarith only [hchoose]
  have hbT : T≤2*B := by
    have he : a+1=m-2 := by dsimp [a]; omega
    rw [he,Nat.cast_sub (by omega : 2≤m)] at hnext
    have hda : d-a=m := by dsimp [d,a]; omega
    rw [hda] at hnext
    have hpos : 0<(m:ℤ)-2 := by omega
    have hBnonneg : 0≤(d.choose a:ℤ) := by positivity
    have hprod : 0≤(d.choose a:ℤ)*((m:ℤ)-4) :=
      mul_nonneg hBnonneg (by omega)
    have hmul : (d.choose (m-2):ℤ)*((m:ℤ)-2) ≤
        (2*(d.choose a:ℤ))*((m:ℤ)-2) := by
      calc (d.choose (m-2):ℤ)*((m:ℤ)-2) = (d.choose a:ℤ)*(m:ℤ) := hnext
        _ ≤ (2*(d.choose a:ℤ))*((m:ℤ)-2) := by nlinarith only [hprod]
    have hr := le_of_mul_le_mul_right hmul hpos
    dsimp [T,B]
    exact hr
  have hmass : (2:ℤ)^d≤((d:ℤ)+1)*T := by
    dsimp [T]
    have hn : 2^d≤(d+1)*d.choose (m-2) := by
      rw [← Nat.sum_range_choose]
      calc
        ∑ i ∈ range (d+1),d.choose i ≤
          ∑ _i ∈ range (d+1),d.choose (m-2) := by
            apply sum_le_sum
            intro i hi
            simpa [show d/2=m-2 by dsimp [d]; omega] using Nat.choose_le_middle i d
        _ = _ := by simp
    exact_mod_cast hn
  have hdcast : (d:ℤ)+1=2*(m:ℤ)-2 := by dsimp [d]; omega
  have hw0 : 0≤topWeight m :=
    layer_weight_nonneg _ d a (by simpa using binomial_mul_shape (1:ℤ[X]) 0 d shape_one)
      (by dsimp [a,d]; omega)
  have hmass' := hmass.trans (mul_le_mul_of_nonneg_left hbT (show 0≤(d:ℤ)+1 by positivity))
  rw [hdcast] at hmass'
  have hbound : (2:ℤ)^d≤(m:ℤ)^2*topWeight m := by
    have h := mul_nonneg (show 0≤(m:ℤ)-1 by omega) (show 0≤topWeight m by exact hw0)
    have h2 := congrArg (fun x : ℤ => ((m:ℤ)-1)*x) hw
    nlinarith only [hmass',h2,hw0]
  have hp : (2:ℤ)^(2*m)=8*(2:ℤ)^d := by
    rw [show 2*m=d+3 by dsimp [d]; omega,pow_add]
    norm_num
    ring
  rw [hp]
  exact (mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℤ)≤8)).trans (by ring_nf; exact le_rfl)

/-- The top residual block supplies the full four-point-layer margin.
The source chord is the already verified strict invariant, not residual PC. -/
theorem top_residual_margin (m W u : ℕ) (hm : 49≤m)
    (hu : 1≤u) (huW : u<W)
    (h : StrictCentral (numB m) (center m) W ((2:ℤ)^(2*(m/2)))) :
    topWeight m*(2:ℤ)^(2*(m/2)) ≤
      curvature (residualBlock m m) ((center (2*m):ℤ)-1-u) := by
  let Q : ℤ[X] := (1+X)^2*(numB m).comp (X^2)
  let d:=2*m-3
  let a:=m-3
  let z : ℤ := (center (2*m):ℤ)-1-u
  let H : ℤ[X] := (1+X)^d
  have he : residualBlock m m=H*Q := by
    rw [residualBlock,tailFactor_self,one_mul]
    dsimp [H,Q,d]
    rw [show 2*m-1=(2*m-3)+2 by omega,pow_add]
    ring
  have hQ := dyadic_twice_chord _ _ _
    (strict_to_chord _ _ _ _ (numB_shape m (by omega)) (by positivity) h)
  change Chord (firstDifference Q)
    (2*(2*(center m:ℤ)+1-W)+1) (2*(2*(center m:ℤ)+1)+1) at hQ
  have hH : HasShape H d := by dsimp [H]; simpa using binomial_mul_shape (1:ℤ[X]) 0 d shape_one
  have hc := center_double m
  have hmargin := mask_layer_margin H Q d a hH (by dsimp [a,d]; omega) _ _ z hQ
      (by dsimp [z,d]; omega) (by dsimp [z,d]; omega)
  have hout : (2:ℤ)^(2*(m/2))≤firstDifference Q (z+a-d)-firstDifference Q (z-a+1) := by
    dsimp only [Q]
    rw [dyadic_twice_firstDifference,dyadic_twice_firstDifference]
    by_cases hu2 : 2≤u
    · apply h
      · dsimp [z,a,d]; omega
      · dsimp [z,a,d]; omega
      · dsimp [z,a,d]; omega
    · have hu1 : u=1 := by omega
      have hleft : (z+(a:ℤ)-(d:ℤ))/2=(center m:ℤ)-1 := by
        dsimp [z,a,d]
        omega
      have hright : (z-(a:ℤ)+1)/2=(center m:ℤ)+1 := by
        dsimp [z,a,d]
        omega
      rw [hleft,hright]
      have hcen := center_window (2*(m/2)) (by omega)
      have hce := center_even_part m
      have hs := (strong_even (m/2) (by omega)).slopes (center m-1) (by omega) (by omega)
      rw [← numB_even_part m] at hs
      have hδ : firstDifference (numB m) ((center m:ℤ)-1)=
          (numB m).coeff (center m-1)-(numB m).coeff (center m-1-1) := by
        unfold firstDifference
        rw [show (center m:ℤ)-1=((center m-1:ℕ):ℤ) by omega,
          show ((center m-1:ℕ):ℤ)-1=((center m-1-1:ℕ):ℤ) by omega,
          intCoeff_nat,intCoeff_nat]
      have hn := intCoeff_upper_mono (numB m) (2*center m) (numB_shape m (by omega))
        (center m:ℤ) (by omega)
      have hn' : firstDifference (numB m) ((center m:ℤ)+1)≤0 := by
        unfold firstDifference
        rw [show (center m:ℤ)+1-1=center m by ring]
        omega
      rw [hδ]
      have hp := two_pow_le_three_pow (2*(m/2))
      omega
  rw [he]
  have hh := mul_le_mul_of_nonneg_left hout (layer_weight_nonneg H d a hH (by dsimp [a,d]; omega))
  exact hh.trans hmargin

#print axioms centered_layers
#print axioms mask_layer_margin
#print axioms upper_residual_chord
#print axioms topWeight_large
#print axioms top_residual_margin
end
end Swarm.BBFM7.LinearResidualChord
