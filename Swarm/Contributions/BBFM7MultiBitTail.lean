import Swarm.Contributions.BBFM7MultiBitSourcePayment

/-! Normalize the actual coarse moments uniformly in the row count.
The high dyadic remainder is paid by a finite geometric telescope. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.MultiBitMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
noncomputable section

lemma score_le_original (z : ℝ) (i : ℕ) (hz : 0 < z) (hz1 : z ≤ 1) :
    scoreCoeff z i ≤ 2*(2:ℝ)^i*probability (levelTilt i z) := by
  have ht := levelTilt_range i z hz hz1
  have hp : 0 ≤ probability ((levelTilt i z)^2) :=
    (AggregateLoss.prob_pos _ (sq_pos_of_pos ht.1)).le
  unfold scoreCoeff
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hp) (by positivity)

lemma score_ratio_le (z : ℝ) (i : ℕ) (hz : 0 < z) (hz1 : z ≤ 1) :
    scoreCoeff z i/probability (levelTilt i z) ≤ 2*(2:ℝ)^i := by
  apply (div_le_iff₀ (AggregateLoss.prob_pos _ (levelTilt_range i z hz hz1).1)).2
  exact score_le_original z i hz hz1

/-- The capacity-times-first-moment norm has a much smaller high-stride
bound than summing the unconditional marginal second moments. -/
lemma layerNorm_high (m i : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    layerNorm m z i ≤ Real.sqrt (m:ℝ) *
      Real.sqrt (6*(2:ℝ)^i*levelTilt i z) := by
  let w := (2:ℝ)^i
  let p := probability (levelTilt i z)
  let x := levelTilt i z
  let B := scoreCoeff z i
  have hx : 0 < x := (levelTilt_range i z hz hz1).1
  have hw : 0 < w := by dsimp [w]; positivity
  have hp : 0 ≤ p := (AggregateLoss.prob_pos _ hx).le
  have hp' : p ≤ x := AllTiltDisplacement.prob_le_tilt _ hx.le
  have hB := score_ratio_le z i hz hz1
  change min (B/p*Real.sqrt 3)
      (min (B/p*Real.sqrt ((3/2)*p*(m:ℝ)/w)) (B*(m:ℝ)/w)) ≤ _
  calc
    _ ≤ B/p*Real.sqrt ((3/2)*p*(m:ℝ)/w) := (min_le_right _ _).trans (min_le_left _ _)
    _ ≤ 2*w*Real.sqrt ((3/2)*p*(m:ℝ)/w) :=
      mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _)
    _ = Real.sqrt ((2*w)^2*((3/2)*p*(m:ℝ)/w)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2*w)]
    _ = Real.sqrt ((m:ℝ)*(6*w*p)) := by
      congr 1
      field_simp [hw.ne']
      ring
    _ ≤ Real.sqrt ((m:ℝ)*(6*w*x)) := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp' (by positivity))
        (Nat.cast_nonneg _))
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg _)]

def highPotential (z : ℝ) (i : ℕ) : ℝ :=
  Real.sqrt (6*(2:ℝ)^i*levelTilt i z)

lemma highPotential_step (z : ℝ) (i : ℕ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hc : levelTilt i z ≤ 1/8) :
    highPotential z (i+1) ≤ highPotential z i/2 := by
  let x := levelTilt i z
  let w := (2:ℝ)^i
  have hx : 0 ≤ x := (levelTilt_range i z hz hz1).1.le
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hsq : 6*(2*w)*x^2 ≤ (6*w*x)/4 := by
    have hh := mul_le_mul_of_nonneg_right hc hx
    calc
      _ = (12*w)*(x*x) := by ring
      _ ≤ (12*w)*(1/8*x) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  unfold highPotential
  rw [levelTilt_step, pow_succ]
  calc
    Real.sqrt (6*((2:ℝ)^i*2)*(levelTilt i z)^2)
      = Real.sqrt (6*(2*w)*x^2) := by dsimp [w,x]; congr 1; ring
    _ ≤ Real.sqrt ((6*w*x)/4) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (6*w*x)/2 := by
      rw [show 6*w*x/4=(1/4)*(6*w*x) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/4)]
      have hs : Real.sqrt (1/4:ℝ) = 1/2 := by
        rw [show (1/4:ℝ)=(1/2)^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]
      rw [hs]
      ring

private lemma shifted_sum (f : ℕ → ℝ) (i t : ℕ) :
    (∑ j ∈ range (t+1), f (i+j)) =
      f i+∑ j ∈ range t, f (i+1+j) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero]
  have he : (∑ j ∈ range t, f (i+(j+1))) =
      ∑ j ∈ range t, f (i+1+j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [show i+(j+1)=i+1+j by omega]
  rw [he]
  ring

/-- Bound all remaining strides by one initial geometric potential.
This is a finite induction in the actual number of omitted levels. -/
theorem high_tail_potential (m i t : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hc : levelTilt i z ≤ 1/8) :
    tailNorm m i t z ≤ 2*Real.sqrt (m:ℝ)*highPotential z i := by
  induction t generalizing i with
  | zero =>
    simp only [tailNorm, range_zero, sum_empty]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  | succ t ih =>
    have hx : 0 ≤ levelTilt i z := (levelTilt_range i z hz hz1).1.le
    have hn : levelTilt (i+1) z ≤ 1/8 := by
      rw [levelTilt_step]
      nlinarith only [hc,mul_nonneg hx (show 0 ≤ 1-levelTilt i z by linarith)]
    have ht := ih (i+1) hn
    have hs := highPotential_step z i hz hz1 hc
    unfold tailNorm
    rw [shifted_sum]
    calc
      _ ≤ Real.sqrt (m:ℝ)*highPotential z i+
          2*Real.sqrt (m:ℝ)*highPotential z (i+1) :=
        add_le_add (layerNorm_high m i z hz hz1) ht
      _ ≤ Real.sqrt (m:ℝ)*highPotential z i+
          2*Real.sqrt (m:ℝ)*(highPotential z i/2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity))
      _ = _ := by ring

/-- The exact padding 10^-9 used by the original moderate ledger pays
every stride ≥512, with no restriction on the number of rows. -/
theorem moderate_tail512 (m t : ℕ) (z : ℝ) (hz : 0 < z) (hz9 : z ≤ 8/9) :
    tailNorm m 9 t z ≤ Real.sqrt (m:ℝ)*(1/10^9) := by
  have hz1 : z ≤ 1 := by linarith
  have ht : levelTilt 9 z ≤ (8/9:ℝ)^512 := by
    rw [levelTilt_pow]
    norm_num only [show (2:ℕ)^9=512 by norm_num]
    exact pow_le_pow_left₀ hz.le hz9 _
  have hc : levelTilt 9 z ≤ 1/8 := by
    apply ht.trans
    calc
      (8/9:ℝ)^512 ≤ (8/9:ℝ)^18 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
      _ ≤ 1/8 := by norm_num
  have hpot : highPotential z 9 ≤ 1/(2*10^9) := by
    unfold highPotential
    have hsmall : (8/9:ℝ)^512 ≤ (1/3:ℝ)^50 := by
      calc
        _ ≤ (8/9:ℝ)^500 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
        _ = ((8/9:ℝ)^10)^50 := by rw [show 500=10*50 by norm_num, pow_mul]
        _ ≤ _ := pow_le_pow_left₀ (pow_nonneg (by norm_num) _)
          (by norm_num : (8/9:ℝ)^10 ≤ 1/3) _
    have hh : 6*(2:ℝ)^9*levelTilt 9 z ≤ (1/(2*10^9):ℝ)^2 := by
      have hm := mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 6*(2:ℝ)^9)
      norm_num only [show (2:ℕ)^9=512 by norm_num] at hm
      have hsmall3072 : 3072*(8/9:ℝ)^512 ≤ (1/(2*10^9):ℝ)^2 := by
        calc
          _ ≤ 3072*(1/3:ℝ)^50 :=
            mul_le_mul_of_nonneg_left hsmall (by norm_num)
          _ ≤ _ := by norm_num
      rw [show 6*(2:ℝ)^9=3072 by norm_num]
      exact hm.trans hsmall3072
    exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (by norm_num))
  calc
    _ ≤ 2*Real.sqrt (m:ℝ)*highPotential z 9 := high_tail_potential m 9 t z hz hz1 hc
    _ ≤ 2*Real.sqrt (m:ℝ)*(1/(2*10^9)) := mul_le_mul_of_nonneg_left hpot (by positivity)
    _ = _ := by ring

/-- Upper bound on the ratio of the literal score to its actual
probability; use both the original factor bound and the cell endpoints. -/
def ratioBudget (i : ℕ) (pl B : ℝ) : ℝ :=
  if 0 < pl then min (2*(2:ℝ)^i) (B/pl) else 2*(2:ℝ)^i

theorem score_ratio_cell (z pl B : ℝ) (i : ℕ)
    (hz : 0 < z) (hz1 : z ≤ 1)
    (hp : pl ≤ probability (levelTilt i z)) (hB : scoreCoeff z i ≤ B) :
    scoreCoeff z i/probability (levelTilt i z) ≤ ratioBudget i pl B := by
  have hB0 : 0 ≤ B := (score_nonneg z hz hz1 i).trans hB
  have hp0 : 0 < probability (levelTilt i z) :=
    AggregateLoss.prob_pos _ (levelTilt_range i z hz hz1).1
  unfold ratioBudget
  split_ifs with hl
  · exact le_min (score_ratio_le z i hz hz1)
      ((div_le_div_of_nonneg_right hB hp0.le).trans
        (div_le_div_of_nonneg_left hB0 hl hp))
  · exact score_ratio_le z i hz hz1

private lemma sqrt_three_scaled (m M : ℕ) (hm : M ≤ m) (hM : 0 < M) :
    Real.sqrt 3 ≤ Real.sqrt (m:ℝ)*Real.sqrt (3/(M:ℝ)) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hmr : (M:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hM
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hMr).2
  linarith only [hmr]

/-- Cell-uniform unbounded-row coarse payment, before summing the
finitely many retained levels. pl, pu, B are deterministic enclosures
of the physical probability and score coefficient. -/
theorem layerNorm_cell (m M i : ℕ) (z pl pu B : ℝ)
    (hm : M ≤ m) (hM : 0 < M) (hz : 0 < z) (hz1 : z ≤ 1)
    (hpl : pl ≤ probability (levelTilt i z)) (hpu : probability (levelTilt i z) ≤ pu)
    (hB : scoreCoeff z i ≤ B) :
    layerNorm m z i ≤ Real.sqrt (m:ℝ)*
      (ratioBudget i pl B*min (Real.sqrt (3/(M:ℝ)))
        (Real.sqrt ((3/2)*pu/(2:ℝ)^i))) := by
  let w := (2:ℝ)^i
  let p := probability (levelTilt i z)
  let c := scoreCoeff z i/p
  let R := ratioBudget i pl B
  have hw : 0 < w := by dsimp [w]; positivity
  have hp : 0 < p := AggregateLoss.prob_pos _ (levelTilt_range i z hz hz1).1
  have hc : 0 ≤ c := div_nonneg (score_nonneg z hz hz1 i) hp.le
  have hR : c ≤ R := score_ratio_cell z pl B i hz hz1 hpl hB
  have hR0 : 0 ≤ R := hc.trans hR
  have h1 : layerNorm m z i ≤ Real.sqrt (m:ℝ)*(R*Real.sqrt (3/(M:ℝ))) := by
    change min (c*Real.sqrt 3) (min _ _) ≤ _
    calc
      _ ≤ c*Real.sqrt 3 := min_le_left _ _
      _ ≤ R*(Real.sqrt (m:ℝ)*Real.sqrt (3/(M:ℝ))) :=
        mul_le_mul hR (sqrt_three_scaled m M hm hM) (Real.sqrt_nonneg _) hR0
      _ = _ := by ring
  have h2 : layerNorm m z i ≤ Real.sqrt (m:ℝ)*(R*Real.sqrt ((3/2)*pu/w)) := by
    change min (c*Real.sqrt 3) (min (c*Real.sqrt ((3/2)*p*(m:ℝ)/w)) _) ≤ _
    have he : (3/2)*p*(m:ℝ)/w = (m:ℝ)*((3/2)*p/w) := by ring
    calc
      _ ≤ c*Real.sqrt ((3/2)*p*(m:ℝ)/w) := (min_le_right _ _).trans (min_le_left _ _)
      _ = c*(Real.sqrt (m:ℝ)*Real.sqrt ((3/2)*p/w)) := by
        rw [he, Real.sqrt_mul (Nat.cast_nonneg _)]
      _ ≤ R*(Real.sqrt (m:ℝ)*Real.sqrt ((3/2)*pu/w)) :=
        mul_le_mul hR (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpu (by norm_num)) hw.le))
          (Real.sqrt_nonneg _)) (by positivity) hR0
      _ = _ := by ring
  change layerNorm m z i ≤ Real.sqrt (m:ℝ)*(R*min _ _)
  by_cases hs : Real.sqrt (3/(M:ℝ)) ≤ Real.sqrt ((3/2)*pu/w)
  · rw [min_eq_left hs]; exact h1
  · rw [min_eq_right (le_of_not_ge hs)]; exact h2

/-- The additional bounded-row option used in the first two bands. -/
theorem layerNorm_cell_capacity (m U i : ℕ) (z B : ℝ)
    (hm : m ≤ U) (hz : 0 < z) (hz1 : z ≤ 1) (hB : scoreCoeff z i ≤ B) :
    layerNorm m z i ≤ Real.sqrt (m:ℝ)*(B*Real.sqrt (U:ℝ)/(2:ℝ)^i) := by
  let w := (2:ℝ)^i
  have hw : 0 < w := by dsimp [w]; positivity
  have hB0 : 0 ≤ B := (score_nonneg z hz hz1 i).trans hB
  have hs : Real.sqrt (m:ℝ) ≤ Real.sqrt (U:ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hm)
  have hmn : (m:ℝ) ≤ Real.sqrt (m:ℝ)*Real.sqrt (U:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (m:ℝ))
    rw [← pow_two,Real.sq_sqrt (Nat.cast_nonneg m)] at hh
    exact hh
  calc
    _ ≤ scoreCoeff z i*(m:ℝ)/w := (min_le_right _ _).trans (min_le_right _ _)
    _ ≤ B*(Real.sqrt (m:ℝ)*Real.sqrt (U:ℝ))/w :=
      div_le_div_of_nonneg_right (mul_le_mul hB hmn (Nat.cast_nonneg _) hB0) hw.le
    _ = _ := by ring

end
#print axioms moderate_tail512
#print axioms layerNorm_cell
#print axioms layerNorm_cell_capacity
end Swarm.BBFM7.MultiBitMoments
