import Swarm.Contributions.BBFM7AggregateLagEnvelope
import Swarm.Contributions.BBFM7SlopeEnvelope
import BBFM.Binary.RefinementSmoothing

/-!
# Positive-ratio form of the aggregate lag envelope

This module converts the division-free integer envelopes into estimates for
the adjacent ratios of the geometric and smoothing summands.
-/

open Polynomial Finset BinaryResearch BinaryShape
open Swarm.BBFM7.AggregateLagEnvelope Swarm.BBFM7.SourceGrowth

namespace Swarm.BBFM7.RatioError

set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

noncomputable def lowerMass (m k : ℕ) : ℤ :=
  ∑ i ∈ range m, (sourceBlock m i).coeff k

lemma ratio_upper_of_mul {x y c d : ℝ} (hy : 0 < y) (hd : 0 < d)
    (h : x*d ≤ c*y) : x/y ≤ c/d := by
  exact (div_le_div_iff₀ hy hd).mpr h

lemma ratio_lower_of_mul {x y c d : ℝ} (hy : 0 < y) (hd : 0 < d)
    (h : c*y ≤ x*d) : c/d ≤ x/y := by
  exact (div_le_div_iff₀ hd hy).mpr h

lemma geometric_pos (m k : ℕ) (hm : 50 ≤ m) (hk : k ≤ center (2*m)) :
    0 < (jump (m-1) * numB (2*(m-1))).coeff k := by
  have hs := (source_recurrence_summands_shape (m-1) (by omega)).1
  have hs' : HasShape (jump (m-1) * numB (2*(m-1))) (2*center (2*m)) := by
    simpa only [show 2*(m-1)+2 = 2*m by omega] using hs
  have h0 : 0 < (jump (m-1) * numB (2*(m-1))).coeff 0 := by
    rw [mul_coeff_zero, jump_coeff_zero, one_mul]
    exact numB_coeff_pos (2*(m-1)) (by omega) 0 (by omega)
  exact shape_coeff_pos _ _ hs' h0 k (by omega)

lemma smoothing_pos (m k : ℕ) (hm : 50 ≤ m) (hk : k ≤ center (2*m)) :
    0 < ((1+X)^(2*m) * (numB m).comp (X^2)).coeff k := by
  have hs := (source_recurrence_summands_shape (m-1) (by omega)).2
  have hs' : HasShape ((1+X)^(2*m) * (numB m).comp (X^2)) (2*center (2*m)) := by
    simpa only [show 2*(m-1)+2 = 2*m by omega, show m-1+1 = m by omega] using hs
  have h0 : 0 < ((1+X)^(2*m) * (numB m).comp (X^2)).coeff 0 := by
    rw [mul_coeff_zero, coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_one,
      eval_X, add_zero, one_pow, one_mul, coeff_zero_eq_eval_zero, eval_comp,
      eval_pow, eval_X, zero_pow (by omega), ← coeff_zero_eq_eval_zero]
    exact numB_coeff_pos m (by omega) 0 (by omega)
  exact shape_coeff_pos _ _ hs' h0 k (by omega)

lemma lowerMass_pos (m k : ℕ) (hm : 50 ≤ m) (hk : k ≤ center (2*m)) :
    0 < lowerMass m k := by
  have h := geometric_pos m k hm hk
  rw [Swarm.BBFM7DoublePCStructure.geometric_eq_lower_blocks m (by omega), finsetSum_coeff] at h
  exact h

lemma topBlock_pos (m k : ℕ) (hm : 50 ≤ m) (hk : k ≤ center (2*m)) :
    0 < (sourceBlock m m).coeff k := by
  have h := smoothing_pos m k hm hk
  rw [Swarm.BBFM7DoublePCStructure.smoothing_eq_top_block] at h
  exact h

theorem geometric_ratio_upper (m t : ℕ) (hm : 50 ≤ m) (ht : 4 ≤ t)
    (htc : t-1 ≤ center (2*m))
    (hpc : ∀ i : ℕ, 6 ≤ i → i ≤ m → PowerConcave (2*(i : ℤ)-1) (numB i)) :
    ((lowerMass m t : ℝ)/(lowerMass m (t-1) : ℝ)) ≤
      (2*(m : ℝ)+2*(t : ℝ))/(t : ℝ) := by
  have hposint := lowerMass_pos m (t-1) hm htc
  have hpos : (0 : ℝ) < (lowerMass m (t-1) : ℝ) := by exact_mod_cast hposint
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hint := aggregate_upper_envelope m t (by omega) ht hpc
  change (t : ℤ)*(lowerMass m t) ≤
    (2*(m : ℤ)+2*(t : ℤ))*(lowerMass m (t-1)) at hint
  have hreal : (t : ℝ)*(lowerMass m t : ℝ) ≤
      (2*(m : ℝ)+2*(t : ℝ))*(lowerMass m (t-1) : ℝ) := by
    exact_mod_cast hint
  apply ratio_upper_of_mul hpos htpos
  rwa [mul_comm]

theorem geometric_ratio_lower (m t : ℕ) (hm : 50 ≤ m) (ht : 4 ≤ t)
    (htc : t-1 ≤ center (2*m))
    (hpc : ∀ i : ℕ, 6 ≤ i → i ≤ m → PowerConcave (2*(i : ℤ)-1) (numB i)) :
    (2*(m : ℝ)-(t : ℝ)+1)/(t : ℝ) -
        4*(m : ℝ)/((t : ℝ)*((t : ℝ)-1)) - 16/(t : ℝ) ≤
      ((lowerMass m t : ℝ)/(lowerMass m (t-1) : ℝ)) := by
  have hposint := lowerMass_pos m (t-1) hm htc
  have hpos : (0 : ℝ) < (lowerMass m (t-1) : ℝ) := by exact_mod_cast hposint
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht1pos : (0 : ℝ) < (t : ℝ)-1 := by nlinarith
  have hdpos : (0 : ℝ) < ((t : ℝ)-1)*(t : ℝ) := by positivity
  have hpc_even : ∀ i : ℕ, 6 ≤ i → i < m → Even i →
      PowerConcave (2*(i : ℤ)-1) (numB i) := by
    intro i hi him he
    exact hpc i hi (by omega)
  have hint := aggregate_lower_envelope m t (by omega) htc hpc_even
  change ((((t : ℤ)-1)*(2*(m : ℤ)-(t : ℤ)+1) -
      2*(2*(m : ℤ)+8*((t : ℤ)-1))) * lowerMass m (t-1)) ≤
    ((t : ℤ)-1)*(t : ℤ)*(lowerMass m t) at hint
  have hreal : ((((t : ℝ)-1)*(2*(m : ℝ)-(t : ℝ)+1) -
      2*(2*(m : ℝ)+8*((t : ℝ)-1))) * (lowerMass m (t-1) : ℝ)) ≤
      ((t : ℝ)-1)*(t : ℝ)*(lowerMass m t : ℝ) := by
    exact_mod_cast hint
  have hq : (((t : ℝ)-1)*(2*(m : ℝ)-(t : ℝ)+1) -
      2*(2*(m : ℝ)+8*((t : ℝ)-1))) / (((t : ℝ)-1)*(t : ℝ)) ≤
      (lowerMass m t : ℝ)/(lowerMass m (t-1) : ℝ) := by
    apply ratio_lower_of_mul hpos hdpos
    simpa [mul_comm, mul_left_comm, mul_assoc] using hreal
  have halg : (((t : ℝ)-1)*(2*(m : ℝ)-(t : ℝ)+1) -
      2*(2*(m : ℝ)+8*((t : ℝ)-1))) / (((t : ℝ)-1)*(t : ℝ)) =
      (2*(m : ℝ)-(t : ℝ)+1)/(t : ℝ) -
        4*(m : ℝ)/((t : ℝ)*((t : ℝ)-1)) - 16/(t : ℝ) := by
    field_simp [ne_of_gt htpos, ne_of_gt ht1pos]
    ring
  rwa [halg] at hq

theorem smoothing_ratio_lower (m t : ℕ) (hm : 50 ≤ m) (ht : 4 ≤ t)
    (htc : t-1 ≤ center (2*m)) :
    (2*(m : ℝ)-(t : ℝ)+1)/(t : ℝ) ≤
      ((sourceBlock m m).coeff t : ℝ)/((sourceBlock m m).coeff (t-1) : ℝ) := by
  have hposint := topBlock_pos m (t-1) hm htc
  have hpos : (0 : ℝ) < ((sourceBlock m m).coeff (t-1) : ℝ) := by exact_mod_cast hposint
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hint := block_lower m m (t-1)
  have ht1 : t-1+1 = t := by omega
  have hcast : (((t-1 : ℕ) : ℤ)) = (t : ℤ)-1 := by omega
  rw [ht1,hcast] at hint
  have hcast2 : (t : ℤ)-1+1 = (t : ℤ) := by ring
  rw [hcast2] at hint
  have hreal : (2*(m : ℝ)-((t : ℝ)-1))*((sourceBlock m m).coeff (t-1) : ℝ) ≤
      (t : ℝ)*((sourceBlock m m).coeff t : ℝ) := by
    exact_mod_cast hint
  apply ratio_lower_of_mul hpos htpos
  have hsame : 2*(m : ℝ)-(t : ℝ)+1 = 2*(m : ℝ)-((t : ℝ)-1) := by ring
  rw [hsame]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hreal

theorem smoothing_ratio_upper (m t : ℕ) (hm : 50 ≤ m) (ht : 4 ≤ t)
    (htc : t-1 ≤ center (2*m))
    (hpc : ∀ i : ℕ, 6 ≤ i → i ≤ m → PowerConcave (2*(i : ℤ)-1) (numB i)) :
    ((sourceBlock m m).coeff t : ℝ)/((sourceBlock m m).coeff (t-1) : ℝ) ≤
      (2*(m : ℝ)+(t : ℝ)-1)/(t : ℝ) := by
  have hposint := topBlock_pos m (t-1) hm htc
  have hpos : (0 : ℝ) < ((sourceBlock m m).coeff (t-1) : ℝ) := by exact_mod_cast hposint
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hgnum := source_growth_of_induction m hpc m (by omega) (by omega)
  have hgrowth := block_growth m m (by omega) le_rfl hgnum
  have hint := hgrowth (t-1)
  have ht1 : t-1+1 = t := by omega
  have hcast : (((t-1 : ℕ) : ℤ)) = (t : ℤ)-1 := by omega
  rw [ht1,hcast] at hint
  have hcast2 : (t : ℤ)-1+1 = (t : ℤ) := by ring
  rw [hcast2] at hint
  have hreal : (t : ℝ)*((sourceBlock m m).coeff t : ℝ) ≤
      (2*(m : ℝ)+((t : ℝ)-1))*((sourceBlock m m).coeff (t-1) : ℝ) := by
    exact_mod_cast hint
  apply ratio_upper_of_mul hpos htpos
  have hsame : 2*(m : ℝ)+(t : ℝ)-1 = 2*(m : ℝ)+((t : ℝ)-1) := by ring
  rw [hsame]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hreal

lemma lag_error_part (m t : ℝ) (ht : 512 ≤ t) (hm : 1024*t ≤ m) :
    4*m/(t*(t-1))+16/t ≤ 5*m/t^2 := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t-1 := by linarith
  have hmpos : 0 < m := by nlinarith
  have hinv : 1/(t-1) ≤ (512/511 : ℝ)/t := by
    rw [div_le_div_iff₀ ht1 ht0]
    norm_num
    nlinarith
  have hmnonneg : 0 ≤ 4*m/t := by positivity
  have h1 : 4*m/(t*(t-1)) ≤ (2048/511 : ℝ)*m/t^2 := by
    rw [← div_div]
    rw [show (2048/511 : ℝ)*m/t^2 = (4*m/t)*((512/511 : ℝ)/t) by ring]
    have hinv' : (t-1)⁻¹ ≤ (512/511 : ℝ)/t := by simpa [one_div] using hinv
    exact mul_le_mul_of_nonneg_left hinv' hmnonneg
  have h2 : 16/t ≤ (1/64 : ℝ)*m/t^2 := by
    rw [div_le_div_iff₀ ht0 (by positivity : 0 < t^2)]
    nlinarith
  have hsum := add_le_add h1 h2
  have hm2nonneg : 0 ≤ m/t^2 := by positivity
  have hcoeff : (2048/511 + 1/64 : ℝ) ≤ 5 := by norm_num
  have hle : (2048/511 + 1/64 : ℝ)*m/t^2 ≤ 5*m/t^2 := by
    have hh := mul_le_mul_of_nonneg_right hcoeff hm2nonneg
    simpa [mul_div_assoc] using hh
  have hrewrite : (2048/511 : ℝ)*m/t^2 + (1/64 : ℝ)*m/t^2 =
      (2048/511 + 1/64 : ℝ)*m/t^2 := by ring
  rw [hrewrite] at hsum
  exact hsum.trans hle

theorem ratio_error_of_intervals (m t a b : ℝ) (ht : 512 ≤ t) (hm : 1024*t ≤ m)
    (haL : (2*m-t+1)/t-4*m/(t*(t-1))-16/t ≤ a)
    (haU : a ≤ (2*m+2*t)/t)
    (hbL : (2*m-t+1)/t ≤ b)
    (hbU : b ≤ (2*m+t-1)/t) :
    |b-a| ≤ 3+5*m/t^2 := by
  have ht0 : 0 < t := by linarith
  have herr := lag_error_part m t ht hm
  have hupper : b-a ≤ 3+5*m/t^2 := by
    have h := sub_le_sub hbU haL
    have hid : (2*m+t-1)/t - ((2*m-t+1)/t-4*m/(t*(t-1))-16/t) =
        (2*t-2)/t + 4*m/(t*(t-1)) + 16/t := by ring
    have hsmall : (2*t-2)/t ≤ 2 := by
      rw [div_le_iff₀ ht0]
      nlinarith
    nlinarith
  have hlower : -(3+5*m/t^2) ≤ b-a := by
    have h := sub_le_sub haU hbL
    have hid : (2*m+2*t)/t - (2*m-t+1)/t = 3-1/t := by
      field_simp [ne_of_gt ht0]
      ring
    have htinv : 0 ≤ 1/t := div_nonneg zero_le_one ht0.le
    have hmpos : 0 < m := by nlinarith
    have herr0 : 0 ≤ 5*m/t^2 := by positivity
    nlinarith
  exact abs_le.mpr ⟨hlower,hupper⟩

theorem growing_ratio_error (m t : ℕ) (ht : 512 ≤ t) (hm : 1024*t ≤ m)
    (htc : t-1 ≤ center (2*m))
    (hpc : ∀ i : ℕ, 6 ≤ i → i ≤ m → PowerConcave (2*(i : ℤ)-1) (numB i)) :
    |(((sourceBlock m m).coeff t : ℝ)/((sourceBlock m m).coeff (t-1) : ℝ)) -
      ((lowerMass m t : ℝ)/(lowerMass m (t-1) : ℝ))| ≤
        3+5*(m : ℝ)/(t : ℝ)^2 := by
  have hm50 : 50 ≤ m := by omega
  have ht4 : 4 ≤ t := by omega
  have htR : (512 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hmR : 1024*(t : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have haL := geometric_ratio_lower m t hm50 ht4 htc hpc
  have haU := geometric_ratio_upper m t hm50 ht4 htc hpc
  have hbL := smoothing_ratio_lower m t hm50 ht4 htc
  have hbU := smoothing_ratio_upper m t hm50 ht4 htc hpc
  exact ratio_error_of_intervals (m : ℝ) (t : ℝ)
    ((lowerMass m t : ℝ)/(lowerMass m (t-1) : ℝ))
    (((sourceBlock m m).coeff t : ℝ)/((sourceBlock m m).coeff (t-1) : ℝ))
    htR hmR haL haU hbL hbU

lemma envelope_curvature (m k : ℝ) (hk : 512 ≤ k) (hm : 2*k^2 ≤ m) :
    m/(3*k^2) ≤ (2*m-k+1)/k - (2*m+k)/(k+1) := by
  have hk0 : 0 < k := by linarith
  have hk10 : 0 < k+1 := by positivity
  have hid : (2*m-k+1)/k - (2*m+k)/(k+1) = (2*m-2*k^2+1)/(k*(k+1)) := by
    field_simp [ne_of_gt hk0, ne_of_gt hk10]
    ring
  rw [hid]
  rw [div_le_div_iff₀ (by positivity : 0 < 3*k^2) (by positivity : 0 < k*(k+1))]
  have hmpos : 0 < m := by nlinarith [sq_nonneg k]
  have hmkpos : 0 ≤ m*k := mul_nonneg hmpos.le hk0.le
  have hs := mul_nonneg (sub_nonneg.mpr hm) (by positivity : 0 ≤ 2*k^2)
  have hs2 : 0 ≤ 2*m*k^2-4*k^4 := by nlinarith only [hs]
  nlinarith [sq_nonneg k, hs2, hmkpos]

theorem smoothing_ratio_curvature (m t : ℕ) (ht : 512 ≤ t) (hm : 2*t^2 ≤ m)
    (htc : t ≤ center (2*m))
    (hpc : ∀ i : ℕ, 6 ≤ i → i ≤ m → PowerConcave (2*(i : ℤ)-1) (numB i)) :
    (m : ℝ)/(3*(t : ℝ)^2) ≤
      (((sourceBlock m m).coeff t : ℝ)/((sourceBlock m m).coeff (t-1) : ℝ)) -
        (((sourceBlock m m).coeff (t+1) : ℝ)/((sourceBlock m m).coeff t : ℝ)) := by
  have ht5 : 5 ≤ t := by omega
  have htsq25 : 25 ≤ t^2 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ (5 : ℕ) by omega) ht5 2
    norm_num at hh
    exact hh
  have hm50 : 50 ≤ m := by omega
  have ht4 : 4 ≤ t := by omega
  have htR : (512 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hmR0 : (((2*t^2 : ℕ) : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmR : 2*(t : ℝ)^2 ≤ (m : ℝ) := by simpa using hmR0
  have hbl := smoothing_ratio_lower m t hm50 ht4 (by omega) 
  have hbu0 := smoothing_ratio_upper m (t+1) hm50 (by omega) (by simpa using htc) hpc
  have ht11 : t+1-1 = t := by omega
  rw [ht11] at hbu0
  push_cast at hbu0
  have hrendpoint : (2*(m : ℝ)+((t : ℝ)+1)-1)/((t : ℝ)+1) =
      (2*(m : ℝ)+(t : ℝ))/((t : ℝ)+1) := by ring
  rw [hrendpoint] at hbu0
  have henv := envelope_curvature (m : ℝ) (t : ℝ) htR hmR
  have hmid : (2*(m : ℝ)-(t : ℝ)+1)/(t : ℝ) -
      (2*(m : ℝ)+(t : ℝ))/((t : ℝ)+1) ≤
      (((sourceBlock m m).coeff t : ℝ)/((sourceBlock m m).coeff (t-1) : ℝ)) -
        (((sourceBlock m m).coeff (t+1) : ℝ)/((sourceBlock m m).coeff t : ℝ)) := by
    exact sub_le_sub hbl hbu0
  exact henv.trans hmid

lemma pc_ratio_normalized {a b c p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : c*(b+(p-1)*a) ≤ b*((p+1)*b-a)) :
    (c/b)*(b/a+(p-1)) ≤ (p+1)*(b/a)-1 := by
  have hd := div_le_div_of_nonneg_right h (mul_pos ha hb).le
  have hidl : c*(b+(p-1)*a)/(a*b) = (c/b)*(b/a+(p-1)) := by
    field_simp [ne_of_gt ha, ne_of_gt hb]
  have hidr : b*((p+1)*b-a)/(a*b) = (p+1)*(b/a)-1 := by
    field_simp [ne_of_gt ha, ne_of_gt hb]
  rwa [hidl,hidr] at hd

theorem smoothing_ratio_curvature_pc (m t : ℕ) (ht : 512 ≤ t) (hm : 2*t ≤ m)
    (htc : t ≤ center (2*m))
    (hpc : ∀ i : ℕ, 6 ≤ i → i ≤ m → PowerConcave (2*(i : ℤ)-1) (numB i)) :
    (m : ℝ)/(3*(t : ℝ)^2) ≤
      (((sourceBlock m m).coeff t : ℝ)/((sourceBlock m m).coeff (t-1) : ℝ)) -
        (((sourceBlock m m).coeff (t+1) : ℝ)/((sourceBlock m m).coeff t : ℝ)) := by
  have hm50 : 50 ≤ m := by omega
  have ht4 : 4 ≤ t := by omega
  have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 2 ≤ t)
  have hmR : 2*(t : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht0 : (0 : ℝ) < (t : ℝ) := by positivity
  have hbl := smoothing_ratio_lower m t hm50 ht4 (by omega)
  have hbu := smoothing_ratio_upper m t hm50 ht4 (by omega) hpc
  have hl : 2*(m : ℝ)-(t : ℝ)+1 ≤ (t : ℝ)*
      (((sourceBlock m m).coeff t : ℝ)/((sourceBlock m m).coeff (t-1) : ℝ)) := by
    have hh := (div_le_iff₀ ht0).mp hbl
    nlinarith only [hh]
  have hu : (t : ℝ)*
      (((sourceBlock m m).coeff t : ℝ)/((sourceBlock m m).coeff (t-1) : ℝ)) ≤
      2*(m : ℝ)+(t : ℝ)-1 := by
    have hh := (le_div_iff₀ ht0).mp hbu
    nlinarith only [hh]
  have hsmooth := Swarm.BBFM7DoublePC.smoothing_doublePC m (by omega) (hpc m (by omega) le_rfl)
  have hlocal := hsmooth (t : ℤ)
  have hz1 : (t : ℤ)-1 = (((t-1 : ℕ) : ℤ)) := by omega
  have hz2 : (t : ℤ)+1 = (((t+1 : ℕ) : ℤ)) := by omega
  rw [hz1,hz2,intCoeff_nat,intCoeff_nat,intCoeff_nat] at hlocal
  rw [Swarm.BBFM7DoublePCStructure.smoothing_eq_top_block] at hlocal
  have hconv := (powerConcaveAt_iff _ _ _ _).mp hlocal
  let aa : ℝ := ((sourceBlock m m).coeff (t-1) : ℝ)
  let bb : ℝ := ((sourceBlock m m).coeff t : ℝ)
  let cc : ℝ := ((sourceBlock m m).coeff (t+1) : ℝ)
  have hai : 0 < (sourceBlock m m).coeff (t-1) := topBlock_pos m (t-1) hm50 (by omega)
  have hbi : 0 < (sourceBlock m m).coeff t := topBlock_pos m t hm50 (by omega)
  have ha : 0 < aa := by dsimp [aa]; exact_mod_cast hai
  have hb : 0 < bb := by dsimp [bb]; exact_mod_cast hbi
  have hconvR0 : (((sourceBlock m m).coeff (t+1) : ℝ) *
      (((sourceBlock m m).coeff t : ℝ)+((2*(m : ℝ)-1)-1)*((sourceBlock m m).coeff (t-1) : ℝ))) ≤
      ((sourceBlock m m).coeff t : ℝ) *
      (((2*(m : ℝ)-1)+1)*((sourceBlock m m).coeff t : ℝ)-((sourceBlock m m).coeff (t-1) : ℝ)) := by
    exact_mod_cast hconv
  have hconvR : cc*(bb+((2*(m : ℝ)-1)-1)*aa) ≤
      bb*(((2*(m : ℝ)-1)+1)*bb-aa) := by
    exact hconvR0
  have hpcnorm0 := pc_ratio_normalized ha hb hconvR
  dsimp [aa,bb,cc] at hpcnorm0
  have hpcnorm : ((sourceBlock m m).coeff (t+1) : ℝ)/((sourceBlock m m).coeff t : ℝ) *
      (((sourceBlock m m).coeff t : ℝ)/((sourceBlock m m).coeff (t-1) : ℝ)+2*(m : ℝ)-2) ≤
      2*(m : ℝ)*(((sourceBlock m m).coeff t : ℝ)/((sourceBlock m m).coeff (t-1) : ℝ))-1 := by
    convert hpcnorm0 using 1 <;> ring
  exact Swarm.BBFM7.SlopeEnvelope.curvature_from_pc (m : ℝ) (t : ℝ)
    (((sourceBlock m m).coeff t : ℝ)/((sourceBlock m m).coeff (t-1) : ℝ))
    (((sourceBlock m m).coeff (t+1) : ℝ)/((sourceBlock m m).coeff t : ℝ))
    htR hmR hl hu hpcnorm

#print axioms geometric_ratio_upper
#print axioms geometric_ratio_lower
#print axioms smoothing_ratio_lower
#print axioms smoothing_ratio_upper
#print axioms growing_ratio_error
#print axioms smoothing_ratio_curvature
#print axioms smoothing_ratio_curvature_pc

end Swarm.BBFM7.RatioError
