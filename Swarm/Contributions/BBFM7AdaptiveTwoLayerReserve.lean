import Swarm.Contributions.BBFM7AdaptiveTwoLayerReserveData
import Swarm.Contributions.BBFM7TwoLayerPolarDamping

namespace Swarm.BBFM7.AdaptiveTwoLayerReserve
open BellmanExactBreakpoints PolarDyadicBudget Finset
open SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
noncomputable section

/-- Direct floor-aware continuous transport of the exact #508 reserve.
No independent lag, count upper cutoff, or variance premise. -/
theorem reserve_lower (m : ℕ) (l z Z : ℝ) (hm : 2048≤m)
    (hl : 0≤l) (hlz : l≤z) (hzZ : z≤Z) :
    ((m:ℝ)*z)*((191/192:ℝ)/(1+Z)^2+
      (11/3:ℝ)*(1-2/2048)*l^3/(1+Z^4)^2) ≤
        TwoLayerPolarDamping.reserveCoeff m z := by
  have hz : 0≤z := hl.trans hlz
  have hZ : 0≤Z := hz.trans hzZ
  have hmR : (2048:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hfloorN : m ≤ 2*(m/2)+1 := by omega
  have hfloorR : (m:ℝ) ≤ 2*((m/2:ℕ):ℝ)+1 := by exact_mod_cast hfloorN
  have hfloor : (m:ℝ)*(1-(2:ℝ)/2048)/2 ≤ ((m/2:ℕ):ℝ) := by
    linarith only [hfloorR,hmR]
  have hdroot : (1+z)^2 ≤ (1+Z)^2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add_left hzZ 1) 2
  have hroot : z*(1/(1+Z)^2) ≤ TwoLayerPolarDamping.v z := by
    rw [TwoLayerPolarDamping.v_eq z hz]
    simpa only [mul_one_div] using
      (div_le_div_of_nonneg_left hz (by positivity : 0<(1+z)^2) hdroot)
  have hpow : z^4≤Z^4 := pow_le_pow_left₀ hz hzZ 4
  have hden : (1+z^4)^2≤(1+Z^4)^2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add_left hpow 1) 2
  have hL : l^3≤z^3 := pow_le_pow_left₀ hl hlz 3
  have hchild : z*(l^3/(1+Z^4)^2) ≤ TwoLayerPolarDamping.v ((z^2)^2) := by
    rw [show (z^2)^2=z^4 by ring,TwoLayerPolarDamping.v_eq _ (pow_nonneg hz 4)]
    calc
      _ = z*l^3/(1+Z^4)^2 := by ring
      _ ≤ z*z^3/(1+Z^4)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL hz) (by positivity)
      _ = z^4/(1+Z^4)^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hz 4) (by positivity) hden
  have hroot' := mul_le_mul_of_nonneg_left hroot
    (show 0≤(191/192:ℝ)*(m:ℝ) by positivity)
  have hchild' := mul_le_mul hfloor hchild
    (show 0≤z*(l^3/(1+Z^4)^2) by positivity) (Nat.cast_nonneg _)
  have hchild'' := mul_le_mul_of_nonneg_left hchild'
    (show (0:ℝ)≤22/3 by norm_num)
  calc
    _ = (191/192:ℝ)*(m:ℝ)*(z*(1/(1+Z)^2))+
        (22/3:ℝ)*(((m:ℝ)*(1-(2:ℝ)/2048)/2)*(z*(l^3/(1+Z^4)^2))) := by ring
    _ ≤ (191/192:ℝ)*(m:ℝ)*TwoLayerPolarDamping.v z+
        (22/3:ℝ)*(((m/2:ℕ):ℝ)*TwoLayerPolarDamping.v ((z^2)^2)) :=
      add_le_add hroot' hchild''
    _ = _ := by unfold TwoLayerPolarDamping.reserveCoeff; ring

private theorem high_guard_real (j i : ℕ) (hj : j<10) (hi : i<6) :
    highRatio ((left j:ℝ)/288) ((right j:ℝ)/288) (W i) ≤
      (upperNum j i:ℝ)/1000000 := by
  have h := high_guard j i hj hi
  have h' : (((highQ j)^(W i-1)/(1+(lowQ j)^(W i))^2:ℚ):ℝ) ≤
      (((upperNum j i:ℚ)/1000000:ℚ):ℝ) := by exact_mod_cast h
  unfold lowQ highQ at h'
  push_cast at h'
  exact h'

private theorem rounded_variance_guard (j : ℕ) (hj : j<10) :
    (∑ i ∈ range 6, 2*(W i:ℝ)*
      highRatio ((left j:ℝ)/288) ((right j:ℝ)/288) (W i))+
      1/10^12 ≤ (varianceNum j:ℝ)/1000000 := by
  have hsum : (∑ i ∈ range 6, 2*(W i:ℝ)*
      highRatio ((left j:ℝ)/288) ((right j:ℝ)/288) (W i)) ≤
      ∑ i ∈ range 6, 2*(W i:ℝ)*((upperNum j i:ℝ)/1000000) := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (high_guard_real j i hj (Finset.mem_range.mp hi))
      (by positivity)
  have hn := sum_guard j hj
  have hn' : (((∑ i ∈ range 6, 2*W i*upperNum j i)+1:ℕ):ℝ) ≤
      (varianceNum j:ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have he : (∑ i ∈ range 6, 2*(W i:ℝ)*((upperNum j i:ℝ)/1000000)) =
      (∑ i ∈ range 6, 2*(W i:ℝ)*(upperNum j i:ℝ))/1000000 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _ ≤ (∑ i ∈ range 6, 2*(W i:ℝ)*((upperNum j i:ℝ)/1000000))+1/10^12 :=
      add_le_add_right hsum _
    _ = (∑ i ∈ range 6, 2*(W i:ℝ)*(upperNum j i:ℝ))/1000000+1/10^12 := by rw [he]
    _ ≤ (∑ i ∈ range 6, 2*(W i:ℝ)*(upperNum j i:ℝ))/1000000+1/1000000 :=
      add_le_add_left (by norm_num) _
    _ = ((∑ i ∈ range 6, 2*(W i:ℝ)*(upperNum j i:ℝ))+1)/1000000 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hn' (by norm_num)

theorem actual_same_cell_variance_upper (j d m : ℕ) (z : ℝ)
    (hj : j<10) (hd : 6≤d) (hz : 0≤z) (hz1 : z≤1/3)
    (hl : (left j:ℝ)/288≤z) (hZ : z≤(right j:ℝ)/288) :
    refVariance d m z ≤ ((m:ℝ)*z)*((varianceNum j:ℝ)/1000000) := by
  have h := PolarDyadicBudget.refVariance_upper d m z ((right j:ℝ)/288)
    ((left j:ℝ)/288) hd hz hz1 (by positivity) hl hZ
  exact h.trans (mul_le_mul_of_nonneg_left (rounded_variance_guard j hj) (by positivity))

/-- The literal actual reference variance and the #508 reserve on the
very same physical cell used by #511. This is the required d*V≤R2
coefficient inequality, without a supplied variance bound. -/
theorem actual_same_cell_damping (j d m : ℕ) (z : ℝ)
    (hj : j<10) (hd : 6≤d) (hm : 2048≤m) (hz : 0≤z) (hz1 : z≤1/3)
    (hl : (left j:ℝ)/288≤z) (hZ : z≤(right j:ℝ)/288) :
    ((dampingNum j:ℝ)/1000000)*refVariance d m z ≤
      TwoLayerPolarDamping.reserveCoeff m z := by
  have hV := actual_same_cell_variance_upper j d m z hj hd hz hz1 hl hZ
  have hQ := rate_guard j hj
  have hR : ((((dampingNum j:ℚ)/1000000)*((varianceNum j:ℚ)/1000000):ℚ):ℝ) ≤
      (exactReserveQ j:ℝ) := by exact_mod_cast hQ
  unfold exactReserveQ lowQ highQ at hR
  push_cast at hR
  calc
    _ ≤ ((dampingNum j:ℝ)/1000000)*(((m:ℝ)*z)*((varianceNum j:ℝ)/1000000)) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    _ = ((m:ℝ)*z)*(((dampingNum j:ℝ)/1000000)*((varianceNum j:ℝ)/1000000)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hR (by positivity)).trans
      (reserve_lower m ((left j:ℝ)/288) z ((right j:ℝ)/288) hm (by positivity) hl hZ)

end
end Swarm.BBFM7.AdaptiveTwoLayerReserve

#print axioms Swarm.BBFM7.AdaptiveTwoLayerReserve.actual_same_cell_variance_upper
#print axioms Swarm.BBFM7.AdaptiveTwoLayerReserve.actual_same_cell_damping
