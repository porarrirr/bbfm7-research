import BBFM.Binary.Results

namespace Swarm.BBFM7.SlopeEdgeBudget

/-- Error in the two adjacent ratios, with the small-index singularity
removed by retaining the factors t(t+1). -/
theorem weighted_error (M t a b : ℝ) (hM : 0 ≤ M) (ht : 1 ≤ t)
    (haL : M-t-1 ≤ (t+1)*a) (haU : t*a ≤ M+2*t)
    (hbL : M-t+1 ≤ t*b) (hbU : t*b ≤ M+t-1) :
    |t*(t+1)*(b-a)| ≤ M+3*t*(t+1) := by
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 0 ≤ t+1 := by linarith
  apply abs_le.mpr
  constructor
  · have h1 := mul_le_mul_of_nonneg_left haU ht1
    have h2 := mul_le_mul_of_nonneg_left hbL ht1
    nlinarith only [h1,h2,hM,ht1]
  · have h1 := mul_le_mul_of_nonneg_left hbU ht1
    have h2 := mul_le_mul_of_nonneg_left haL ht0
    nlinarith only [h1,h2,ht0,sq_nonneg t]

theorem curvature_weighted (M k b b' : ℝ) (hk : 1 ≤ k)
    (hM : 128*(k+2) ≤ M)
    (hbL : M-k+1 ≤ k*b) (hbU : k*b ≤ M+k-1)
    (hpc : b'*(b+M-2) ≤ M*b-1) :
    (15/16:ℝ)*M ≤ k*(k+1)*(b-b') := by
  have hk0 : 0 < k := by linarith
  have hM0 : 0 < M := by linarith
  have hb1 : (63/64:ℝ)*M ≤ k*(b-1) := by linarith
  have hbpos : 0 < b-1 := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos hk0.le h
    linarith
  have hfac : 0 < b+M-2 := by linarith
  have hcurv : (b-1)^2 ≤ (b-b')*(b+M-2) := by nlinarith only [hpc]
  have hdiff : 0 ≤ b-b' := by
    by_contra! h
    have hn := mul_neg_of_neg_of_pos h hfac
    nlinarith only [hcurv,hn,sq_nonneg (b-1)]
  have hmax : k*(b+M-2) ≤ M*(k+1) := by nlinarith only [hbU,hk]
  have hsq : ((63/64:ℝ)*M)^2 ≤ (k*(b-1))^2 := by
    exact pow_le_pow_left₀ (by positivity) hb1 2
  have hc1 := mul_le_mul_of_nonneg_left hcurv (sq_nonneg k)
  have hc2 := mul_le_mul_of_nonneg_left hmax (mul_nonneg hk0.le hdiff)
  have hmain : M*((15/16:ℝ)*M) ≤ M*(k*(k+1)*(b-b')) := by
    nlinarith only [hsq,hc1,hc2,sq_nonneg M]
  exact (mul_le_mul_iff_right₀ hM0).mp hmain

/-- Absolute mixed error consumes less than four fifths of the
available product of weighted ratio and curvature lower bounds. -/
theorem edge_budget (M k : ℝ) (hk : 1 ≤ k)
    (hM : 128*(k+2) ≤ M) (hcube : 512*(k+2)^3 ≤ M^2) :
    2*(M+3*k*(k+1))*(M+3*(k+1)*(k+2)) ≤ (4/5:ℝ)*M^2*(k+2) := by
  have hM0 : 0 ≤ M := by linarith
  have hk0 : 0 ≤ k+2 := by linarith
  have h1 := mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ k+2 by linarith) (sq_nonneg M)
  have h2a := mul_le_mul_of_nonneg_right hM hk0
  have h2b : (k+1)^2 ≤ (k+2)^2 := by nlinarith only [hk]
  have h2p : 128*(k+1)^2 ≤ M*(k+2) := by nlinarith only [h2a,h2b]
  have h2 : 128*M*(k+1)^2 ≤ M^2*(k+2) := by
    nlinarith only [mul_le_mul_of_nonneg_left h2p hM0]
  have h3a : k*(k+1)^2 ≤ (k+2)^3 := by
    have hh := mul_le_mul (show k ≤ k+2 by linarith) h2b (sq_nonneg (k+1)) hk0
    nlinarith only [hh]
  have h3p : 512*k*(k+1)^2 ≤ M^2 := by nlinarith only [h3a,hcube]
  have h3 : 512*k*(k+1)^2*(k+2) ≤ M^2*(k+2) := by
    nlinarith only [mul_le_mul_of_nonneg_right h3p hk0]
  nlinarith only [h1,h2,h3,mul_nonneg (sq_nonneg M) hk0]

/-- Sufficient edge-region slope proximity for every fixed positive
index as M tends to infinity. The hypotheses are the four one-step
ratio envelopes at k and k+1, and smoothing PC(M-1) at k.
The result itself is exactly the terminal normalized slope inequality. -/
theorem slope_region (M k a a' b b' : ℝ)
    (hk : 1 ≤ k) (hM : 128*(k+2) ≤ M)
    (hcube : 512*(k+2)^3 ≤ M^2)
    (haL : M-k-1 ≤ (k+1)*a) (haU : k*a ≤ M+2*k)
    (hbL : M-k+1 ≤ k*b) (hbU : k*b ≤ M+k-1)
    (haL' : M-(k+1)-1 ≤ ((k+1)+1)*a')
    (haU' : (k+1)*a' ≤ M+2*(k+1))
    (hbL' : M-(k+1)+1 ≤ (k+1)*b')
    (hbU' : (k+1)*b' ≤ M+(k+1)-1)
    (hpc : b'*(b+M-2) ≤ M*b-1) :
    2*(b-a)*(b'-a') ≤ a*(b-b') := by
  have hM0 : 0 ≤ M := by linarith
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k+1 := by linarith
  have hk2 : 0 < k+2 := by linarith
  let E := k*(k+1)*(b-a)
  let F := (k+1)*(k+2)*(b'-a')
  let U := M+3*k*(k+1)
  let V := M+3*(k+1)*(k+2)
  have hE : |E| ≤ U := weighted_error M k a b hM0 hk haL haU hbL hbU
  have hF : |F| ≤ V := by
    have hw := weighted_error M (k+1) a' b' hM0 (by linarith) haL' haU' hbL' hbU'
    have hkv : V = M+3*(k+1)*((k+1)+1) := by dsimp [V]; ring
    rw [hkv]
    have hf : F = (k+1)*((k+1)+1)*(b'-a') := by dsimp [F]; ring
    rw [hf]
    exact hw
  have hprod : E*F ≤ U*V := by
    calc
      _ ≤ |E*F| := le_abs_self _
      _ = |E| * |F| := abs_mul _ _
      _ ≤ U*V := mul_le_mul hE hF (abs_nonneg _) (by dsimp [U]; positivity)
  have hlo : (15/16:ℝ)*M ≤ a*(k+1) := by nlinarith only [haL,hM,hk]
  have hcurv := curvature_weighted M k b b' hk hM hbL hbU hpc
  have hlo0 : 0 ≤ a*(k+1) := (by positivity : 0 ≤ (15/16:ℝ)*M).trans hlo
  have hh := mul_le_mul hlo hcurv (by positivity : 0 ≤ (15/16:ℝ)*M) hlo0
  have hlower := mul_le_mul_of_nonneg_right hh hk2.le
  have hbudget := edge_budget M k hk hM hcube
  have hbig : 2*E*F ≤ (a*(k+1))*(k*(k+1)*(b-b'))*(k+2) := by
    dsimp [U,V] at hprod
    nlinarith only [hprod,hbudget,hlower,mul_nonneg (sq_nonneg M) hk2.le]
  apply (mul_le_mul_iff_left₀ (show 0 < k*(k+1)^2*(k+2) by positivity)).mp
  nlinarith only [hbig]

end Swarm.BBFM7.SlopeEdgeBudget

#print axioms Swarm.BBFM7.SlopeEdgeBudget.slope_region
