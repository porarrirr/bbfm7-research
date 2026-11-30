import BBFM.Binary.GeometricLC
import BBFM.Binary.LogConcavity.UniformPowerPolynomial

open Polynomial Finset BinaryShape BinaryResearch

namespace Swarm.BBFM7.ReflectedSlope

/-- Adjacent-ratio cross inequalities, including zero extension. -/
def Cross (f : ℤ → ℤ) : Prop :=
  ∀ i j : ℤ, i ≤ j → f i * f (j+1) ≤ f (i+1) * f j

lemma cross_of_positive_interval (f : ℤ → ℤ) (d : ℕ)
    (hn : ∀ z, 0 ≤ f z)
    (hz : ∀ z, z < 0 ∨ (d : ℤ) < z → f z = 0)
    (hp : ∀ k : ℕ, k ≤ d → 0 < f k)
    (hlc : ∀ k : ℕ, 1 ≤ k →
      f ((k-1 : ℕ) : ℤ) * f ((k+1 : ℕ) : ℤ) ≤ f k ^ 2) :
    Cross f := by
  have ht := BinaryLC.TP2_of_positive_interval (fun z => (f z : ℝ)) d
    (fun z => by exact_mod_cast hn z)
    (fun z h => by rw [hz z h]; norm_num)
    (fun k h => by exact_mod_cast hp k h)
    (fun k h => by exact_mod_cast hlc k h)
  intro i j hij
  have h := ht 0 1 (i+1) (j+1) (by omega) (by omega)
  simp only [sub_zero, add_sub_cancel_right] at h
  have he : ((f i : ℤ) : ℝ) * (f (j+1) : ℝ) ≤
      (f (i+1) : ℝ) * (f j : ℝ) := by
    simpa only [mul_comm] using h
  exact_mod_cast he

def segment (f : ℤ → ℤ) (x : ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, f (x+i)

lemma segment_zero (f : ℤ → ℤ) (x : ℤ) : segment f x 0 = 0 := by
  simp [segment]

lemma segment_nonneg (f : ℤ → ℤ) (hn : ∀ z, 0 ≤ f z) (x : ℤ) (n : ℕ) :
    0 ≤ segment f x n := sum_nonneg (fun _i _ => hn _)

lemma segment_right (f : ℤ → ℤ) (x : ℤ) (n : ℕ) :
    segment f x (n+1) = segment f x n + f (x+n) := by
  exact sum_range_succ _ _

lemma segment_left (f : ℤ → ℤ) (x : ℤ) (n : ℕ) :
    segment f x (n+1) = f x + segment f (x+1) n := by
  unfold segment
  rw [sum_range_succ']
  simp only [Nat.cast_zero, add_zero, Nat.cast_succ]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  congr 1
  ring

lemma segment_append (f : ℤ → ℤ) (x : ℤ) (a b : ℕ) :
    segment f x (a+b) = segment f x a + segment f (x+a) b := by
  induction b with
  | zero => simp [segment]
  | succ b ih =>
    rw [show a+(b+1)=a+b+1 by omega, segment_right, ih, segment_right]
    push_cast
    ring

lemma segment_mono (f : ℤ → ℤ) (hn : ∀ z, 0 ≤ f z) (x : ℤ)
    (a b : ℕ) (hab : a ≤ b) : segment f x a ≤ segment f x b := by
  have h := segment_append f x a (b-a)
  rw [show a+(b-a)=b by omega] at h
  rw [h]
  exact le_add_of_nonneg_right (segment_nonneg f hn _ _)

/-- A one-step moving interval preserves LC; no symmetry is required. -/
theorem sliding_lc (f : ℤ → ℤ) (hc : Cross f) (x : ℤ) (n : ℕ) :
    segment f x n * segment f (x+2) n ≤ (segment f (x+1) n)^2 := by
  let A := segment f x n
  let B := segment f (x+1) n
  let C := segment f (x+2) n
  have hAB : A+f (x+n)=f x+B := by
    dsimp only [A,B]
    rw [← segment_right, segment_left]
  have hBC : B+f (x+n+1)=f (x+1)+C := by
    dsimp only [B,C]
    have h := (segment_right f (x+1) n).symm.trans (segment_left f (x+1) n)
    simpa only [show x+1+(n:ℤ)=x+n+1 by ring, show x+1+1=x+2 by ring] using h
  have hr : A*f (x+n+1) ≤ B*f (x+n) := by
    dsimp only [A,B,segment]
    rw [sum_mul,sum_mul]
    apply sum_le_sum
    intro i hi
    have h := hc (x+i) (x+n) (by have := mem_range.mp hi; omega)
    simpa only [show x+(i:ℤ)+1=x+1+i by ring] using h
  have hl : f x*B ≤ f (x+1)*A := by
    dsimp only [A,B,segment]
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have h := hc x (x+i) (by omega)
    simpa only [show x+(i:ℤ)+1=x+1+i by ring] using h
  have hid : A*C-B^2 =
      (A*f (x+n+1)-B*f (x+n))+(f x*B-f (x+1)*A) := by
    linear_combination B*hAB-A*hBC
  change A*C ≤ B^2
  linarith only [hid,hr,hl]

/-- A shrinking interval, deleting one point at each end per step,
also preserves LC. This is the part not supplied by ordinary convolution. -/
theorem shrinking_lc (f : ℤ → ℤ) (hn : ∀ z, 0 ≤ f z) (hc : Cross f)
    (x : ℤ) (n : ℕ) :
    segment f x (n+4) * segment f (x+2) n ≤
      (segment f (x+1) (n+2))^2 := by
  let A := segment f x (n+4)
  let B := segment f (x+1) (n+2)
  let C := segment f (x+2) n
  have hA : A=f x+B+f (x+n+3) := by
    dsimp only [A,B]
    rw [show n+4=(n+3)+1 by omega,segment_right,segment_left]
    push_cast
    ring
  have hB : B=f (x+1)+C+f (x+n+2) := by
    dsimp only [B,C]
    rw [show n+2=(n+1)+1 by omega,segment_right,segment_left]
    push_cast
    ring
  have hl0 : f x*C ≤ f (x+1)*segment f (x+1) n := by
    dsimp only [C,segment]
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have h := hc x (x+1+i) (by omega)
    simpa only [show x+1+(i:ℤ)+1=x+2+i by ring] using h
  have hl : f x*C ≤ f (x+1)*B :=
    hl0.trans (mul_le_mul_of_nonneg_left (segment_mono f hn _ n (n+2) (by omega)) (hn _))
  have hr0 : f (x+n+3)*C ≤ f (x+n+2)*segment f (x+3) n := by
    dsimp only [C,segment]
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have h := hc (x+2+i) (x+n+2) (by have := mem_range.mp hi; omega)
    simpa only [mul_comm, show x+(n:ℤ)+2+1=x+n+3 by ring,
      show x+2+(i:ℤ)+1=x+3+i by ring] using h
  have hBbound : segment f (x+3) n ≤ B := by
    dsimp only [B]
    rw [show n+2=(n+1)+1 by omega,segment_left,segment_left,
      show x+1+1=x+2 by ring,show x+2+1=x+3 by ring]
    linarith only [hn (x+1),hn (x+2)]
  have hr : f (x+n+3)*C ≤ f (x+n+2)*B :=
    hr0.trans (mul_le_mul_of_nonneg_left hBbound (hn _))
  have hid : A*C-B^2 =
      (f x*C-f (x+1)*B)+(f (x+n+3)*C-f (x+n+2)*B) := by
    linear_combination C*hA-B*hB
  change A*C ≤ B^2
  linarith only [hid,hl,hr]

/-- The width of the surviving interval after reflection cancellation. -/
def width (D : ℤ) (L : ℕ) (k : ℤ) : ℕ :=
  min L (D+L-1-2*k).toNat

def folded (f : ℤ → ℤ) (D : ℤ) (L : ℕ) (k : ℤ) : ℤ :=
  segment f (k-L+1) (width D L k)

lemma width_full (D : ℤ) (L : ℕ) (k : ℤ) (h : 2*k < D) :
    width D L k = L := by
  unfold width
  apply Nat.min_eq_left
  omega

lemma width_shrink (D : ℤ) (L : ℕ) (k : ℤ) (h : D ≤ 2*k) :
    width D L k = (D+L-1-2*k).toNat := by
  unfold width
  apply Nat.min_eq_right
  omega

/-- LC of the full clipped window, including the transition from translating
to shrinking and the zero tail. -/
theorem folded_lc (f : ℤ → ℤ) (hn : ∀ z, 0 ≤ f z) (hc : Cross f)
    (D : ℤ) (L : ℕ) (k : ℤ) :
    folded f D L (k-1)*folded f D L (k+1) ≤ (folded f D L k)^2 := by
  by_cases ht : D+L-1 ≤ 2*(k+1)
  · have hz : width D L (k+1)=0 := by
      unfold width
      have he : (D+(L:ℤ)-1-2*(k+1)).toNat=0 := by omega
      rw [he,Nat.min_zero]
    rw [show folded f D L (k+1)=0 by simp [folded,hz,segment],mul_zero]
    positivity
  · let x : ℤ := k-L
    have hx0 : k-1-L+1=x := by dsimp [x]; ring
    have hx1 : k-L+1=x+1 := by dsimp [x]
    have hx2 : k+1-L+1=x+2 := by dsimp [x]; ring
    unfold folded
    rw [hx0,hx1,hx2]
    by_cases hlo : 2*k < D
    · rw [width_full D L (k-1) (by omega),width_full D L k hlo]
      have hnxt : width D L (k+1) ≤ L := Nat.min_le_left _ _
      exact (mul_le_mul_of_nonneg_left (segment_mono f hn _ _ _ hnxt)
        (segment_nonneg f hn x L)).trans (sliding_lc f hc x L)
    · let t := (D+(L:ℤ)-1-2*(k+1)).toNat
      have ht0 : (t:ℤ)=D+L-1-2*(k+1) := by dsimp [t]; omega
      have hm : width D L k=t+2 := by
        rw [width_shrink D L k (by omega)]
        omega
      have hr : width D L (k+1)=t := width_shrink D L _ (by omega)
      have hl : width D L (k-1) ≤ t+4 := by
        have h := Nat.min_le_right L (D+(L:ℤ)-1-2*(k-1)).toNat
        change width D L (k-1) ≤ _ at h
        omega
      rw [hm,hr]
      exact (mul_le_mul_of_nonneg_right (segment_mono f hn _ _ _ hl)
        (segment_nonneg f hn _ _)).trans (shrinking_lc f hn hc x t)

lemma segment_reverse (f : ℤ → ℤ) (k : ℤ) (L : ℕ) :
    segment f (k-L+1) L = ∑ i ∈ range L, f (k-i) := by
  unfold segment
  rw [← sum_range_reflect (fun i : ℕ => f (k-i)) L]
  apply sum_congr rfl
  intro i hi
  congr 1
  have := mem_range.mp hi
  omega

lemma segment_reflect (f : ℤ → ℤ) (D k : ℤ) (L : ℕ) :
    segment (fun z => f (D-z)) (k-L+1) L = segment f (D-k) L := by
  rw [segment_reverse]
  unfold segment
  apply sum_congr rfl
  intro i hi
  congr 1
  ring

/-- Exact cancellation of the upper-half reflected negative slopes. -/
theorem folded_eq_signed (f : ℤ → ℤ) (D k : ℤ) (L : ℕ)
    (hz : ∀ z, D ≤ 2*z → f z=0) (hk : 2*k < D+L-1) :
    folded f D L k = segment (fun z => f z-f (D-z)) (k-L+1) L := by
  have he : segment (fun z => f z-f (D-z)) (k-L+1) L =
      segment f (k-L+1) L-segment f (D-k) L := by
    have hsub : segment (fun z => f z-f (D-z)) (k-L+1) L =
        segment f (k-L+1) L-segment (fun z => f (D-z)) (k-L+1) L := by
      simp only [segment,sum_sub_distrib]
    rw [hsub,segment_reflect]
  rw [he]
  by_cases hlo : 2*k < D
  · have hzero : segment f (D-k) L=0 := by
      apply sum_eq_zero
      intro i hi
      exact hz _ (by omega)
    simp only [folded,width_full D L k hlo,hzero,sub_zero]
  · let x : ℤ := k-L+1
    let y : ℤ := D-k
    let h : ℕ := (y-x).toNat
    have hh : (h:ℤ)=y-x := by dsimp [h,x,y]; omega
    have hhL : h≤L := by dsimp [x,y] at hh; omega
    have hxy : x+h=y := by omega
    have hxL : y+((L-h:ℕ):ℤ)=k+1 := by dsimp [x,y] at hh ⊢; omega
    have hw : width D L k=h := by
      rw [width_shrink D L k (by omega)]
      dsimp [h,x,y]
      congr 1
      ring
    have hfirst : segment f x L=segment f x h+segment f y (L-h) := by
      have hs := segment_append f x h (L-h)
      rw [show h+(L-h)=L by omega,hxy] at hs
      exact hs
    have htail : segment f (y+((L-h:ℕ):ℤ)) h=0 := by
      rw [hxL]
      apply sum_eq_zero
      intro i hi
      exact hz _ (by omega)
    have hsecond : segment f y L=segment f y (L-h) := by
      have hs := segment_append f y (L-h) h
      rw [Nat.sub_add_cancel hhL,htail,add_zero] at hs
      exact hs
    change segment f x (width D L k)=segment f x L-segment f y L
    rw [hw,hfirst,hsecond]
    ring

/-- Zero-truncated lower half of the antisymmetric first-difference sequence. -/
def lowerSlope (P : ℤ[X]) (d : ℕ) (z : ℤ) : ℤ :=
  if 2*z < (d:ℤ)+1 then firstDifference P z else 0

lemma lowerSlope_nonneg (P : ℤ[X]) (d : ℕ) (hP : HasShape P d) (z : ℤ) :
    0 ≤ lowerSlope P d z := by
  unfold lowerSlope
  split_ifs with h
  · have hm := intCoeff_mono P d hP (z-1) (by omega)
    rw [show z-1+1=z by ring] at hm
    exact sub_nonneg.mpr hm
  · exact le_rfl

lemma slope_signed (P : ℤ[X]) (d : ℕ) (hP : HasShape P d) (z : ℤ) :
    firstDifference P z=lowerSlope P d z-lowerSlope P d ((d:ℤ)+1-z) := by
  have hr := firstDifference_reflect P d hP z
  rw [show (d:ℤ)-z+1=(d:ℤ)+1-z by ring] at hr
  unfold lowerSlope
  by_cases h : 2*z<(d:ℤ)+1
  · rw [ite_eq_left h,ite_eq_right (by omega : ¬2*((d:ℤ)+1-z)<(d:ℤ)+1),sub_zero]
  · rw [ite_eq_right h]
    by_cases he : 2*z=(d:ℤ)+1
    · rw [ite_eq_right (by omega : ¬2*((d:ℤ)+1-z)<(d:ℤ)+1),sub_zero]
      rw [show (d:ℤ)+1-z=z by omega] at hr
      omega
    · rw [ite_eq_left (by omega : 2*((d:ℤ)+1-z)<(d:ℤ)+1),hr]
      ring

lemma uniform_slope_segment (P : ℤ[X]) (L : ℕ) (k : ℤ) :
    firstDifference (uniform L*P) k=segment (firstDifference P) (k-L+1) L := by
  rw [segment_reverse]
  unfold firstDifference
  rw [mul_comm (uniform L) P,BinaryUniformPower.intCoeff_mul_uniform,
    BinaryUniformPower.intCoeff_mul_uniform,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [show k-1-(i:ℤ)=k-i-1 by ring]

theorem uniform_lowerSlope_eq_folded (P : ℤ[X]) (d L : ℕ) (hL : 1≤L)
    (hP : HasShape P d) (k : ℤ) :
    lowerSlope (uniform L*P) (d+L-1) k=folded (lowerSlope P d) ((d:ℤ)+1) L k := by
  have hd : ((d+L-1:ℕ):ℤ)+1=(d:ℤ)+L := by omega
  by_cases hk : 2*k<(d:ℤ)+L
  · have hz : ∀ z : ℤ, (d:ℤ)+1 ≤ 2*z → lowerSlope P d z=0 := by
      intro z hz
      exact ite_eq_right (by omega)
    rw [lowerSlope,ite_eq_left (by omega),uniform_slope_segment]
    rw [folded_eq_signed (lowerSlope P d) ((d:ℤ)+1) k L hz (by omega)]
    unfold segment
    apply sum_congr rfl
    intro i hi
    exact slope_signed P d hP _
  · rw [lowerSlope,ite_eq_right (by omega)]
    symm
    have hw : width ((d:ℤ)+1) L k=0 := by
      unfold width
      have h : ((d:ℤ)+1+L-1-2*k).toNat=0 := by omega
      rw [h,Nat.min_zero]
    simp [folded,hw,segment]

/-- Uniform convolution preserves log-concavity of the *lower slopes* of
a symmetric unimodal input with the ratio-cross property. In particular,
central reflection introduces no extra LC hypothesis. -/
theorem uniform_lowerSlope_lc (P : ℤ[X]) (d L : ℕ) (hL : 1≤L)
    (hP : HasShape P d) (hc : Cross (lowerSlope P d)) (k : ℤ) :
    lowerSlope (uniform L*P) (d+L-1) (k-1) *
      lowerSlope (uniform L*P) (d+L-1) (k+1) ≤
        (lowerSlope (uniform L*P) (d+L-1) k)^2 := by
  rw [uniform_lowerSlope_eq_folded P d L hL hP,
    uniform_lowerSlope_eq_folded P d L hL hP,
    uniform_lowerSlope_eq_folded P d L hL hP]
  exact folded_lc _ (lowerSlope_nonneg P d hP) hc _ _ _

lemma geometric_slope_below (m : ℕ) (z : ℤ) (hz : z<center (2*m)) :
    firstDifference (jump m*numB (2*m)) z =
      firstDifference (uniform (2*jumpLength m)*residual (2*m)) z := by
  have hzero (j : ℤ) (hj : j<center (2*m)) :
      intCoeff (geometricCorrection m) j=0 := by
    by_cases h : 0≤j
    · rw [intCoeff,ite_eq_left h]
      exact geometricCorrection_coeff_low m _ (by omega)
    · exact ite_eq_right h
  rw [geometric_source_decomposition]
  unfold firstDifference
  change intCoeff (uniform (2*jumpLength m)*residual (2*m)+geometricCorrection m) z -
    intCoeff (uniform (2*jumpLength m)*residual (2*m)+geometricCorrection m) (z-1) =
      intCoeff (uniform (2*jumpLength m)*residual (2*m)) z -
        intCoeff (uniform (2*jumpLength m)*residual (2*m)) (z-1)
  rw [intCoeff_add,intCoeff_add,hzero z hz,hzero (z-1) (by omega)]
  ring

/-- Exact source geometric summand: the lower-slope LC obligation below
the signed central correction follows from the previous residual slopes. -/
theorem geometric_slope_lc_below (m : ℕ) (hm : 49≤m)
    (hc : Cross (lowerSlope (residual (2*m)) (2*center (2*m)-1)))
    (k : ℤ) (hk : k+1<center (2*m)) :
    firstDifference (jump m*numB (2*m)) (k-1) *
      firstDifference (jump m*numB (2*m)) (k+1) ≤
        (firstDifference (jump m*numB (2*m)) k)^2 := by
  have hshape := (strong_even m (by omega)).residualShape
  have hq := jumpLength_two_le m
  have hcenter := center_window (2*m) (by omega)
  have h := uniform_lowerSlope_lc (residual (2*m)) (2*center (2*m)-1)
    (2*jumpLength m) (by omega) hshape hc k
  unfold lowerSlope at h
  rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega)] at h
  rw [geometric_slope_below m (k-1) (by omega),
    geometric_slope_below m (k+1) hk,geometric_slope_below m k (by omega)]
  exact h

end Swarm.BBFM7.ReflectedSlope
