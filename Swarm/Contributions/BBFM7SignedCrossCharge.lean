import BBFM.Binary.PowerConcavity

/-! Tail bounds and cross-reflection charges for finite power-concave sequences.
The anti-diagonal hypothesis in the final theorem is explicit; no source-specific
closure or solution of the conjecture is asserted. -/

open BinaryResearch

namespace Swarm.BBFM7.SignedCrossCharge

theorem tail_ratio_step (p r a b c : ℤ)
    (hp : 1 ≤ p) (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 < b)
    (hpc : PowerConcaveAt p a b c)
    (hnext : (r-1)*b ≤ (p+r-1)*c) :
    r*a ≤ (p+r)*b := by
  have hL : 0 ≤ b+(p-1)*a := add_nonneg hb.le (mul_nonneg (by omega) ha)
  have h1 := mul_le_mul_of_nonneg_right hnext hL
  have h2 := mul_le_mul_of_nonneg_left ((powerConcaveAt_iff p a b c).mp hpc)
      (show 0 ≤ p+r-1 by omega)
  have h3 : (p*b)*(r*a) ≤ (p*b)*((p+r)*b) := by
    nlinarith only [h1,h2]
  exact le_of_mul_le_mul_left h3 (mul_pos (show 0 < p by omega) hb)

theorem tail_ratio (p : ℤ) (N : ℕ) (f : ℕ → ℤ) (hp : 1 ≤ p)
    (hpos : ∀ i ≤ N, 0 < f i) (hz : f (N+1)=0)
    (hpc : ∀ i < N, PowerConcaveAt p (f i) (f (i+1)) (f (i+2)))
    (i : ℕ) (hi : i ≤ N) :
    ((N-i:ℕ):ℤ)*f i ≤ (p+((N-i:ℕ):ℤ))*f (i+1) := by
  have haux : ∀ r : ℕ, r ≤ N → (r:ℤ)*f (N-r) ≤ (p+(r:ℤ))*f (N-r+1) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp [hz]
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have he : N - (r+1)+1 = N-r := by omega
      have he2 : N-(r+1)+2 = N-r+1 := by omega
      apply tail_ratio_step p ((r+1:ℕ):ℤ) _ _ _ hp (by omega)
      · exact (hpos _ (by omega)).le
      · exact hpos _ (by omega)
      · exact hpc _ (by omega)
      · rw [show ((r+1:ℕ):ℤ)-1=(r:ℤ) by omega,
          show p+((r+1:ℕ):ℤ)-1=p+(r:ℤ) by omega, he, he2]
        exact hprev
  have h := haux (N-i) (by omega)
  rw [show N-(N-i)=i by omega] at h
  exact h

def crossDefect (p M a b u v : ℤ) : ℤ :=
  p*(a*u-b*v)-M*(b-a)*(v-u)

/-- Two descending pairs can pay the entire distance charge from their
individual finite-tail bounds. -/
theorem descending_cross (p M r s a b u v : ℤ)
    (hp : 1 ≤ p) (hM : M ≤ r+s+1) (hab : b ≤ a) (huv : v ≤ u)
    (ha : r*a ≤ (p+r)*b) (hu : s*u ≤ (p+s)*v) :
    0 ≤ crossDefect p M a b u v := by
  have h1 : (p+r)*(a-b) ≤ p*a := by nlinarith only [ha]
  have h2 : (p+s)*(u-v) ≤ p*u := by nlinarith only [hu]
  have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr huv)
  have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hab)
  have h5 := mul_nonneg (show 0 ≤ p+r+s-M by omega)
    (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr huv))
  unfold crossDefect
  nlinarith only [h3,h4,h5]

theorem cross_nonneg_of_product (p M r s a b u v : ℤ)
    (hp : 1 ≤ p) (hM0 : 0 ≤ M) (hM : M ≤ r+s+1)
    (ha0 : 0 < a) (hu0 : 0 < u) (hprod : b*v ≤ a*u)
    (htailA : r*a ≤ (p+r)*b) (htailU : s*u ≤ (p+s)*v) :
    0 ≤ crossDefect p M a b u v := by
  by_cases hsgn : (b-a)*(v-u) ≤ 0
  · have h1 := mul_nonneg (show 0 ≤ p by omega) (sub_nonneg.mpr hprod)
    have h2 := mul_nonpos_of_nonneg_of_nonpos hM0 hsgn
    unfold crossDefect
    nlinarith only [h1,h2]
  · by_cases hab : b ≤ a
    · have huv : v ≤ u := by
        by_contra! hv
        exact hsgn (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr hab) (sub_nonneg.mpr hv.le))
      exact descending_cross p M r s a b u v hp hM hab huv htailA htailU
    · have hb : a < b := lt_of_not_ge hab
      have hv : u < v := by
        by_contra! hv
        exact hsgn (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr hb.le) (sub_nonpos.mpr hv))
      have hbad : a*u < b*v := calc
        a*u < b*u := mul_lt_mul_of_pos_right hb hu0
        _ < b*v := mul_lt_mul_of_pos_left hv (lt_trans ha0 hb)
      exact False.elim ((not_lt_of_ge hprod) hbad)

/-- The adjacent pair crossing an odd reflection centre has a different
formula. Its charge is paid without any anti-diagonal assumption. -/
theorem central_bridge_nonneg (p r a b F : ℤ)
    (hp : 1 ≤ p) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : 0 ≤ F)
    (htail : r*a ≤ (p+r)*b) :
    0 ≤ p*(a+b)*F+2*r*(b-a)*F := by
  have h : 0 ≤ p*(a+b)+2*r*(b-a) := by
    by_cases hab : b ≤ a
    · have h1 := mul_nonneg (show 0 ≤ p by omega) (sub_nonneg.mpr hab)
      nlinarith only [htail,h1]
    · have h1 := mul_nonneg (show 0 ≤ p by omega) (add_nonneg ha hb)
      have h2 := mul_nonneg hr (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hab)))
      nlinarith only [h1,h2]
  have hh := mul_nonneg h hF
  nlinarith only [hh]

theorem ratio_product_transfer (a b c d A B C D : ℤ)
    (ha : 0 < a) (hA : 0 < A) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h1 : d*a ≤ b*c) (h2 : D*A ≤ B*C) (h3 : b*B ≤ a*A) :
    d*D ≤ c*C := by
  have h := mul_le_mul h1 h2 (mul_nonneg hD hA.le) (mul_nonneg hb hc)
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hc hC)
  have h5 : (d*D)*(a*A) ≤ (c*C)*(a*A) := by nlinarith only [h,h4]
  exact le_of_mul_le_mul_right h5 (mul_pos ha hA)

/-- Monotone adjacent ratios propagate one anti-diagonal to the entire
upper triangle. The support includes one nonnegative terminal sentinel. -/
theorem ratio_product_antidiagonal (f : ℕ → ℤ) (N L : ℕ)
    (hpos : ∀ i ≤ N, 0 < f i) (hn : ∀ i ≤ N+1, 0 ≤ f i)
    (hc : ∀ i j, i ≤ j → j ≤ N → f (j+1)*f i ≤ f (i+1)*f j)
    (hanti : ∀ i j, i ≤ N → j ≤ N → i+j=L → f (i+1)*f (j+1) ≤ f i*f j)
    (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) (hij : L ≤ i+j) :
    f (i+1)*f (j+1) ≤ f i*f j := by
  let a := min i L
  let b := L-a
  have hai : a ≤ i := min_le_left _ _
  have haL : a ≤ L := min_le_right _ _
  have hbj : b ≤ j := by
    dsimp [a,b]
    by_cases h : i ≤ L
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right (by omega : L ≤ i)]
      omega
  have hab : a+b=L := by
    dsimp [b]
    omega
  exact ratio_product_transfer (f a) (f (a+1)) (f i) (f (i+1))
    (f b) (f (b+1)) (f j) (f (j+1))
    (hpos _ (by omega)) (hpos _ (by omega)) (hn _ (by omega))
    (hn _ (by omega)) (hn _ (by omega)) (hn _ (by omega))
    (hc a i hai hi) (hc b j hbj hj) (hanti a b (by omega) (by omega) hab)

/-- A nonzero binomial wedge can only couple indices at this distance.
For reflected pairs, the one anti-diagonal hypothesis therefore suffices. -/
theorem signed_cross_of_antidiagonal (p N D : ℕ) (f : ℕ → ℤ)
    (hp : 1 ≤ p) (hD : D=2*N+1 ∨ D=2*N+2)
    (hpos : ∀ i ≤ N, 0 < f i) (hz : f (N+1)=0)
    (hpc : ∀ i < N, PowerConcaveAt (p:ℤ) (f i) (f (i+1)) (f (i+2)))
    (hc : ∀ i j, i ≤ j → j ≤ N → f (j+1)*f i ≤ f (i+1)*f j)
    (hanti : ∀ i j, i ≤ N → j ≤ N → i+j=D-1-(p+1)/2 → f (i+1)*f (j+1) ≤ f i*f j)
    (i t j h : ℕ) (hi : i ≤ N) (ht : t ≤ N) (href : j+t+1=D)
    (hij : i ≤ j) (hlo : 2*j ≤ h) (hhi : h ≤ 2*i+p+1) :
    0 ≤ crossDefect (p:ℤ) ((j:ℤ)-(i:ℤ)) (f i) (f (i+1)) (f t) (f (t+1)) := by
  have hn : ∀ k ≤ N+1, 0 ≤ f k := by
    intro k hk
    by_cases hle : k ≤ N
    · exact (hpos _ hle).le
    · have he : k=N+1 := by omega
      rw [he,hz]
  have hL : D-1-(p+1)/2 ≤ i+t := by omega
  have hprod := ratio_product_antidiagonal f N (D-1-(p+1)/2)
    hpos hn hc hanti i t hi ht hL
  have hM : (j:ℤ)-(i:ℤ) ≤ ((N-i:ℕ):ℤ)+((N-t:ℕ):ℤ)+1 := by
    rcases hD with hD | hD <;> omega
  exact cross_nonneg_of_product (p:ℤ) ((j:ℤ)-(i:ℤ)) ((N-i:ℕ):ℤ)
    ((N-t:ℕ):ℤ) (f i) (f (i+1)) (f t) (f (t+1)) (by omega)
    (by omega) hM (hpos i hi) (hpos t ht) hprod
    (tail_ratio (p:ℤ) N f (by omega) hpos hz hpc i hi)
    (tail_ratio (p:ℤ) N f (by omega) hpos hz hpc t ht)

/-- Algebraic identification of the reflected nonlocal defect. -/
theorem reflected_pair_identity (p M a b u v : ℤ) :
    p*(b*(-v)-a*(-u))-M*(b-a)*((-u)-(-v)) =
    crossDefect p M a b u v := by
  unfold crossDefect
  ring

/-- A normalized zero forcing row can extend a nonnegative inner row.
This is independent of the sign of the original unnormalized recurrence. -/
theorem zero_row_extension (u v c : ℕ → ℚ)
    (hv : ∀ j, 0 ≤ v j) (hc : ∀ j, 0 ≤ c j)
    (h0 : v 0 ≤ u 0)
    (hstep : ∀ j, u (j+1)-v (j+1)=u j-v j+c j*v j) :
    ∀ j, v j ≤ u j := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    have h := hstep j
    have hprod := mul_nonneg (hc j) (hv j)
    linarith only [h,ih,hprod]

end Swarm.BBFM7.SignedCrossCharge
