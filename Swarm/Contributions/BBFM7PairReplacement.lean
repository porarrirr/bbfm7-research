import BBFM.Binary.BlockMonotonicity

open Polynomial BinaryResearch
namespace Swarm.BBFM7.PairReplacement

/-- The ordered case of the two-Bernoulli replacement budget. -/
theorem ordered_budget (x b L M R N D : ℤ)
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hL : 0 ≤ L) (_hM : 0 ≤ M)
    (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hLM : M ≤ L) (hRM : R ≤ M)
    (hLx : L ≤ x^2) (hMb : M ≤ b^2)
    (hNX : b*L ≤ x*N) (hD : L+2*M+2*N ≤ D) :
    8*(L-M)*(M-R) ≤ x^2*D := by
  have hd0 : 0 ≤ D := by omega
  have hstart : 8*(L-M)*(M-R) ≤ 8*(L-M)*M :=
    mul_le_mul_of_nonneg_left (by omega) (mul_nonneg (by norm_num : 0 ≤ (8:ℤ)) (sub_nonneg.mpr hLM))
  apply hstart.trans
  by_cases hsmall : 2*L ≤ x^2
  · calc
      8*(L-M)*M ≤ 2*L^2 := by nlinarith [sq_nonneg (L-2*M)]
      _ ≤ x^2*L := by nlinarith only [mul_le_mul_of_nonneg_right hsmall hL]
      _ ≤ x^2*D := mul_le_mul_of_nonneg_left (by omega) (sq_nonneg x)
  · by_cases hm : 8*M ≤ x^2
    · calc
        8*(L-M)*M ≤ 8*L*M := by nlinarith [sq_nonneg M]
        _ ≤ x^2*L := by nlinarith only [mul_le_mul_of_nonneg_right hm hL]
        _ ≤ x^2*D := mul_le_mul_of_nonneg_left (by omega) (sq_nonneg x)
    · have hxpos : 0 < x := by
        by_contra! hh
        have he : x=0 := by omega
        rw [he] at hsmall hLx
        norm_num at hsmall hLx
        omega
      have hxb : x ≤ 3*b := by
        by_contra! hh
        have hmul := mul_pos (sub_pos.mpr hh) (show 0<x+3*b by omega)
        nlinarith only [hm,hMb,hmul,sq_nonneg b]
      have hNL : L ≤ 3*N := by
        apply (mul_le_mul_iff_left₀ hxpos).mp
        have hh := mul_le_mul_of_nonneg_right hxb hL
        nlinarith only [hh,hNX]
      have hpoly : 8*(L-M)*M ≤ L*(L+2*M+2*N) := by
        have hh := mul_nonneg hL (show 0≤16*N-L by omega)
        nlinarith only [sq_nonneg (8*M-3*L),hh]
      calc
        8*(L-M)*M ≤ L*(L+2*M+2*N) := hpoly
        _ ≤ L*D := mul_le_mul_of_nonneg_left hD hL
        _ ≤ x^2*D := mul_le_mul_of_nonneg_right hLx hd0

/-- For a nonnegative LC five-term window with ordered Toeplitz minors,
replacing one sparse pair by two Bernoulli factors satisfies the same
relative slope budget as the doubled-PC BBFM7 induction. No parameter or
symmetry premise is used. -/
theorem five_term_budget (a x b y e : ℤ)
    (ha : 0≤a) (hx : 0≤x) (hb : 0≤b) (hy : 0≤y) (he : 0≤e)
    (hL : a*b≤x^2) (hM : x*y≤b^2) (hR : b*e≤y^2)
    (hN : a*y≤x*b) (hO : x*e≤b*y) (hP : a*e≤b^2) :
    2*((a+b)*(x+2*b+y)-(a+2*x+b)*(x+y)) *
        ((b+2*y+e)*(x+y)-(b+e)*(x+2*b+y)) ≤
      (x+y)^2*((x+2*b+y)^2-(a+2*x+b)*(b+2*y+e)) := by
  let L := x^2-a*b
  let M := b^2-x*y
  let R := y^2-b*e
  let N := x*b-a*y
  let O := b*y-x*e
  let P := b^2-a*e
  let D := (x+2*b+y)^2-(a+2*x+b)*(b+2*y+e)
  have hL0 : 0≤L := sub_nonneg.mpr hL
  have hM0 : 0≤M := sub_nonneg.mpr hM
  have hR0 : 0≤R := sub_nonneg.mpr hR
  have hN0 : 0≤N := sub_nonneg.mpr hN
  have hO0 : 0≤O := sub_nonneg.mpr hO
  have hP0 : 0≤P := sub_nonneg.mpr hP
  have hDsum : D=L+R+2*M+2*N+2*O+P := by dsimp [D,L,M,R,N,O,P]; ring
  have hD0 : 0≤D := by omega
  have hleft : (a+b)*(x+2*b+y)-(a+2*x+b)*(x+y)=2*(M-L) := by
    dsimp [M,L]; ring
  have hright : (b+2*y+e)*(x+y)-(b+e)*(x+2*b+y)=2*(R-M) := by
    dsimp [R,M]; ring
  rw [hleft,hright]
  change 2*(2*(M-L))*(2*(R-M)) ≤ (x+y)^2*D
  have hxl : L≤x^2 := by dsimp [L]; exact sub_le_self _ (mul_nonneg ha hb)
  have hyr : R≤y^2 := by dsimp [R]; exact sub_le_self _ (mul_nonneg hb he)
  have hmb : M≤b^2 := by dsimp [M]; exact sub_le_self _ (mul_nonneg hx hy)
  by_cases hLM : L≤M
  · by_cases hMR : M≤R
    · have hNO : b*R≤y*O := by
        dsimp [R,O]
        nlinarith only [mul_nonneg he (sub_nonneg.mpr hM)]
      have hh := ordered_budget y b R M L O D hy hb hR0 hM0 hL0 hO0
        hMR hLM hyr hmb hNO (by omega)
      have hs : y^2≤(x+y)^2 := by nlinarith [mul_nonneg hx hy,sq_nonneg x]
      have hh' := hh.trans (mul_le_mul_of_nonneg_right hs hD0)
      nlinarith only [hh']
    · have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hLM)
        (sub_nonpos.mpr (by omega : R≤M))
      have hrhs := mul_nonneg (sq_nonneg (x+y)) hD0
      nlinarith only [hh,hrhs]
  · by_cases hRM : R≤M
    · have hNX : b*L≤x*N := by
        dsimp [L,N]
        nlinarith only [mul_nonneg ha (sub_nonneg.mpr hM)]
      have hh := ordered_budget x b L M R N D hx hb hL0 hM0 hR0 hN0
        (by omega) hRM hxl hmb hNX (by omega)
      have hs : x^2≤(x+y)^2 := by nlinarith [mul_nonneg hx hy,sq_nonneg y]
      have hh' := hh.trans (mul_le_mul_of_nonneg_right hs hD0)
      nlinarith only [hh']
    · have hh := mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (by omega : M≤L)) (sub_nonneg.mpr (by omega : M≤R))
      have hrhs := mul_nonneg (sq_nonneg (x+y)) hD0
      nlinarith only [hh,hrhs]

/-- Zero-padded sequence version, with the exact actual replacement kernels. -/
theorem replacement_slope (f : ℤ → ℤ) (hn : ∀ i, 0≤f i)
    (hcross : ∀ i j : ℤ, i≤j → f i*f (j+1)≤f (i+1)*f j) (k : ℤ) :
    let A := fun z : ℤ => f (z-2)+f z
    let B := fun z : ℤ => f (z-2)+2*f (z-1)+f z
    2*(A (k-1)*B k-B (k-1)*A k)*(B (k+1)*A k-A (k+1)*B k) ≤
      (A k)^2*((B k)^2-B (k-1)*B (k+1)) := by
  dsimp only
  have hL := hcross (k-3) (k-2) (by omega)
  have hM := hcross (k-2) (k-1) (by omega)
  have hR := hcross (k-1) k (by omega)
  have hN := hcross (k-3) (k-1) (by omega)
  have hO := hcross (k-2) k (by omega)
  have hP' := hcross (k-3) k (by omega)
  simp only [show k-3+1=k-2 by ring, show k-2+1=k-1 by ring,
    show k-1+1=k by ring] at hL hM hR hN hO hP'
  -- The two-step minor follows from the one-step minors, including zeros.
  have hP : f (k-3)*f (k+1)≤(f (k-1))^2 := by
    by_cases hmid : f (k-2)*f k=0
    · have h0 : f (k-3)*f (k+1)=0 := by
        rcases mul_eq_zero.mp hmid with hh | hh
        · rw [hh,zero_mul] at hP'
          nlinarith only [hP',mul_nonneg (hn (k-3)) (hn (k+1))]
        · have hh' := hcross (k-3) k (by omega)
          rw [hh,mul_zero] at hh'
          nlinarith only [hh',mul_nonneg (hn (k-3)) (hn (k+1))]
      rw [h0]
      exact sq_nonneg _
    · have hpos : 0<f (k-2)*f k :=
        lt_of_le_of_ne (mul_nonneg (hn _) (hn _)) (Ne.symm hmid)
      have h1 := mul_le_mul hN hO (mul_nonneg (hn _) (hn _))
        (mul_nonneg (hn _) (hn _))
      apply (mul_le_mul_iff_right₀ hpos).mp
      nlinarith only [h1]
  have h := five_term_budget (f (k-3)) (f (k-2)) (f (k-1)) (f k) (f (k+1))
    (hn _) (hn _) (hn _) (hn _) (hn _)
    (by simpa only [pow_two] using hL) (by simpa only [pow_two] using hM)
    (by simpa only [pow_two] using hR) hN hO hP
  simpa only [show k-1-2=k-3 by ring, show k-1-1=k-2 by ring,
    show k+1-2=k-1 by ring, show k+1-1=k by ring] using h

/-- Exact neighboring source blocks to which the budget applies once the
common core has descending ratios. -/
theorem even_block_pair (m r : ℕ) (hr : 2*r<m) :
    let H := tailFactor m (2*r+1)*(1+X)^(4*r)*(numB (2*r)).comp (X^2)
    sourceBlock m (2*r)=(1+X^2)*H ∧
    sourceBlock m (2*r+1)=(1+X)^2*H := by
  dsimp only
  constructor
  · rw [sourceBlock,tailFactor_step m (2*r) hr,jump_even_index,
      show 2*(2*r)=4*r by omega]
    ring
  · rw [sourceBlock,numB_odd,show 2*(2*r+1)=4*r+2 by omega,pow_add]
    ring

#print axioms five_term_budget
#print axioms replacement_slope
#print axioms even_block_pair

end Swarm.BBFM7.PairReplacement
