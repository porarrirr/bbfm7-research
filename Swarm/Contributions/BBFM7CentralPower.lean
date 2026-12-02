import Swarm.Contributions.BBFM7CentralChordInduction
import Swarm.Contributions.BBFM7CentralAndGeomPC

open Polynomial BinaryShape BinaryResearch
namespace Swarm.BBFM7.CentralPower
open Swarm.BBFM7.CentralChord

/-- The strict midpoint-chord proof is available as a chord directly. -/
theorem linear_band_chord (m r : ℕ) (hr : 4 ≤ r)
    (hlo : 2^r ≤ m) (hhi : m < 2^(r+1)) :
    Chord (firstDifference (numB (2*m)))
      (2*(center (2*m):ℤ)+1-((2:ℕ)^(r+1):ℤ)) (2*(center (2*m):ℤ)+1) := by
  have h := source_strict_dyadic m r hr hlo hhi
  exact strict_to_chord _ _ _ _ (numB_shape (2*m) (by omega)) (by positivity) h

/-- Adjacent concavity throughout the linearly growing lower central band. -/
theorem linear_band_concavity (m r k : ℕ) (hr : 4 ≤ r)
    (hlo : 2^r ≤ m) (hhi : m < 2^(r+1))
    (hkc : k ≤ center (2*m)) (hband : center (2*m) ≤ k+2^r) :
    0 ≤ curvature (numB (2*m)) k := by
  have hC := linear_band_chord m r hr hlo hhi
  have hw : (2:ℕ)^(r+1)=2*2^r := by rw [pow_succ]; ring
  have hwz : ((2:ℕ)^(r+1) : ℤ)=2*((2:ℕ)^r : ℤ) := by exact_mod_cast hw
  have hh := hC (k:ℤ) ((k:ℤ)+1) (by omega) (by omega) (by omega)
  have hce : curvature (numB (2*m)) k =
      firstDifference (numB (2*m)) k - firstDifference (numB (2*m)) ((k:ℤ)+1) := by
    dsimp only [curvature, firstDifference]
    ring
  rw [hce]
  exact sub_nonneg.mpr hh

/-- The linear central band is power-concave at every interior lower-half
index and every positive power parameter.  This bypasses the mixed-slope
sufficiency criterion entirely where the chord band applies. -/
theorem linear_band_powerConcaveAt (m r k : ℕ) (p : ℤ) (hr : 4 ≤ r)
    (hlo : 2^r ≤ m) (hhi : m < 2^(r+1)) (hp : 1 ≤ p)
    (hk : 1 ≤ k) (hkc : k < center (2*m)) (hband : center (2*m) ≤ k+2^r) :
    PowerConcaveAt p ((numB (2*m)).coeff (k-1)) ((numB (2*m)).coeff k)
      ((numB (2*m)).coeff (k+1)) := by
  have hsh := numB_shape (2*m) (by omega)
  have hcurv := linear_band_concavity m r k hr hlo hhi (by omega) hband
  dsimp only [curvature] at hcurv
  rw [show (k:ℤ)-1=((k-1:ℕ):ℤ) by omega,
    show (k:ℤ)+1=((k+1:ℕ):ℤ) by omega,
    intCoeff_nat, intCoeff_nat, intCoeff_nat] at hcurv
  have hm1 := hsh.mono (k-1) (by omega)
  have hk1 : k-1+1=k := by omega
  rw [hk1] at hm1
  exact Swarm.BBFM7CentralAndGeomPC.powerConcaveAt_of_concave_mono p _ _ _ hp
    (numB_nonneg _ _) hm1 (hsh.mono k (by omega)) (by omega)


/-- At the exact center of a symmetric unimodal polynomial, power-concavity is
unconditional: the increment product is negative while the central Turan defect
is nonnegative. -/
theorem powerConcaveAt_center_of_shape (P : ℤ[X]) (c : ℕ) (p : ℤ)
    (hc : 1 ≤ c) (hp : 1 ≤ p) (hP : HasShape P (2*c)) :
    PowerConcaveAt p (P.coeff (c-1)) (P.coeff c) (P.coeff (c+1)) := by
  have hsymm := hP.symm (c-1) (by omega)
  have hcs : 2*c-(c-1)=c+1 := by omega
  rw [hcs] at hsymm
  have hmono0 := hP.mono (c-1) (by omega)
  have hc1 : c-1+1=c := by omega
  rw [hc1] at hmono0
  have hd : 0 ≤ P.coeff c-P.coeff (c-1) := sub_nonneg.mpr hmono0
  have hs : 0 ≤ P.coeff c+P.coeff (c-1) :=
    add_nonneg (hP.nonneg _) (hP.nonneg _)
  have hp0 : 0 ≤ p := by omega
  have hprod : 0 ≤ p*((P.coeff c-P.coeff (c-1))*(P.coeff c+P.coeff (c-1))) :=
    mul_nonneg hp0 (mul_nonneg hd hs)
  unfold PowerConcaveAt
  rw [← hsymm]
  nlinarith only [hprod, hd]

#print axioms powerConcaveAt_center_of_shape

#print axioms linear_band_concavity
#print axioms linear_band_powerConcaveAt

end Swarm.BBFM7.CentralPower
