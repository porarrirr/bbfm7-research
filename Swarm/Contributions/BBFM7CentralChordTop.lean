import Swarm.Contributions.BBFM7CentralChordBlocks

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.CentralChord
noncomputable section
set_option maxHeartbeats 0

lemma firstDifference_scale_shift (P : ℤ[X]) (a : ℤ) (s : ℕ) (z : ℤ) :
    firstDifference (C a*(X^s*P)) z=a*firstDifference P (z-s) := by
  have hc (t : ℤ) : intCoeff (C a*(X^s*P)) t=a*intCoeff (X^s*P) t := by
    unfold intCoeff
    split_ifs <;> simp
  unfold firstDifference
  rw [hc,hc,intCoeff_X_pow_mul,intCoeff_X_pow_mul,
    show z-1-s=z-s-1 by ring]
  ring

lemma layer_margin (Q R : ℤ[X]) (lo hi K a : ℤ) (s : ℕ) (i j : ℤ)
    (hQ : Chord (firstDifference Q) lo hi) (ha : 0 ≤ a)
    (hR : Chord (firstDifference R) (lo+2*s+2) (hi+2*s+2))
    (hij : i<j) (hlo : lo+2*s+2 ≤ i+j) (hhi : i+j ≤ hi+2*s+2)
    (hOuter : K ≤ firstDifference Q (i-s-2)-firstDifference Q (j-s)) :
    a*K ≤ firstDifference (R+C a*(X^s*(uniform 3*Q))) i-
      firstDifference (R+C a*(X^s*(uniform 3*Q))) j := by
  have hw := window_margin _ _ _ hQ 1 (i-s) (j-s)
    (by omega) (by omega) (by omega)
  have hw' : firstDifference Q (i-s-2)-firstDifference Q (j-s) ≤ 
      firstDifference (uniform 3*Q) (i-s)-firstDifference (uniform 3*Q) (j-s) := by
    rw [window_firstDifference,window_firstDifference] at hw
    rw [uniform_difference,uniform_difference]
    convert hw using 1
    ring
  have hmul := mul_le_mul_of_nonneg_left (hOuter.trans hw') ha
  have hrem := hR i j (by omega) hlo hhi
  rw [firstDifference_add,firstDifference_add,
    firstDifference_scale_shift,firstDifference_scale_shift]
  linarith only [hmul,hrem]

lemma two_pow_le_three_pow (n : ℕ) : (2:ℤ)^n ≤ 3^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℤ) ≤ 2)
    have hn : 0 ≤ (3:ℤ)^n := by positivity
    omega

lemma top_outer_margin (m W : ℕ) (hm : 49 ≤ m) (hW : W ≤ 2*(m/2))
    (h : StrictCentral (numB m) (center m) W ((2:ℤ)^(2*(m/2))))
    (i j : ℤ) (hij : i<j) (hj : j ≤ (center (2*m):ℤ))
    (hlo : 2*(center (2*m):ℤ)+1-2*W ≤ i+j) :
    (2:ℤ)^(2*(m/2)) ≤ firstDifference ((1+X)^2*(numB m).comp (X^2)) (i-m)-
      firstDifference ((1+X)^2*(numB m).comp (X^2)) (j-m+2) := by
  rw [dyadic_twice_firstDifference,dyadic_twice_firstDifference]
  let u := (i-(m : ℤ))/2
  let v := (j-(m : ℤ)+2)/2
  change _ ≤ firstDifference (numB m) u-firstDifference (numB m) v
  have hc := center_double m
  have huv : u<v := by dsimp [u,v]; omega
  have hsum : 2*(center m:ℤ)+1-W ≤ u+v := by dsimp [u,v]; omega
  have hv : v ≤ (center m:ℤ)+1 := by dsimp [v]; omega
  have hsu : u ≤ (center m:ℤ) := by omega
  by_cases he : v ≤ (center m:ℤ)
  · exact h u v huv he hsum
  · have hv' : v=(center m:ℤ)+1 := by omega
    have hu : (center m:ℤ)-W ≤ u := by omega
    have hce := center_even_part m
    have hcen := center_window (2*(m/2)) (by omega)
    have hu0 : 1 ≤ u := by omega
    have hs := (strong_even (m/2) (by omega)).slopes u.toNat (by omega) (by omega)
    rw [← numB_even_part m] at hs
    have hδ : firstDifference (numB m) u=
        (numB m).coeff u.toNat-(numB m).coeff (u.toNat-1) := by
      unfold firstDifference
      conv_lhs =>
        rw [show u=(u.toNat:ℤ) by omega,
          show (u.toNat:ℤ)-1=((u.toNat-1:ℕ):ℤ) by omega,
          intCoeff_nat,intCoeff_nat]
    have hn := intCoeff_upper_mono (numB m) (2*center m)
      (numB_shape m (by omega)) (v-1) (by omega)
    rw [show v-1+1=v by ring] at hn
    have hn' : firstDifference (numB m) v ≤ 0 := by unfold firstDifference; omega
    rw [hδ]
    have hp := two_pow_le_three_pow (2*(m/2))
    omega

lemma top_block_strict (m W : ℕ) (hm : 49 ≤ m) (hW : W ≤ 2*(m/2))
    (h : StrictCentral (numB m) (center m) W ((2:ℤ)^(2*(m/2))))
    (i j : ℤ) (hij : i<j) (hj : j ≤ (center (2*m):ℤ))
    (hlo : 2*(center (2*m):ℤ)+1-2*W ≤ i+j) :
    5*(2:ℤ)^(2*m) ≤ firstDifference (sourceBlock m m) i-
      firstDifference (sourceBlock m m) j := by
  let Q : ℤ[X] := (1+X)^2*(numB m).comp (X^2)
  let lo : ℤ := 4*(center m:ℤ)+3-2*W
  let hi : ℤ := 4*(center m:ℤ)+3
  let K : ℤ := (2:ℤ)^(2*(m/2))
  have hC := strict_to_chord _ _ _ _ (numB_shape m (by omega)) (by positivity) h
  have hQ : Chord (firstDifference Q) lo hi := by
    dsimp [Q,lo,hi]
    convert dyadic_twice_chord _ _ _ hC using 1 <;> ring
  have hOuter := top_outer_margin m W hm hW h i j hij hj hlo
  change K ≤ firstDifference Q (i-m)-firstDifference Q (j-m+2) at hOuter
  have hcent := center_double m
  have hpK : (2:ℤ)^(m-1) ≤ K := by
    dsimp [K]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : 0 ≤ K := by dsimp [K]; positivity
  rcases Nat.even_or_odd' (m-2) with ⟨s,hs | hs⟩
  · have hmz : (m:ℤ)=2*(s:ℤ)+2 := by omega
    have hOuterEven : K ≤ firstDifference Q (i-(2*(s:ℤ))-2)-
        firstDifference Q (j-(2*(s:ℤ))) := by
      rw [show i-(2*(s:ℤ))-2=i-(m:ℤ) by omega,
        show j-(2*(s:ℤ))=j-(m:ℤ)+2 by omega]
      exact hOuter
    have hrem := threeRemainder_chord Q lo hi hQ s
    have hrem' : Chord (firstDifference (threeRemainder s Q)) (lo+2*(2*s:ℕ)+2)
        (hi+2*(2*s:ℕ)+2) := by convert hrem using 1 <;> push_cast <;> ring
    have hmarg := layer_margin Q (threeRemainder s Q) lo hi K ((6:ℤ)^s)
      (2*s) i j hQ (by positivity) hrem' hij
      (by dsimp [lo]; omega) (by dsimp [hi]; omega)
      hOuterEven
    have he : sourceBlock m m=threeRemainder s Q+C ((6:ℤ)^s)*(X^(2*s)*(uniform 3*Q)) := by
      rw [sourceBlock,tailFactor_self,one_mul,threeRemainder]
      dsimp [Q]
      rw [show 2*m=(4*s+2)+2 by omega,pow_add]
      ring
    have hWgt := margin_weight s (by omega)
    have ha : 5*(2:ℤ)^(m+1) ≤ (6:ℤ)^s := by
      rw [show m+1=2*s+3 by omega,pow_add,pow_mul]
      norm_num
      linarith only [hWgt]
    have hprod := mul_le_mul ha hpK (by positivity) (by positivity)
    rw [mul_assoc,← pow_add,show m+1+(m-1)=2*m by omega] at hprod
    rw [he]
    exact hprod.trans hmarg
  · have hmz : (m:ℤ)=2*(s:ℤ)+3 := by omega
    have hOuterOdd : K ≤ firstDifference Q (i-(2*(s:ℤ)+1)-2)-
        firstDifference Q (j-(2*(s:ℤ)+1)) := by
      rw [show i-(2*(s:ℤ)+1)-2=i-(m:ℤ) by omega,
        show j-(2*(s:ℤ)+1)=j-(m:ℤ)+2 by omega]
      exact hOuter
    have hrem := threeRemainderEven_chord Q lo hi hQ s
    have hrem' : Chord (firstDifference (threeRemainderEven s Q)) (lo+2*(2*s+1:ℕ)+2)
        (hi+2*(2*s+1:ℕ)+2) := by convert hrem using 1 <;> push_cast <;> ring
    have hmarg := layer_margin Q (threeRemainderEven s Q) lo hi K (2*(6:ℤ)^s)
      (2*s+1) i j hQ (by positivity) hrem' hij
      (by dsimp [lo]; omega) (by dsimp [hi]; omega)
      hOuterOdd
    have he : sourceBlock m m=threeRemainderEven s Q+
        C (2*(6:ℤ)^s)*(X^(2*s+1)*(uniform 3*Q)) := by
      rw [sourceBlock,tailFactor_self,one_mul,threeRemainderEven]
      dsimp [Q]
      rw [show 2*m=(4*s+4)+2 by omega,pow_add]
      ring
    have hWgt := margin_weight s (by omega)
    have ha : 5*(2:ℤ)^(m+1) ≤ 2*(6:ℤ)^s := by
      rw [show m+1=2*s+4 by omega,pow_add,pow_mul]
      norm_num
      linarith only [hWgt]
    have hprod := mul_le_mul ha hpK (by positivity) (by positivity)
    rw [mul_assoc,← pow_add,show m+1+(m-1)=2*m by omega] at hprod
    rw [he]
    exact hprod.trans hmarg

end
end Swarm.BBFM7.CentralChord
