import Swarm.Contributions.BBFM7StrongChordLayer

open Polynomial Finset BinaryShape BinaryResearch
open Swarm.BBFM7.CentralChord Swarm.BBFM7.StrongChordLayer

namespace Swarm.BBFM7.StrongCentralChord
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def ceilThree (n : ℕ) : ℤ := ((3:ℤ)^n+15)/16

lemma ceilThree_nonneg (n : ℕ) : 0≤ceilThree n := by
  unfold ceilThree
  have h : (0:ℤ)≤3^n := by positivity
  omega

lemma ceilThree_le_power (n : ℕ) : ceilThree n≤(3:ℤ)^n := by
  unfold ceilThree
  have h : (1:ℤ)≤3^n := one_le_pow₀ (by norm_num) _
  omega

theorem strict_base32_three (m : ℕ) (hmlo : 16 ≤ m) (hmhi : m ≤ 31) :
    StrictCentral (numB (2*m)) (center (2*m)) 32 (ceilThree (2*m)) := by
  interval_cases m
  · rw [show 2*16=32 by decide,← BinaryCertificate.Bases.numerator032]
    exact strict_of_check BinaryCertificate.Bases.p032 (center 32) 32 (ceilThree 32)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*17=34 by decide,← BinaryCertificate.Bases.numerator034]
    exact strict_of_check BinaryCertificate.Bases.p034 (center 34) 32 (ceilThree 34)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*18=36 by decide,← BinaryCertificate.Bases.numerator036]
    exact strict_of_check BinaryCertificate.Bases.p036 (center 36) 32 (ceilThree 36)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*19=38 by decide,← BinaryCertificate.Bases.numerator038]
    exact strict_of_check BinaryCertificate.Bases.p038 (center 38) 32 (ceilThree 38)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*20=40 by decide,← BinaryCertificate.Bases.numerator040]
    exact strict_of_check BinaryCertificate.Bases.p040 (center 40) 32 (ceilThree 40)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*21=42 by decide,← BinaryCertificate.Bases.numerator042]
    exact strict_of_check BinaryCertificate.Bases.p042 (center 42) 32 (ceilThree 42)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*22=44 by decide,← BinaryCertificate.Bases.numerator044]
    exact strict_of_check BinaryCertificate.Bases.p044 (center 44) 32 (ceilThree 44)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*23=46 by decide,← BinaryCertificate.Bases.numerator046]
    exact strict_of_check BinaryCertificate.Bases.p046 (center 46) 32 (ceilThree 46)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*24=48 by decide,← BinaryCertificate.Bases.numerator048]
    exact strict_of_check BinaryCertificate.Bases.p048 (center 48) 32 (ceilThree 48)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*25=50 by decide,← BinaryCertificate.Bases.numerator050]
    exact strict_of_check BinaryCertificate.Bases.p050 (center 50) 32 (ceilThree 50)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*26=52 by decide,← BinaryCertificate.Bases.numerator052]
    exact strict_of_check BinaryCertificate.Bases.p052 (center 52) 32 (ceilThree 52)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*27=54 by decide,← BinaryCertificate.Bases.numerator054]
    exact strict_of_check BinaryCertificate.Bases.p054 (center 54) 32 (ceilThree 54)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*28=56 by decide,← BinaryCertificate.Bases.numerator056]
    exact strict_of_check BinaryCertificate.Bases.p056 (center 56) 32 (ceilThree 56)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*29=58 by decide,← BinaryCertificate.Bases.numerator058]
    exact strict_of_check BinaryCertificate.Bases.p058 (center 58) 32 (ceilThree 58)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*30=60 by decide,← BinaryCertificate.Bases.numerator060]
    exact strict_of_check BinaryCertificate.Bases.p060 (center 60) 32 (ceilThree 60)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*31=62 by decide,← BinaryCertificate.Bases.numerator062]
    exact strict_of_check BinaryCertificate.Bases.p062 (center 62) 32 (ceilThree 62)
      (by decide +kernel) (by decide +kernel)

theorem strict_base64_three (m : ℕ) (hmlo : 32 ≤ m) (hmhi : m ≤ 48) :
    StrictCentral (numB (2*m)) (center (2*m)) 64 (ceilThree (2*m)) := by
  interval_cases m
  · rw [show 2*32=64 by decide,← BinaryCertificate.Bases.numerator064]
    exact strict_of_check BinaryCertificate.Bases.p064 (center 64) 64 (ceilThree 64)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*33=66 by decide,← BinaryCertificate.Bases.numerator066]
    exact strict_of_check BinaryCertificate.Bases.p066 (center 66) 64 (ceilThree 66)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*34=68 by decide,← BinaryCertificate.Bases.numerator068]
    exact strict_of_check BinaryCertificate.Bases.p068 (center 68) 64 (ceilThree 68)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*35=70 by decide,← BinaryCertificate.Bases.numerator070]
    exact strict_of_check BinaryCertificate.Bases.p070 (center 70) 64 (ceilThree 70)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*36=72 by decide,← BinaryCertificate.Bases.numerator072]
    exact strict_of_check BinaryCertificate.Bases.p072 (center 72) 64 (ceilThree 72)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*37=74 by decide,← BinaryCertificate.Bases.numerator074]
    exact strict_of_check BinaryCertificate.Bases.p074 (center 74) 64 (ceilThree 74)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*38=76 by decide,← BinaryCertificate.Bases.numerator076]
    exact strict_of_check BinaryCertificate.Bases.p076 (center 76) 64 (ceilThree 76)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*39=78 by decide,← BinaryCertificate.Bases.numerator078]
    exact strict_of_check BinaryCertificate.Bases.p078 (center 78) 64 (ceilThree 78)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*40=80 by decide,← BinaryCertificate.Bases.numerator080]
    exact strict_of_check BinaryCertificate.Bases.p080 (center 80) 64 (ceilThree 80)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*41=82 by decide,← BinaryCertificate.Bases.numerator082]
    exact strict_of_check BinaryCertificate.Bases.p082 (center 82) 64 (ceilThree 82)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*42=84 by decide,← BinaryCertificate.Bases.numerator084]
    exact strict_of_check BinaryCertificate.Bases.p084 (center 84) 64 (ceilThree 84)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*43=86 by decide,← BinaryCertificate.Bases.numerator086]
    exact strict_of_check BinaryCertificate.Bases.p086 (center 86) 64 (ceilThree 86)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*44=88 by decide,← BinaryCertificate.Bases.numerator088]
    exact strict_of_check BinaryCertificate.Bases.p088 (center 88) 64 (ceilThree 88)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*45=90 by decide,← BinaryCertificate.Bases.numerator090]
    exact strict_of_check BinaryCertificate.Bases.p090 (center 90) 64 (ceilThree 90)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*46=92 by decide,← BinaryCertificate.Bases.numerator092]
    exact strict_of_check BinaryCertificate.Bases.p092 (center 92) 64 (ceilThree 92)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*47=94 by decide,← BinaryCertificate.Bases.numerator094]
    exact strict_of_check BinaryCertificate.Bases.p094 (center 94) 64 (ceilThree 94)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*48=96 by decide,← BinaryCertificate.Bases.numerator096]
    exact strict_of_check BinaryCertificate.Bases.p096 (center 96) 64 (ceilThree 96)
      (by decide +kernel) (by decide +kernel)



lemma top_outer_three (m W : ℕ) (hm : 49 ≤ m) (hW : W ≤ 2*(m/2))
    (h : StrictCentral (numB m) (center m) W (ceilThree (2*(m/2))))
    (i j : ℤ) (hij : i<j) (hj : j ≤ (center (2*m):ℤ))
    (hlo : 2*(center (2*m):ℤ)+1-2*W ≤ i+j) :
    ceilThree (2*(m/2)) ≤ firstDifference ((1+X)^2*(numB m).comp (X^2)) (i-m)-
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
    have hp := ceilThree_le_power (2*(m/2))
    omega



lemma weight_budget (h : ℕ) (hh : 48≤h) :
    (36:ℤ)*((h:ℤ)+1)^2*3^h ≤ 4^h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    have hz : (48:ℤ)≤h := by exact_mod_cast hh
    have hp : 3*((h:ℤ)+2)^2 ≤ 4*((h:ℤ)+1)^2 := by
      nlinarith only [hz, sq_nonneg ((h:ℤ)-48)]
    have h1 := mul_le_mul_of_nonneg_right hp (show 0≤(36:ℤ)*3^h by positivity)
    have h2 := mul_le_mul_of_nonneg_left ih (show (0:ℤ)≤4 by norm_num)
    rw [pow_succ (3:ℤ),pow_succ (4:ℤ)]
    push_cast
    nlinarith only [h1,h2]

lemma central_weight_three (h : ℕ) (hh : 48≤h) :
    2*(3:ℤ)^(h+2) ≤ weight ((1+X)^ (2*h)) (h-1) := by
  have he := (weight_budget h hh).trans (even_binomial_weight h (by omega))
  have h0 : 0<2*((h:ℤ)+1)^2 := by positivity
  have ht : 18*(3:ℤ)^h ≤ weight ((1+X)^ (2*h)) (h-1) := by
    apply le_of_mul_le_mul_left _ h0
    nlinarith only [he]
  rw [pow_add]
  norm_num
  nlinarith only [ht]

lemma prefix_power_budget (m : ℕ) (hm : 6≤m) :
    (64:ℤ)*2^(2*m) ≤ 3^(2*m) := by
  have h : (64:ℤ)*4^m ≤ 9^m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ (4:ℤ),pow_succ (9:ℤ)]
      have h1 := mul_le_mul_of_nonneg_left ih (show (0:ℤ)≤4 by norm_num)
      have h2 : (0:ℤ)≤9^m := by positivity
      nlinarith only [h1,h2]
  simpa [pow_mul] using h

/-- Exact centered binomial layer upgrades the induction margin from
2^n to ceil(3^n/16), with no restriction on the carry jump. -/
lemma top_block_three (m W : ℕ) (hm : 49≤m) (hW : W≤2*(m/2))
    (h : StrictCentral (numB m) (center m) W (ceilThree (2*(m/2))))
    (i j : ℤ) (hij : i<j) (hj : j≤(center (2*m):ℤ))
    (hlo : 2*(center (2*m):ℤ)+1-2*W≤i+j) :
    2*(3:ℤ)^(2*m) ≤ 16*(firstDifference (sourceBlock m m) i-
      firstDifference (sourceBlock m m) j) := by
  let Q : ℤ[X] := (1+X)^2*(numB m).comp (X^2)
  let lo : ℤ := 4*(center m:ℤ)+3-2*W
  let hi : ℤ := 4*(center m:ℤ)+3
  let t := m-1
  let M : ℤ[X] := (1+X)^(2*t)
  let w := weight M (t-1)
  have hc := center_double m
  have hC := strict_to_chord _ _ _ _ (numB_shape m (by omega)) (ceilThree_nonneg _) h
  have hQ : Chord (firstDifference Q) lo hi := by
    dsimp [Q,lo,hi]
    convert dyadic_twice_chord _ _ _ hC using 1 <;> ring
  have houter := top_outer_three m W hm hW h i j hij hj hlo
  change ceilThree (2*(m/2)) ≤ firstDifference Q (i-m)-
    firstDifference Q (j-m+2) at houter
  have houter16 : (3:ℤ)^(2*(m/2)) ≤
      16*(firstDifference Q (i-m)-firstDifference Q (j-m+2)) := by
    unfold ceilThree at houter
    omega
  have hM : HasShape M (2*t) := binomial_shape _
  have hw0 : 0≤w := weight_nonneg M (2*t) (t-1) hM (by omega)
  have hmarg := mask_margin M Q (2*t) (t-1) hM (by dsimp [t]; omega) lo hi i j hQ hij
      (by dsimp [lo,t]; omega) (by dsimp [hi,t]; omega)
  have hidx1 : i-(↑(t-1):ℤ)-↑(2*t-2*(t-1):ℕ)=i-m := by dsimp [t]; omega
  have hidx2 : j-(↑(t-1):ℤ)=j-m+2 := by dsimp [t]; omega
  rw [hidx1,hidx2] at hmarg
  have hweight : 2*(3:ℤ)^(t+2)≤w := central_weight_three t (by dsimp [t]; omega)
  have hp : (3:ℤ)^t≤3^(2*(m/2)) :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [t]; omega)
  have hwt := mul_le_mul hweight hp (by positivity) hw0
  rw [mul_assoc,←pow_add,show t+2+t=2*m by dsimp [t]; omega] at hwt
  have hscaled := mul_le_mul_of_nonneg_left houter16 hw0
  have hmargin16 := mul_le_mul_of_nonneg_left hmarg (show (0:ℤ)≤16 by norm_num)
  have he : sourceBlock m m=M*Q := by
    rw [sourceBlock,tailFactor_self,one_mul]
    dsimp [M,Q,t]
    rw [show 2*m=2*(m-1)+2 by omega,pow_add]
    ring
  rw [he]
  change _ ≤ 16*(firstDifference (M*Q) i-firstDifference (M*Q) j)
  nlinarith only [hwt,hscaled,hmargin16]

theorem source_strict_three (m r : ℕ) (hr : 4 ≤ r)
    (hlo : 2^r ≤ m) (hhi : m<2^(r+1)) :
    StrictCentral (numB (2*m)) (center (2*m)) (2^(r+1)) (ceilThree (2*m)) := by
  induction m using Nat.strong_induction_on generalizing r with
  | h m ih =>
    by_cases hsmall : m ≤ 48
    · have hr5 : r ≤ 5 := by
        by_contra h
        have hp : (2:ℕ)^6 ≤ 2^r := pow_le_pow_right₀ (by decide) (by omega)
        norm_num at hp
        omega
      interval_cases r
      · norm_num at hlo hhi ⊢
        exact strict_base32_three m (by omega) (by omega)
      · norm_num at hlo hhi ⊢
        exact strict_base64_three m (by omega) (by omega)
    · have hr5 : 5 ≤ r := by
        by_contra h
        have he : r=4 := by omega
        rw [he] at hhi
        norm_num at hhi
        omega
      let H : ℕ := 2^r
      have hHlo : 32 ≤ H := by
        exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hr5
      have hHm : H ≤ m := hlo
      have hmax : m<2*H := by
        simpa [H,pow_succ,Nat.mul_comm] using hhi
      have hrprev : r-1+1=r := by omega
      have hH : H=2*2^(r-1) := by
        calc
          H=2^(r-1+1) := by rw [hrprev]
          _=2*2^(r-1) := by rw [pow_succ]; ring
      have hwidth : 2^(r+1)=2*H := by simp [H,pow_succ,Nat.mul_comm]
      rw [hwidth]
      have smaller (j : ℕ) (hjlo : H ≤ j) (hjhi : j ≤ m) :
          StrictCentral (numB j) (center j) H (ceilThree (2*(j/2))) := by
        have hlow : 2^(r-1) ≤ j/2 := by omega
        have hhigh : j/2<2^(r-1+1) := by rw [hrprev]; omega
        have hh := ih (j/2) (by omega) (r-1) (by omega) hlow hhigh
        rw [hrprev,← numB_even_part j,← center_even_part j] at hh
        exact hh
      intro i k hik hk hlo'
      have hhi' : i+k ≤ 2*(center (2*m):ℤ)+1 := by omega
      let a := H-1
      have haH : a+1=H := by dsimp [a]; omega
      have ham : a<m := by omega
      have hdiv : 2^r ∣ a+1 := by rw [haH]
      have hv := (padicValNat_dvd_iff_le_of_ne_one (p:=2) (n:=r)
        (by decide) (by omega : a+1≠0)).mp hdiv
      have hq : H ≤ jumpLength a := by
        unfold jumpLength H
        exact pow_le_pow_right₀ (by decide) (by omega)
      have hpre := prefix_chord_margin m a a (2*H) (by omega)
        (mem_Ico.mpr ⟨le_rfl,ham⟩) (by omega) i k (by omega) hlo' hhi'
      have htop := top_block_three m H (by omega) (by omega) (smaller m hHm le_rfl)
        i k hik hk (by omega)
      have hmid : 0 ≤ firstDifference (∑ j ∈ Ico H m, sourceBlock m j) i-
          firstDifference (∑ j ∈ Ico H m, sourceBlock m j) k := by
        rw [firstDifference_sum,firstDifference_sum,← sum_sub_distrib]
        apply sum_nonneg
        intro j hj
        have hj' := mem_Ico.mp hj
        have hs := smaller j hj'.1 (by omega)
        have hC := strict_to_chord _ _ _ _ (numB_shape j (by omega)) (ceilThree_nonneg _) hs
        have hu := upper_block_chord m j H (by omega) (by omega) hC
          i k (by omega) (by omega) hhi'
        omega
      have he : numB (2*m)=prefixNumerator m a+
          (∑ j ∈ Ico H m, sourceBlock m j)+sourceBlock m m := by
        have hp : (∑ j ∈ range H, sourceBlock m j)=prefixNumerator m a := by
          rw [← haH]
          exact sourceBlock_prefix m a (by omega)
        rw [numB_unrolled,sum_range_succ,
          ← sum_range_add_sum_Ico (sourceBlock m) hHm,hp]
      rw [he]
      simp only [firstDifference_add]
      have hA := (amplitude_bounds (2*m)).2
      have hbudget := (mul_le_mul_of_nonneg_left hA (show (0:ℤ)≤64 by norm_num)).trans
        (prefix_power_budget m (by omega))
      unfold ceilThree
      omega


end
end Swarm.BBFM7.StrongCentralChord
