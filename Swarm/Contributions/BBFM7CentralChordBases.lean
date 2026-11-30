import Swarm.Contributions.BBFM7CentralChordMargin
import BBFM.Binary.Unimodality.FiniteBases

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.CentralChord

/-- W measures a sum of two indices, i.e. twice the midpoint width. -/
def StrictCentral (P : ℤ[X]) (c W : ℕ) (K : ℤ) : Prop :=
  ∀ i j : ℤ, i < j → j ≤ (c:ℤ) → 2*(c:ℤ)+1-W ≤ i+j →
    K ≤ firstDifference P i-firstDifference P j

lemma strict_to_chord (P : ℤ[X]) (c W : ℕ) (K : ℤ)
    (hP : HasShape P (2*c)) (hK : 0 ≤ K) (h : StrictCentral P c W K) :
    Chord (firstDifference P) (2*(c:ℤ)+1-W) (2*(c:ℤ)+1) := by
  intro i j hij hlo hhi
  by_cases he : i=j
  · simp [he]
  by_cases hj : j ≤ (c:ℤ)
  · have hh := h i j (by omega) hj hlo
    omega
  · have ha := intCoeff_mono P (2*c) hP (i-1) (by omega)
    have hb := intCoeff_upper_mono P (2*c) hP (j-1) (by omega)
    rw [show i-1+1=i by ring] at ha
    rw [show j-1+1=j by ring] at hb
    unfold firstDifference
    omega

/-- The finite verification works on distances from the center and does not
evaluate the noncomputable polynomial directly. -/
def strictCheck (p : List ℕ) (c W : ℕ) (K : ℤ) : Bool :=
  (List.range W).all fun a =>
    (List.range a).all fun b =>
      decide (a+b < W →
        K ≤ ((p[c-a]?.getD 0:ℕ):ℤ)-((p[c-a-1]?.getD 0:ℕ):ℤ)-
          (((p[c-b]?.getD 0:ℕ):ℤ)-((p[c-b-1]?.getD 0:ℕ):ℤ)))

lemma strict_of_check (p : List ℕ) (c W : ℕ) (K : ℤ)
    (hW : W ≤ c) (h : strictCheck p c W K=true) :
    StrictCentral (BinaryCertificate.listPoly p) c W K := by
  intro i j hij hj hsum
  let a := ((c:ℤ)-i).toNat
  let b := ((c:ℤ)-j).toNat
  have ha : (a:ℤ)=(c:ℤ)-i := by dsimp [a]; omega
  have hb : (b:ℤ)=(c:ℤ)-j := by dsimp [b]; omega
  have haw : a < W := by omega
  have hba : b < a := by omega
  have hab : a+b < W := by omega
  simp only [strictCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  have hh := h a haw b hba hab
  have hi : i=((c-a:ℕ):ℤ) := by omega
  have hj' : j=((c-b:ℕ):ℤ) := by omega
  unfold firstDifference
  rw [hi,hj',
      show ((c-a:ℕ):ℤ)-1=((c-a-1:ℕ):ℤ) by omega,
      show ((c-b:ℕ):ℤ)-1=((c-b-1:ℕ):ℤ) by omega]
  simp only [intCoeff_nat,BinaryCertificate.listPoly_coeff]
  exact hh

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem strict_base32 (m : ℕ) (hmlo : 16 ≤ m) (hmhi : m ≤ 31) :
    StrictCentral (numB (2*m)) (center (2*m)) 32 ((2:ℤ)^(2*m)) := by
  interval_cases m
  · rw [show 2*16=32 by decide,← BinaryCertificate.Bases.numerator032]
    exact strict_of_check BinaryCertificate.Bases.p032 (center 32) 32 ((2:ℤ)^32)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*17=34 by decide,← BinaryCertificate.Bases.numerator034]
    exact strict_of_check BinaryCertificate.Bases.p034 (center 34) 32 ((2:ℤ)^34)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*18=36 by decide,← BinaryCertificate.Bases.numerator036]
    exact strict_of_check BinaryCertificate.Bases.p036 (center 36) 32 ((2:ℤ)^36)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*19=38 by decide,← BinaryCertificate.Bases.numerator038]
    exact strict_of_check BinaryCertificate.Bases.p038 (center 38) 32 ((2:ℤ)^38)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*20=40 by decide,← BinaryCertificate.Bases.numerator040]
    exact strict_of_check BinaryCertificate.Bases.p040 (center 40) 32 ((2:ℤ)^40)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*21=42 by decide,← BinaryCertificate.Bases.numerator042]
    exact strict_of_check BinaryCertificate.Bases.p042 (center 42) 32 ((2:ℤ)^42)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*22=44 by decide,← BinaryCertificate.Bases.numerator044]
    exact strict_of_check BinaryCertificate.Bases.p044 (center 44) 32 ((2:ℤ)^44)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*23=46 by decide,← BinaryCertificate.Bases.numerator046]
    exact strict_of_check BinaryCertificate.Bases.p046 (center 46) 32 ((2:ℤ)^46)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*24=48 by decide,← BinaryCertificate.Bases.numerator048]
    exact strict_of_check BinaryCertificate.Bases.p048 (center 48) 32 ((2:ℤ)^48)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*25=50 by decide,← BinaryCertificate.Bases.numerator050]
    exact strict_of_check BinaryCertificate.Bases.p050 (center 50) 32 ((2:ℤ)^50)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*26=52 by decide,← BinaryCertificate.Bases.numerator052]
    exact strict_of_check BinaryCertificate.Bases.p052 (center 52) 32 ((2:ℤ)^52)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*27=54 by decide,← BinaryCertificate.Bases.numerator054]
    exact strict_of_check BinaryCertificate.Bases.p054 (center 54) 32 ((2:ℤ)^54)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*28=56 by decide,← BinaryCertificate.Bases.numerator056]
    exact strict_of_check BinaryCertificate.Bases.p056 (center 56) 32 ((2:ℤ)^56)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*29=58 by decide,← BinaryCertificate.Bases.numerator058]
    exact strict_of_check BinaryCertificate.Bases.p058 (center 58) 32 ((2:ℤ)^58)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*30=60 by decide,← BinaryCertificate.Bases.numerator060]
    exact strict_of_check BinaryCertificate.Bases.p060 (center 60) 32 ((2:ℤ)^60)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*31=62 by decide,← BinaryCertificate.Bases.numerator062]
    exact strict_of_check BinaryCertificate.Bases.p062 (center 62) 32 ((2:ℤ)^62)
      (by decide +kernel) (by decide +kernel)

theorem strict_base64 (m : ℕ) (hmlo : 32 ≤ m) (hmhi : m ≤ 48) :
    StrictCentral (numB (2*m)) (center (2*m)) 64 ((2:ℤ)^(2*m)) := by
  interval_cases m
  · rw [show 2*32=64 by decide,← BinaryCertificate.Bases.numerator064]
    exact strict_of_check BinaryCertificate.Bases.p064 (center 64) 64 ((2:ℤ)^64)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*33=66 by decide,← BinaryCertificate.Bases.numerator066]
    exact strict_of_check BinaryCertificate.Bases.p066 (center 66) 64 ((2:ℤ)^66)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*34=68 by decide,← BinaryCertificate.Bases.numerator068]
    exact strict_of_check BinaryCertificate.Bases.p068 (center 68) 64 ((2:ℤ)^68)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*35=70 by decide,← BinaryCertificate.Bases.numerator070]
    exact strict_of_check BinaryCertificate.Bases.p070 (center 70) 64 ((2:ℤ)^70)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*36=72 by decide,← BinaryCertificate.Bases.numerator072]
    exact strict_of_check BinaryCertificate.Bases.p072 (center 72) 64 ((2:ℤ)^72)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*37=74 by decide,← BinaryCertificate.Bases.numerator074]
    exact strict_of_check BinaryCertificate.Bases.p074 (center 74) 64 ((2:ℤ)^74)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*38=76 by decide,← BinaryCertificate.Bases.numerator076]
    exact strict_of_check BinaryCertificate.Bases.p076 (center 76) 64 ((2:ℤ)^76)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*39=78 by decide,← BinaryCertificate.Bases.numerator078]
    exact strict_of_check BinaryCertificate.Bases.p078 (center 78) 64 ((2:ℤ)^78)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*40=80 by decide,← BinaryCertificate.Bases.numerator080]
    exact strict_of_check BinaryCertificate.Bases.p080 (center 80) 64 ((2:ℤ)^80)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*41=82 by decide,← BinaryCertificate.Bases.numerator082]
    exact strict_of_check BinaryCertificate.Bases.p082 (center 82) 64 ((2:ℤ)^82)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*42=84 by decide,← BinaryCertificate.Bases.numerator084]
    exact strict_of_check BinaryCertificate.Bases.p084 (center 84) 64 ((2:ℤ)^84)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*43=86 by decide,← BinaryCertificate.Bases.numerator086]
    exact strict_of_check BinaryCertificate.Bases.p086 (center 86) 64 ((2:ℤ)^86)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*44=88 by decide,← BinaryCertificate.Bases.numerator088]
    exact strict_of_check BinaryCertificate.Bases.p088 (center 88) 64 ((2:ℤ)^88)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*45=90 by decide,← BinaryCertificate.Bases.numerator090]
    exact strict_of_check BinaryCertificate.Bases.p090 (center 90) 64 ((2:ℤ)^90)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*46=92 by decide,← BinaryCertificate.Bases.numerator092]
    exact strict_of_check BinaryCertificate.Bases.p092 (center 92) 64 ((2:ℤ)^92)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*47=94 by decide,← BinaryCertificate.Bases.numerator094]
    exact strict_of_check BinaryCertificate.Bases.p094 (center 94) 64 ((2:ℤ)^94)
      (by decide +kernel) (by decide +kernel)
  · rw [show 2*48=96 by decide,← BinaryCertificate.Bases.numerator096]
    exact strict_of_check BinaryCertificate.Bases.p096 (center 96) 64 ((2:ℤ)^96)
      (by decide +kernel) (by decide +kernel)

end Swarm.BBFM7.CentralChord
