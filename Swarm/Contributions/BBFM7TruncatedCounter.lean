import BBFM.Binary.GeometricShape
import Mathlib.Data.List.OfFn

open Polynomial Finset BinaryResearch BinaryShape
namespace Swarm.BBFM7.TruncatedCounter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

lemma jump_coeff_exact (m k : ℕ) :
    (jump m).coeff k=if 2∣k ∧ k/2<jumpLength m then 1 else 0 := by
  rw [jump_geometric,finsetSum_coeff]
  by_cases h : 2∣k ∧ k/2<jumpLength m
  · have he : 2*(k/2)=k := by omega
    rw [sum_eq_single (k/2),ite_eq_left h]
    · simp [coeff_X_pow,he]
    · intro i hi hne
      have hn : 2*i≠k := by omega
      simp [coeff_X_pow,Ne.symm hn]
    · intro hn
      exact (hn (mem_range.mpr h.2)).elim
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro i hi
    have hn : 2*i≠k := by
      intro he
      apply h
      have hi' := mem_range.mp hi
      omega
    simp [coeff_X_pow,Ne.symm hn]

lemma geometric_coeff (P : ℤ[X]) (m k : ℕ) :
    (jump m*P).coeff k =
      ∑ i ∈ range (k+1), if 2∣i ∧ i/2<jumpLength m then P.coeff (k-i) else 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (jump m).coeff i*P.coeff j)]
  apply sum_congr rfl
  intro i _
  rw [jump_coeff_exact]
  split_ifs <;> ring

lemma smoothing_coeff (P : ℤ[X]) (r k : ℕ) :
    (((1+X)^r)*P.comp (X^2)).coeff k =
      ∑ i ∈ range (k+1), if 2∣i then
        (r.choose (k-i):ℤ)*P.coeff (i/2) else 0 := by
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (P.comp (X^2)).coeff i*((1+X)^r).coeff j)]
  apply sum_congr rfl
  intro i _
  rw [comp_square_coeff,coeff_one_add_X_pow]
  split_ifs <;> ring

def getCoeff (p : List ℤ) (k : ℕ) : ℤ := p[k]?.getD 0

def getRow (T : List (List ℤ)) (i : ℕ) : List ℤ := T[i]?.getD []

def geometric (m k : ℕ) (P : List ℤ) : ℤ :=
  ∑ i ∈ range (k+1), if 2∣i ∧ i/2<jumpLength m then getCoeff P (k-i) else 0

def smooth (r k : ℕ) (P : List ℤ) : ℤ :=
  ∑ i ∈ range (k+1), if 2∣i then (r.choose (k-i):ℤ)*getCoeff P (i/2) else 0

def initialRow (R : ℕ) : List ℤ :=
  List.ofFn fun i : Fin (R+1) => if i.val=0 then 1 else 0

def nextRow (R m : ℕ) (P Q : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin (R+1) => geometric m i.val P+smooth (2*m+2) i.val Q

lemma nextRow_coeff (R m k : ℕ) (hk : k≤R) (P Q : List ℤ) :
    getCoeff (nextRow R m P Q) k=geometric m k P+smooth (2*m+2) k Q := by
  cases k with
  | zero => simp [nextRow,getCoeff]
  | succ k => simp [nextRow,getCoeff,show k<R by omega]

/-- Newest row first. All arithmetic is on the first R+1 coefficients;
no enumeration of binary partitions or evaluation of huge-degree polynomials. -/
def table (R : ℕ) : ℕ → List (List ℤ)
  | 0 => [initialRow R]
  | m+1 =>
    let T := table R m
    nextRow R m (getRow T 0) (getRow T (m-(m+1)/2)) :: T

/-- Each entry of the finite table is identified with the literal source
coefficient, for arbitrary cutoff R and all rows in the table. -/
theorem table_correct (R m h k : ℕ) (hh : h≤m) (hk : k≤R) :
    getCoeff (getRow (table R m) (m-h)) k=(numB (2*h)).coeff k := by
  induction m generalizing h k with
  | zero =>
    have he : h=0 := by omega
    subst h
    rw [numB_zero]
    cases k with
    | zero => simp [table,initialRow,getRow,getCoeff,coeff_one]
    | succ k => simp [table,initialRow,getRow,getCoeff,coeff_one,show k<R by omega]
  | succ m ih =>
    by_cases he : h=m+1
    · subst h
      rw [Nat.sub_self]
      change getCoeff (nextRow R m (getRow (table R m) 0)
        (getRow (table R m) (m-(m+1)/2))) k=(numB (2*(m+1))).coeff k
      rw [nextRow_coeff R m k hk,show 2*(m+1)=2*m+2 by omega,
        numB_even_recurrence,coeff_add,geometric_coeff,smoothing_coeff,
        numB_even_part (m+1)]
      unfold geometric smooth
      congr 1
      · apply sum_congr rfl
        intro i hi
        split_ifs
        · simpa only [Nat.sub_self] using ih m (k-i) le_rfl (by omega)
        · rfl
      · apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        split_ifs
        · rw [ih ((m+1)/2) (i/2) (by omega) (by omega)]
        · rfl
    · have hhm : h≤m := by omega
      rw [show m+1-h=(m-h)+1 by omega,table]
      change getCoeff (getRow (table R m) (m-h)) k=(numB (2*h)).coeff k
      exact ih h k hhm hk

def computedGeom (R m k : ℕ) : ℤ :=
  geometric m k (getRow (table R m) 0)

def computedSmooth (R m k : ℕ) : ℤ :=
  smooth (2*m+2) k (getRow (table R m) (m-(m+1)/2))

theorem computedGeom_eq (R m k : ℕ) (hk : k≤R) :
    computedGeom R m k=(jump m*numB (2*m)).coeff k := by
  unfold computedGeom geometric
  rw [geometric_coeff]
  apply sum_congr rfl
  intro i _
  split_ifs
  · simpa only [Nat.sub_self] using table_correct R m m (k-i) le_rfl (by omega)
  · rfl

theorem computedSmooth_eq (R m k : ℕ) (hk : k≤R) :
    computedSmooth R m k=(((1+X)^(2*m+2))*(numB (m+1)).comp (X^2)).coeff k := by
  unfold computedSmooth smooth
  rw [smoothing_coeff,numB_even_part (m+1)]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  split_ifs
  · rw [table_correct R m ((m+1)/2) (i/2) (by omega) (by omega)]
  · rfl

def alt (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | k+1 => f (k+1)-alt f k

lemma alt_congr (f g : ℕ → ℤ) (k : ℕ) (h : ∀ i≤k,f i=g i) :
    alt f k=alt g k := by
  induction k with
  | zero => exact h 0 le_rfl
  | succ k ih =>
    rw [alt,alt,h (k+1) le_rfl,ih (fun i hi => h i (by omega))]

lemma bernoulli_coeff_succ (Q : ℤ[X]) (k : ℕ) :
    ((1+X)*Q).coeff (k+1)=Q.coeff (k+1)+Q.coeff k := by
  rw [add_mul,one_mul,coeff_add,coeff_X_mul]

lemma alt_quotient (P Q : ℤ[X]) (k : ℕ)
    (h : ∀ i≤k,((1+X)*Q).coeff i=P.coeff i) :
    Q.coeff k=alt (fun i => P.coeff i) k := by
  induction k with
  | zero =>
    have hh := h 0 le_rfl
    simpa [mul_coeff_zero,alt] using hh
  | succ k ih =>
    have hh := h (k+1) le_rfl
    rw [bernoulli_coeff_succ] at hh
    rw [alt,← ih (fun i hi => h i (by omega))]
    omega

noncomputable def residualGeom (m : ℕ) : ℤ[X] :=
  jump m*residual (2*m)+signedCorrection m

noncomputable def residualSmooth (m : ℕ) : ℤ[X] :=
  (1+X)^(2*m+1)*(numB (m+1)).comp (X^2)

lemma residualSmooth_mul (m : ℕ) :
    (1+X)*residualSmooth m=(1+X)^(2*m+2)*(numB (m+1)).comp (X^2) := by
  rw [residualSmooth,show 2*m+2=2*m+1+1 by omega,pow_succ]
  ring

lemma residualGeom_mul (m : ℕ) :
    (1+X)*residualGeom m=jump m*numB (2*m)-
      C ((-1 : ℤ)^center (2*m+2)*amplitude (2*m+2))*X^center (2*m+2) := by
  have he : residualGeom m=residual (2*m+2)-residualSmooth m := by
    rw [residual_recurrence,residualGeom,residualSmooth,signedCorrection]
    ring
  rw [he,mul_sub,residual_identity,residualSmooth_mul,numB_even_recurrence]
  ring

theorem residualGeom_coeff (R m k : ℕ) (hk : k≤R) (hc : k<m+1) :
    (residualGeom m).coeff k=alt (computedGeom R m) k := by
  have hcenter := center_double (m+1)
  have hct : k<center (2*m+2) := by
    rw [show 2*m+2=2*(m+1) by omega]
    omega
  rw [alt_quotient (jump m*numB (2*m)) (residualGeom m) k]
  · exact alt_congr _ _ k (fun i hi => (computedGeom_eq R m i (by omega)).symm)
  · intro i hi
    rw [residualGeom_mul,coeff_sub,coeff_C_mul,coeff_X_pow]
    have hne : i≠center (2*m+2) := by omega
    simp [hne]

theorem residualSmooth_coeff (R m k : ℕ) (hk : k≤R) :
    (residualSmooth m).coeff k=alt (computedSmooth R m) k := by
  rw [alt_quotient (((1+X)^(2*m+2))*(numB (m+1)).comp (X^2)) (residualSmooth m) k]
  · exact alt_congr _ _ k (fun i hi => (computedSmooth_eq R m i (by omega)).symm)
  · intro i _
    rw [residualSmooth_mul]

def mixed (p a b c A B C : ℤ) : ℤ :=
  p*(2*b*B-a*C-A*c)-(b-a)*(C-B)-(B-A)*(c-b)

def defect (p a b c : ℤ) : ℤ := p*(b^2-a*c)-(b-a)*(c-b)

def margin (p a b c A B : ℤ) : ℤ :=
  (B+(p-1)*A)^2*defect p a b c-p^2*(p-1)*(a*B-A*b)^2

/-- These are exact integer inequalities on the externally computed
triples. Their connection to the source uses the table lemmas above. -/
theorem arithmetic_residual_mixed :
    mixed 4914
      22451523035669781510091127945267667633265443575981688
      7530490991786080510975610036060559524379351722419952776
      2362009001369916116728444322952010546649243115104750522776
      199087576616182893124205687973386877036948908599944
      69873018424379794167236815089727733350435549710446264
      22887686394149014692786323490786304563541830005137195688 < 0 := by
  norm_num [mixed]

theorem arithmetic_geometric_margin :
    margin 1590
      580978286506395310727710991945960192
      79326336423615464931851117872446184048
      9957975065418633042487941894127655907392
      12805342068933796142962034785631106
      1850591620238512750953101908998165454 < 0 := by
  norm_num [margin,defect]

end Swarm.BBFM7.TruncatedCounter
