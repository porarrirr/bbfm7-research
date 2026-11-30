import Swarm.Contributions.BBFM7BlockGrowth

/-!
# Quantitative contraction of the true recurrence blocks

Under the existing doubled-PC strong-induction hypothesis, each even
block advance gains at least a fixed fraction of the preceding block
at any positive lower-half index. This gives geometric suppression of
lower blocks in the middle region, without requiring PC of the individual
unrolled blocks (which is false for some of the low blocks).
-/

open Polynomial Finset BinaryResearch BinaryShape BinaryUniformPower
open Swarm.BBFM7.BlockGrowth

namespace Swarm.BBFM7.BlockContraction

noncomputable def lowerCore (m j : ℕ) : ℤ[X] :=
  numB j * ∏ i ∈ Ico (j+1) m, uniform (jumpLength i)

noncomputable def evenCore (m j : ℕ) : ℤ[X] :=
  (1+X)^(2*j) * (lowerCore m j).comp (X^2)

lemma lowerCore_step (m j : ℕ) (hj : j+1 ≤ m) :
    lowerCore (m+1) j = lowerCore m j * uniform (jumpLength m) := by
  unfold lowerCore
  rw [Finset.prod_Ico_succ_top hj]
  ring

lemma lowerCore_comp (m j : ℕ) :
    (lowerCore m j).comp (X^2) =
      (numB j).comp (X^2) * tailFactor m (j+1) := by
  unfold lowerCore tailFactor
  rw [mul_comp, prod_comp]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [jump_geometric]
  simp only [uniform, Polynomial.sum_comp, pow_comp, X_comp, ← pow_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Nat.mul_comm]

lemma evenCore_blocks (m j : ℕ) (hj : j<m) (he : Even j) :
    sourceBlock m j = (1+X^2)*evenCore m j ∧
    sourceBlock m (j+1) = (1+X)^2*evenCore m j := by
  have hjump : jump j = 1+X^2 := by
    obtain ⟨a,ha⟩ := he
    have h : j=2*a := by omega
    rw [h,jump_even_index]
  have hnum : numB (j+1)=numB j := by
    obtain ⟨a,ha⟩ := he
    have h : j=2*a := by omega
    rw [h,numB_odd]
  constructor
  · unfold evenCore sourceBlock
    rw [lowerCore_comp, tailFactor_step m j hj, hjump]
    ring
  · unfold evenCore sourceBlock
    rw [lowerCore_comp,hnum,show 2*(j+1)=2*j+2 by omega,pow_add]
    ring

/-- The lower-scale core is an ordinary (not sparse) uniform product.
The PC dimension is increased by one per factor and its center is exact. -/
theorem lowerCore_properties (j m : ℕ) (hj : 2≤j) (he : Even j)
    (hjm : j+1≤m) (hpc : PowerConcave (2*(j : ℤ)-1) (numB j)) :
    HasShape (lowerCore m j) (center (2*m)-(j+1)) ∧
      0 < (lowerCore m j).coeff 0 ∧
      PowerConcave ((m : ℤ)+(j : ℤ)-2) (lowerCore m j) := by
  induction m, hjm using Nat.le_induction with
  | base =>
    have hcore : lowerCore (j+1) j = numB j := by simp [lowerCore]
    have hcenter := center_step j
    rw [jumpLength_of_even j he] at hcenter
    have hdouble := center_double j
    have hd : center (2*(j+1))-(j+1)=2*center j := by
      rw [show 2*(j+1)=2*j+2 by omega]
      omega
    rw [hcore,hd]
    refine ⟨numB_shape j hj, numB_coeff_pos j hj 0 (by omega), ?_⟩
    convert hpc using 1 <;> push_cast <;> ring
  | succ m hm ih =>
    obtain ⟨hs,h0,hp⟩ := ih
    have hl := jumpLength_pos m
    have hsh := uniform_product_shape (lowerCore m j)
      (center (2*m)-(j+1)) (jumpLength m) (by omega) hs h0
    have hz : 0 < (lowerCore m j * uniform (jumpLength m)).coeff 0 := by
      rw [mul_coeff_zero,uniform_coeff,if_pos hl,mul_one]
      exact h0
    have hnext := uniform_preserves_powerConcave (lowerCore m j)
      (center (2*m)-(j+1)) (jumpLength m) ((m : ℤ)+(j : ℤ)-2)
      (by omega) (by omega) hs h0 hp
    have hcenter := center_step m
    have hdouble := center_double m
    have hdeg : center (2*(m+1))-(j+1) =
        (center (2*m)-(j+1))+jumpLength m-1 := by
      rw [show 2*(m+1)=2*m+2 by omega]
      omega
    rw [lowerCore_step m j hm,hdeg]
    refine ⟨hsh,hz,?_⟩
    convert hnext using 1 <;> push_cast <;> ring

/-- The full even core has a common parameter 2m in its growth bound.
Unlike its PC parameter this is independent of the block index j. -/
theorem evenCore_properties (m j : ℕ) (hj : 2≤j) (hjm : j<m) (he : Even j)
    (hpc : PowerConcave (2*(j : ℤ)-1) (numB j)) :
    HasShape (evenCore m j) (2*center (2*m)-2) ∧
      Growth (2*(m : ℤ)) (evenCore m j) := by
  obtain ⟨hs,h0,hp⟩ := lowerCore_properties j m hj he (by omega) hpc
  have hbase := growth_of_pc ((m : ℤ)+(j : ℤ)-2) (lowerCore m j)
    (center (2*m)-(j+1)) (by omega) hs h0 hp
  have hshape := binomial_comp_square_shape (lowerCore m j)
    (center (2*m)-(j+1)) (2*j) (by omega) hs
  have hdouble := center_double m
  have hd : 2*(center (2*m)-(j+1))+2*j=2*center (2*m)-2 := by omega
  have hr : 2*j-1+1=2*j := by omega
  have hg := refinement_growth (lowerCore m j) ((m : ℤ)+(j : ℤ)-2+1)
    (2*(m : ℤ)) (2*j-1) hs.nonneg hbase (by omega) (by omega)
  rw [hr] at hg
  rw [hd] at hshape
  exact ⟨hshape,hg⟩

/-- At an even advance the actual source block grows by at least
(1 + k/(m+k)). The statement is integral and includes every positive
coefficient up to the original source center. -/
theorem even_block_contraction (m j k : ℕ)
    (hj : 2≤j) (hjm : j<m) (he : Even j) (hk : 1≤k)
    (hkc : k≤center (2*m))
    (hpc : PowerConcave (2*(j : ℤ)-1) (numB j)) :
    ((m : ℤ)+2*(k : ℤ))*(sourceBlock m j).coeff k ≤
      ((m : ℤ)+(k : ℤ))*(sourceBlock m (j+1)).coeff k := by
  let H := evenCore m j
  obtain ⟨hs,hg⟩ := evenCore_properties m j hj hjm he hpc
  obtain ⟨hb,hbnext⟩ := evenCore_blocks m j hjm he
  change sourceBlock m j = (1+X^2)*H at hb
  change sourceBlock m (j+1) = (1+X)^2*H at hbnext
  have hupper : (sourceBlock m j).coeff k ≤ H.coeff k+H.coeff (k-1) := by
    rw [hb,add_mul,one_mul,coeff_add,coeff_X_pow_mul']
    split_ifs with h
    · have hmono : H.coeff (k-2) ≤ H.coeff (k-1) := by
        have hh := hs.mono (k-2) (by omega)
        rwa [show k-2+1=k-1 by omega] at hh
      exact add_le_add_left hmono _
    · exact add_le_add_left (hs.nonneg (k-1)) _
  have hX : (X*H).coeff k=H.coeff (k-1) := by
    cases k with
    | zero => omega
    | succ k => simp [coeff_X_mul]
  have hdiff : (sourceBlock m (j+1)).coeff k =
      (sourceBlock m j).coeff k+2*H.coeff (k-1) := by
    rw [hbnext,hb,show (1+X : ℤ[X])^2*H =
      (1+X^2)*H + C (2 : ℤ)*(X*H) by simp; ring,
      coeff_add,coeff_C_mul,hX]
  have hh := hg (k-1)
  have he1 : k-1+1=k := by omega
  have he2 : ((k-1 : ℕ) : ℤ)=(k : ℤ)-1 := by omega
  rw [he1,he2] at hh
  have hscaled := mul_le_mul_of_nonneg_left hupper (show 0≤(k : ℤ) by positivity)
  have hbase : (k : ℤ)*(sourceBlock m j).coeff k ≤
      (2*(m : ℤ)+2*(k : ℤ))*H.coeff (k-1) := by
    change (k : ℤ)*H.coeff k ≤
      (2*(m : ℤ)+(k : ℤ)-1)*H.coeff (k-1) at hh
    nlinarith only [hscaled,hh,hs.nonneg (k-1)]
  have heq := congrArg (fun z : ℤ => ((m : ℤ)+(k : ℤ))*z) hdiff
  nlinarith only [heq,hbase]

/-- An iterated estimate over arbitrarily many lower blocks, with no
assumption on their own power-concavity. Only the existing half-source
double-PC induction hypotheses at the even block indices are used. -/
theorem block_exponential (m j k t : ℕ) (hj : 2≤j) (he : Even j)
    (ht : j+2*t≤m) (hk : 1≤k) (hkc : k≤center (2*m))
    (hpc : ∀ i : ℕ, 2≤i → i<m → Even i →
      PowerConcave (2*(i : ℤ)-1) (numB i)) :
    ((m : ℤ)+2*(k : ℤ))^t*(sourceBlock m j).coeff k ≤
      ((m : ℤ)+(k : ℤ))^t*(sourceBlock m (j+2*t)).coeff k := by
  let a : ℤ := (m : ℤ)+2*(k : ℤ)
  let b : ℤ := (m : ℤ)+(k : ℤ)
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  change a^t*(sourceBlock m j).coeff k ≤ b^t*(sourceBlock m (j+2*t)).coeff k
  induction t with
  | zero => simp
  | succ t ih =>
    let i := j+2*t
    have hi : i<m := by dsimp [i]; omega
    have hi2 : 2≤i := by dsimp [i]; omega
    have hie : Even i := by
      obtain ⟨u,hu⟩ := he
      refine ⟨u+t,?_⟩
      dsimp [i]
      omega
    have hlocal := even_block_contraction m i k hi2 hi hie hk hkc
      (hpc i hi2 hi hie)
    have hmono := sourceBlock_mono m (i+1) (by dsimp [i]; omega) k
    have hstep : a*(sourceBlock m i).coeff k ≤ b*(sourceBlock m (i+2)).coeff k := by
      exact hlocal.trans (mul_le_mul_of_nonneg_left (by
        simpa only [show i+1+1=i+2 by omega] using hmono) hb)
    have hind := ih (by omega)
    change a^t*(sourceBlock m j).coeff k ≤ b^t*(sourceBlock m i).coeff k at hind
    have hindex : j+2*(t+1)=i+2 := by dsimp [i]; omega
    rw [hindex]
    calc
      a^(t+1)*(sourceBlock m j).coeff k =
          a*(a^t*(sourceBlock m j).coeff k) := by rw [pow_succ]; ring
      _ ≤ a*(b^t*(sourceBlock m i).coeff k) := mul_le_mul_of_nonneg_left hind ha
      _ = b^t*(a*(sourceBlock m i).coeff k) := by ring
      _ ≤ b^t*(b*(sourceBlock m (i+2)).coeff k) :=
        mul_le_mul_of_nonneg_left hstep (pow_nonneg hb _)
      _ = b^(t+1)*(sourceBlock m (i+2)).coeff k := by rw [pow_succ]; ring

#print axioms even_block_contraction
#print axioms block_exponential

end Swarm.BBFM7.BlockContraction
