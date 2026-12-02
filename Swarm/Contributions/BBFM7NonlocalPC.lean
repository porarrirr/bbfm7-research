import BBFM.Binary.LogConcavity.PowerConcavityReflection

open BinaryResearch

namespace Swarm.BBFM7.NonlocalPC

def diff (f : ℤ → ℤ) (i : ℤ) : ℤ := f (i+1)-f i

def Cross (f : ℤ → ℤ) : Prop :=
  ∀ i j : ℤ, i≤j → f i*f (j+1)≤f (i+1)*f j

/-- Nonlocal PC defect, whose adjacent case is the usual PC defect. -/
def defect (p : ℤ) (f : ℤ → ℤ) (i j : ℤ) : ℤ :=
  p*(f (i+1)*f j-f i*f (j+1))-(j-i)*diff f i*diff f j

lemma defect_self (p : ℤ) (f : ℤ → ℤ) (i : ℤ) : defect p f i i=0 := by
  unfold defect
  ring

lemma defect_swap (p : ℤ) (f : ℤ → ℤ) (i j : ℤ) :
    defect p f j i= -defect p f i j := by
  unfold defect
  ring

/-- Discrete telescoping identity, valid even for signed sequences. -/
theorem defect_trans (p : ℤ) (f : ℤ → ℤ) (i t j : ℤ) :
    diff f t*defect p f i j =
      diff f j*defect p f i t+diff f i*defect p f t j := by
  unfold defect diff
  ring

lemma adjacent_defect (p : ℤ) (f : ℤ → ℤ)
    (hpc : ∀ z, PowerConcaveAt p (f (z-1)) (f z) (f (z+1)))
    (i : ℤ) : 0≤defect p f i (i+1) := by
  have h := hpc (i+1)
  rw [show i+1-1=i by ring] at h
  unfold PowerConcaveAt at h
  unfold defect diff
  nlinarith only [h]

/-- A positive run telescopes its adjacent PC inequalities without division. -/
theorem strict_run_defect (p : ℤ) (f : ℤ → ℤ)
    (hpc : ∀ z, PowerConcaveAt p (f (z-1)) (f z) (f (z+1)))
    (i : ℤ) (n : ℕ) (hs : ∀ t : ℤ, i ≤ t → t ≤ i + n → 0 < diff f t) :
    0≤defect p f i (i+n) := by
  induction n with
  | zero => simp only [Nat.cast_zero,add_zero,defect_self,le_refl]
  | succ n ih =>
    have hp := ih (fun t ht ht' => hs t ht (by omega))
    have hmid := hs (i+n) (by omega) (by omega)
    have hlast := hs (i+n+1) (by omega) (by omega)
    have hfirst := hs i (by omega) (by omega)
    have ha := adjacent_defect p f hpc (i+n)
    have hm : 0≤diff f (i+n)*defect p f i (i+n+1) := by
      rw [defect_trans p f i (i+n) (i+n+1)]
      exact add_nonneg (mul_nonneg hlast.le hp) (mul_nonneg hfirst.le ha)
    have he : 0≤defect p f i (i+n+1) := nonneg_of_mul_nonneg_right hm hmid
    simpa only [Nat.cast_succ,show i+((n:ℤ)+1)=i+n+1 by ring] using he

/-- Cross-ratio monotonicity forbids a gap or a nonincrease between two
strictly increasing endpoints. -/
lemma positive_run (f : ℤ → ℤ) (hn : ∀ z, 0≤f z) (hc : Cross f)
    (i j : ℤ) (hi : 0<diff f i) (hj : 0<diff f j) :
    ∀ n : ℕ, i+n≤j → 0<diff f (i+n) := by
  intro n
  induction n with
  | zero => intro _; simpa using hi
  | succ n ih =>
    intro hnj
    have hprev := ih (by omega)
    have he : i+((n+1:ℕ):ℤ)=i+n+1 := by omega
    rw [he]
    have hp : 0<f (i+n+1) := by
      unfold diff at hprev
      have h := hn (i+n)
      omega
    have h := hc (i+n+1) j (by omega)
    by_contra! hb
    have h₁ := mul_pos hp hj
    have h₂ := mul_nonneg (hn j) (show 0≤ -diff f (i+n+1) by omega)
    unfold diff at h₁ h₂
    nlinarith only [h,h₁,h₂]

lemma positive_endpoints_defect (p : ℤ) (f : ℤ → ℤ)
    (hn : ∀ z, 0≤f z) (hc : Cross f)
    (hpc : ∀ z, PowerConcaveAt p (f (z-1)) (f z) (f (z+1)))
    (i j : ℤ) (hij : i≤j) (hi : 0<diff f i) (hj : 0<diff f j) :
    0≤defect p f i j := by
  let n := (j-i).toNat
  have hnj : i+(n:ℤ)=j := by dsimp [n]; omega
  have h := strict_run_defect p f hpc i n (by
    intro t ht ht'
    let m := (t-i).toNat
    have hmt : i+(m:ℤ)=t := by dsimp [m]; omega
    have hp := positive_run f hn hc i j hi hj m (by omega)
    rw [hmt] at hp
    exact hp)
  rw [hnj] at h
  exact h

lemma reverse_cross (f : ℤ → ℤ) (hc : Cross f) :
    Cross (fun z => f (-z)) := by
  intro i j hij
  have h := hc (-j-1) (-i-1) (by omega)
  simpa only [show -j-1+1=-j by ring,show -i-1+1=-i by ring,
    show -(j+1)=-j-1 by ring,show -(i+1)=-i-1 by ring,mul_comm] using h

lemma reverse_pc (p : ℤ) (f : ℤ → ℤ)
    (hpc : ∀ z, PowerConcaveAt p (f (z-1)) (f z) (f (z+1))) :
    ∀ z, PowerConcaveAt p (f (-(z-1))) (f (-z)) (f (-(z+1))) := by
  intro z
  rw [show -(z-1)=-z+1 by ring,show -(z+1)=-z-1 by ring]
  exact (powerConcaveAt_reverse _ _ _ _).mp (hpc (-z))

lemma reverse_diff (f : ℤ → ℤ) (i : ℤ) :
    diff (fun z => f (-z)) (-i-1)= -diff f i := by
  unfold diff
  simp only [show -(-i-1+1)=i by ring,show -(-i-1)=i+1 by ring]
  ring

lemma reverse_defect (p : ℤ) (f : ℤ → ℤ) (i j : ℤ) :
    defect p (fun z => f (-z)) (-j-1) (-i-1)=defect p f i j := by
  unfold defect
  rw [reverse_diff,reverse_diff]
  simp only [show -(-j-1+1)=j by ring,show -(-j-1)=j+1 by ring,
    show -(-i-1+1)=i by ring,show -(-i-1)=i+1 by ring]
  ring

/-- Full nonlocal power-concavity on a nonnegative zero-extended sequence.
No symmetry or monotonicity of the whole sequence is required. -/
theorem nonlocal_nonneg (p : ℤ) (f : ℤ → ℤ) (hp : 0≤p)
    (hn : ∀ z, 0≤f z) (hc : Cross f)
    (hpc : ∀ z, PowerConcaveAt p (f (z-1)) (f z) (f (z+1)))
    (i j : ℤ) (hij : i≤j) : 0≤defect p f i j := by
  by_cases hprod : diff f i*diff f j≤0
  · have h₁ := mul_nonneg hp (sub_nonneg.mpr (hc i j hij))
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hij) hprod
    unfold defect
    nlinarith only [h₁,h₂]
  · rcases (mul_pos_iff.mp (lt_of_not_ge hprod)) with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · exact positive_endpoints_defect p f hn hc hpc i j hij hi hj
    · have hi' : 0<diff (fun z => f (-z)) (-j-1) := by rw [reverse_diff]; omega
      have hj' : 0<diff (fun z => f (-z)) (-i-1) := by rw [reverse_diff]; omega
      have h := positive_endpoints_defect p (fun z => f (-z)) (fun z => hn _)
        (reverse_cross f hc) (reverse_pc p f hpc) (-j-1) (-i-1) (by omega) hi' hj'
      rw [reverse_defect] at h
      exact h

end Swarm.BBFM7.NonlocalPC
