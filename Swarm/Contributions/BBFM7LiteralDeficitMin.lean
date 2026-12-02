import Swarm.Contributions.BBFM7LiteralDeficitClosure

/-! The literal componentwise minimum and full cell coverage of #422.
No acceptance bit or moment inequality is assumed in this endpoint. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.AdjointCarryTransport

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open OuterDependentMoments
open SourceDeficitPayment FiniteCarryResidual
open DirectedScalarReplay

noncomputable section
set_option maxHeartbeats 4000000

/-- Exactly the three quantities A, An, Ap in margin, not an alternate
algorithm. -/
def deficitMin (a b N : ℚ) (U : Option ℚ) : ℚ × ℚ × ℚ :=
  let rs := table a b
  let ds := (List.range 4).map (fun i => dominator rs N (i+1) 4 U)
  ds.foldl (fun (a,n,p) (x,y,z) => (min a x,min n y,min p z))
    (dominator rs N 1 4 U)

def cellDeficit (b i : ℕ) : ℚ × ℚ × ℚ :=
  deficitMin ((128+(i:ℚ))/256) ((129+(i:ℚ))/256) (band b).1 (band b).2

private def Below (x y z : ℝ) (p : ℚ × ℚ × ℚ) : Prop :=
  x≤(p.1:ℝ) ∧ y≤(p.2.1:ℝ) ∧ z≤(p.2.2:ℝ)

private theorem fold_min_below (x y z : ℝ) (ps : List (ℚ × ℚ × ℚ))
    (p : ℚ × ℚ × ℚ) (hp : Below x y z p)
    (hs : ∀ q∈ps,Below x y z q) :
    Below x y z
      (ps.foldl (fun (a,n,p) (x,y,z) => (min a x,min n y,min p z)) p) := by
  induction ps generalizing p with
  | nil => exact hp
  | cons q qs ih =>
    rcases p with ⟨a,n,p⟩
    rcases q with ⟨b,m,q⟩
    obtain ⟨h1,h2,h3⟩ := hp
    obtain ⟨h4,h5,h6⟩ := hs (b,m,q) (by simp)
    apply ih
    · unfold Below
      push_cast [Rat.cast_min]
      exact ⟨le_min h1 h4,le_min h2 h5,le_min h3 h6⟩
    · intro u hu
      exact hs u (by simp [hu])

theorem actual_min_dominator (m pivot : ℕ) (lam u : ℝ)
    (a b N : ℚ) (U : Option ℚ)
    (hl : 0<lam) (hl8 : lam≤1/8)
    (hpiv : lam*(2:ℝ)^pivot=u) (hu0 : 1/2<u) (hu1 : u≤1)
    (ha : 0<a) (hb : b≤1) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ))
    (hN : 128≤N) (hN' : (N:ℝ)≤(m:ℝ)*lam)
    (hU : ∀ U0, U=some U0 → (m:ℝ)*lam≤(U0:ℝ) ∧ U0≤400) :
    let q := deficitMin a b N U
    let D := Nat.log 2 m+1
    let z := Real.exp (-lam)
    let v := deficitScale U ((m:ℝ)*lam)
    actualNorm D m z (fun l => lam*meanLoss D z l-4)/v≤(q.1:ℝ) ∧
    jointExpect D m m 0 z (fun l => max 0 (lam*meanLoss D z l-4))/v≤(q.2.1:ℝ) ∧
    actualNorm D m z (fun l => max 0 (lam*meanLoss D z l-4))/v≤(q.2.2:ℝ) := by
  dsimp only
  unfold deficitMin
  apply fold_min_below
  · exact actual_cell_dominator m pivot 1 lam u a b N U hl hl8 hpiv hu0 hu1
      ha hb hau hub hN hN' hU (by decide) (by decide)
  · intro q hq
    rcases List.mem_map.mp hq with ⟨i,hi,rfl⟩
    have hi' := List.mem_range.mp hi
    exact actual_cell_dominator m pivot (i+1) lam u a b N U hl hl8 hpiv hu0 hu1
      ha hb hau hub hN hN' hU (by omega) (by omega)

lemma pow_ge_succ (n : ℕ) : (n:ℝ)+1≤(2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ)≤2)
    linarith only [h,(show (0:ℝ)≤(n:ℝ) by exact_mod_cast Nat.zero_le n)]

theorem pivot_exists_small (lam : ℝ) (hl : 0<lam) (hl8 : lam≤1/8) :
    ∃ pivot : ℕ, 1/2<lam*(2:ℝ)^pivot ∧ lam*(2:ℝ)^pivot≤1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/lam)
  have h1 := (div_lt_iff₀ hl).mp hn
  have h2 := mul_le_mul_of_nonneg_left (pow_ge_succ n) hl.le
  have hlarge : 1<lam*(2:ℝ)^n := by nlinarith only [h1,h2,hl]
  have go : ∀ n : ℕ, 1<lam*(2:ℝ)^n →
      ∃ pivot : ℕ, 1/2<lam*(2:ℝ)^pivot ∧ lam*(2:ℝ)^pivot≤1 := by
    intro n
    induction n with
    | zero =>
      intro h
      simp only [pow_zero,mul_one] at h
      linarith only [h,hl8]
    | succ n ih =>
      intro h
      by_cases hh : lam*(2:ℝ)^n≤1
      · rw [pow_succ] at h
        exact ⟨n,by nlinarith only [h],hh⟩
      · exact ih (lt_of_not_ge hh)
  exact go n hlarge

theorem band_cover (n : ℝ) (hn : 128≤n) :
    ∃ b<4, ((band b).1:ℝ)≤n ∧
      (∀ U, (band b).2=some U → n≤(U:ℝ) ∧ U≤400) := by
  by_cases h1 : n≤144
  · refine ⟨0,by decide,by simpa [band] using hn,?_⟩
    intro U h
    simp [band] at h
    subst U
    exact ⟨by exact_mod_cast h1,by norm_num⟩
  by_cases h2 : n≤208
  · refine ⟨1,by decide,by norm_num [band]; linarith,?_⟩
    intro U h
    simp [band] at h
    subst U
    exact ⟨by exact_mod_cast h2,by norm_num⟩
  by_cases h3 : n≤400
  · refine ⟨2,by decide,by norm_num [band]; linarith,?_⟩
    intro U h
    simp [band] at h
    subst U
    exact ⟨by exact_mod_cast h3,by norm_num⟩
  · refine ⟨3,by decide,by norm_num [band]; linarith,?_⟩
    intro U h
    simp [band] at h

lemma actual_scaled_mean (D m : ℕ) (z scale : ℝ)
    (hz : 0≤z) (f : (ℕ → ℕ) → ℝ) :
    jointExpect D m m 0 z (fun l => f l/scale)=
      jointExpect D m m 0 z f/scale := by
  have he : (fun l => f l/scale)=(fun l => scale⁻¹*f l) := by
    funext l
    rw [div_eq_mul_inv,mul_comm]
  rw [he,joint_scale D m m 0 le_rfl z hz]
  ring

lemma actual_scaled_square (D m : ℕ) (z scale A : ℝ)
    (hz : 0≤z) (hs : 0<scale) (f : (ℕ → ℕ) → ℝ)
    (h : actualNorm D m z f/scale≤A) :
    jointExpect D m m 0 z (fun l => (f l/scale)^2)≤A^2 := by
  have he : (fun l => f l/scale)=(fun l => scale⁻¹*f l) := by
    funext l
    rw [div_eq_mul_inv,mul_comm]
  have hnorm : actualNorm D m z (fun l => f l/scale)=actualNorm D m z f/scale := by
    rw [he,actualNorm_scale D m z hz _ (inv_nonneg.mpr hs.le)]
    ring
  have hbound := pow_le_pow_left₀ (show 0≤actualNorm D m z (fun l => f l/scale) from
    Real.sqrt_nonneg _) (hnorm.trans_le h) 2
  unfold actualNorm at hbound
  rw [Real.sq_sqrt (joint_nonneg_all D m m 0 le_rfl z hz _ (fun _ => sq_nonneg _))] at hbound
  exact hbound

lemma deficitScale_pos (U : Option ℚ) (n : ℝ) (hn : 0<n) :
    0<deficitScale U n := by
  cases U <;> simp [deficitScale,Real.sqrt_pos.2 hn]

/-- Full 512-cell parameter coverage of the actual three signed
deficit payoffs, including the first and second moments used by the
signed Fourier integral. The certificate still has to establish
angular/quadrature soundness and the remaining positive margin.

This conclusion contains no hdom, hres, hF, hH, moment, guard,
or accepted-cell hypothesis. It concerns the actual source law. -/
theorem actual_deficit_all_cells (m : ℕ) (lam : ℝ) (hl : 0<lam) (hl8 : lam≤1/8)
    (hn : 128≤(m:ℝ)*lam) :
    ∃ b i pivot : ℕ, b<4 ∧ i<128 ∧
      1/2<lam*(2:ℝ)^pivot ∧ lam*(2:ℝ)^pivot≤1 ∧
      (((128+(i:ℚ))/256:ℚ):ℝ)≤lam*(2:ℝ)^pivot ∧
      lam*(2:ℝ)^pivot≤(((129+(i:ℚ))/256:ℚ):ℝ) ∧
      ((band b).1:ℝ)≤(m:ℝ)*lam ∧
      (∀ U, (band b).2=some U → (m:ℝ)*lam≤(U:ℝ) ∧ U≤400) ∧
      let D := Nat.log 2 m+1
      let z := Real.exp (-lam)
      let scale := deficitScale (band b).2 ((m:ℝ)*lam)
      let q := cellDeficit b i
      jointExpect D m m 0 z (fun l => ((lam*meanLoss D z l-4)/scale)^2)≤(q.1:ℝ)^2 ∧
      jointExpect D m m 0 z (fun l => max 0 (lam*meanLoss D z l-4)/scale)≤(q.2.1:ℝ) ∧
      jointExpect D m m 0 z (fun l => (max 0 (lam*meanLoss D z l-4)/scale)^2)≤(q.2.2:ℝ)^2 := by
  obtain ⟨pivot,hp0,hp1⟩ := pivot_exists_small lam hl hl8
  let u := lam*(2:ℝ)^pivot
  obtain ⟨i,hi,ha,hb⟩ := pivot_cell u hp0.le hp1
  obtain ⟨b,hb4,hN,hU⟩ := band_cover ((m:ℝ)*lam) hn
  have hN0 : 128≤(band b).1 := by interval_cases b <;> norm_num [band]
  have hapos : 0<((128+(i:ℚ))/256) := by
    have hi0 : (0:ℚ) ≤ i := by exact_mod_cast Nat.zero_le i
    linarith only [hi0]
  have hble : ((129+(i:ℚ))/256)≤1 := by
    have h : (i:ℚ)≤127 := by exact_mod_cast (show i≤127 by omega)
    linarith only [h]
  have h := actual_min_dominator m pivot lam u ((128+(i:ℚ))/256)
    ((129+(i:ℚ))/256) (band b).1 (band b).2 hl hl8 rfl hp0 hp1
    hapos hble ha hb hN0 hN hU
  dsimp only at h
  let D := Nat.log 2 m+1
  let z := Real.exp (-lam)
  let scale := deficitScale (band b).2 ((m:ℝ)*lam)
  let f := fun l => lam*meanLoss D z l-4
  let g := fun l => max 0 (lam*meanLoss D z l-4)
  have hz : 0≤z := (Real.exp_pos _).le
  have hs : 0<scale := deficitScale_pos _ _ (by linarith only [hn])
  refine ⟨b,i,pivot,hb4,hi,hp0,hp1,ha,hb,hN,hU,?_,?_,?_⟩
  · exact actual_scaled_square D m z scale _ hz hs f h.1
  · rw [actual_scaled_mean D m z scale hz g]
    exact h.2.1
  · exact actual_scaled_square D m z scale _ hz hs g h.2.2

#print axioms actual_min_dominator
#print axioms actual_deficit_all_cells

end
end Swarm.BBFM7.AdjointCarryTransport
