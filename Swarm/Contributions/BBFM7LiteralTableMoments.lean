import Swarm.Contributions.BBFM7LiteralRowTransport

/-! Global relative-layer transport for the literal binary numerator.
All fine and coarse layers outside the 19 relative table rows are
paid analytically; no assumption of finite row depth beyond exhaustion. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.LiteralTableMoments

open ReferenceVariance
open RetainedFourier RetainedFourier.SignedError
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open OuterReferenceMoments OuterUnconditionalCurvature ActualSignedArc128
open DirectedScalarReplay LiteralRowTransport

noncomputable section

lemma split_sum (f : ℕ → ℝ) (a b : ℕ) :
    ∑ i ∈ range (a+b), f i =
      (∑ i ∈ range a, f i)+(∑ i ∈ range b, f (a+i)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    ring

lemma fine_power_sum (l : ℝ) (hl : 0 ≤ l) (q d : ℕ) (hq : 1 ≤ q) :
    (∑ i ∈ range d, (l*(2:ℝ)^i)^q) ≤
      (l*(2:ℝ)^d)^q/((2:ℝ)^q-1) := by
  have hq2 : (2:ℝ) ≤ (2:ℝ)^q := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hq)
  have hp : 0 < (2:ℝ)^q-1 := by linarith
  apply (le_div_iff₀ hp).2
  induction d with
  | zero => simp; positivity
  | succ d ih =>
    rw [Finset.sum_range_succ,pow_succ]
    have he : (l*((2:ℝ)^d*2))^q = (l*(2:ℝ)^d)^q*(2:ℝ)^q := by
      rw [← mul_assoc,mul_pow]
    rw [he]
    nlinarith only [ih]

lemma exp64_bound : Real.exp (-(64:ℝ)) ≤ (3/8:ℝ)^64 := by
  have he : Real.exp (-(64:ℝ)) = (Real.exp (-1))^64 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_upper _

lemma coarse_start_bound (t : ℝ) (ht : 64 ≤ t) (q : ℕ) (hq : q ≤ 3) :
    t^q*Real.exp (-t) ≤ (64:ℝ)^q*(3/8:ℝ)^64 := by
  let x := (t-64)/3
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have h1 : t ≤ 64*Real.exp x := by
    have h := Real.add_one_le_exp x
    dsimp [x] at h
    nlinarith only [h,ht]
  have hh := pow_le_pow_left₀ (show 0 ≤ t by linarith) h1 q
  rw [mul_pow,← Real.exp_nat_mul] at hh
  have hprod := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-t)).le
  rw [mul_assoc,← Real.exp_add] at hprod
  have hqR : (q:ℝ) ≤ 3 := by exact_mod_cast hq
  have hxq := mul_le_mul_of_nonneg_right hqR hx
  have h3x : 3*x = t-64 := by dsimp [x]; ring
  have he : (q:ℝ)*x-t ≤ -64 := by nlinarith only [hxq,h3x]
  exact hprod.trans (mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr he).trans exp64_bound) (by positivity))

lemma coarse_ratio (t : ℝ) (ht : 64 ≤ t) (q : ℕ) (hq : q ≤ 3) :
    (2*t)^q*Real.exp (-(2*t)) ≤ (1/2)*(t^q*Real.exp (-t)) := by
  have h2 : (2:ℝ)^q ≤ 8 := by
    calc (2:ℝ)^q ≤ (2:ℝ)^3 := pow_le_pow_right₀ (by norm_num) hq
    _ = 8 := by norm_num
  have he : Real.exp (-t) ≤ 1/16 :=
    ((Real.exp_le_exp.mpr (by linarith : -t ≤ -64)).trans exp64_bound).trans (by norm_num)
  have hb : (2:ℝ)^q*Real.exp (-t) ≤ 1/2 := by
    have h := mul_le_mul h2 he (Real.exp_pos _).le (by norm_num : (0:ℝ)≤8)
    linarith only [h]
  rw [mul_pow,exp_double_neg]
  have hp : ((2:ℝ)^q*Real.exp (-t))*(t^q*Real.exp (-t)) ≤
      (1/2)*(t^q*Real.exp (-t)) :=
    mul_le_mul_of_nonneg_right hb
      (mul_nonneg (pow_nonneg (by linarith : 0≤t) q) (Real.exp_pos _).le)
  nlinarith only [hp]

lemma coarse_sum (t : ℝ) (ht : 64 ≤ t) (q d : ℕ) (hq : q ≤ 3) :
    (∑ i ∈ range d, (t*(2:ℝ)^i)^q*Real.exp (-(t*(2:ℝ)^i))) ≤
      2*(t^q*Real.exp (-t)) := by
  induction d generalizing t with
  | zero =>
    simp only [Finset.sum_range_zero]
    positivity
  | succ d ih =>
    rw [show d+1=1+d by omega,split_sum _ 1 d]
    simp only [Finset.sum_range_one,pow_zero,mul_one]
    have he : (∑ i ∈ range d, (t*(2:ℝ)^(1+i))^q*Real.exp (-(t*(2:ℝ)^(1+i)))) =
        ∑ i ∈ range d, ((2*t)*(2:ℝ)^i)^q*Real.exp (-((2*t)*(2:ℝ)^i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add,pow_one]
      congr 2 <;> ring
    rw [he]
    have h := ih (2*t) (by linarith)
    have h' := coarse_ratio t ht q hq
    linarith only [h,h']

lemma pivot_layer_eq (lam u : ℝ) (p i : ℕ)
    (hpiv : lam*(2:ℝ)^p = u) (hi : p ≤ i+12) :
    lam*(2:ℝ)^i = u*(2:ℝ)^(i+12-p)/4096 := by
  let j := i+12-p
  have he : i+12=p+j := by dsimp [j]; omega
  calc
    _ = lam*(2:ℝ)^(i+12)/4096 := by rw [pow_add]; norm_num; ring
    _ = _ := by
      change lam*(2:ℝ)^(i+12)/4096 = u*(2:ℝ)^j/4096
      rw [he,pow_add,← mul_assoc,hpiv]

theorem pivot_exists (lam : ℝ) (hl : 0 < lam) (hl8 : lam ≤ 1/8) :
    ∃ p : ℕ, 3 ≤ p ∧ 1/2 < lam*(2:ℝ)^p ∧ lam*(2:ℝ)^p ≤ 1 := by
  have hpow (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      have h : 0 ≤ (n:ℝ) := by positivity
      linarith only [ih,h]
  obtain ⟨n,hn⟩ := exists_nat_gt ((1/2:ℝ)/lam)
  have hbig : (1/2:ℝ) < lam*(2:ℝ)^n := by
    have hh := (div_lt_iff₀ hl).mp hn
    have h := mul_le_mul_of_nonneg_right (hpow n) hl.le
    nlinarith only [hh,h]
  let P : ℕ → Prop := fun n => (1/2:ℝ) < lam*(2:ℝ)^n
  have hex : ∃ n, P n := ⟨n,hbig⟩
  let _ : DecidablePred P := Classical.decPred P
  let p := Nat.find hex
  have hp : P p := Nat.find_spec hex
  have hp3 : 3 ≤ p := by
    by_contra! h
    have ht : (2:ℝ)^p ≤ 4 := by interval_cases p <;> norm_num
    have hlt := mul_le_mul_of_nonneg_left ht hl.le
    dsimp [P] at hp
    linarith only [hp,hlt,hl8]
  have hm : ¬ P (p-1) := Nat.find_min hex (show p-1 < p by omega)
  have hm' : lam*(2:ℝ)^(p-1) ≤ 1/2 := le_of_not_gt hm
  have he : p=(p-1)+1 := by omega
  refine ⟨p,hp3,hp,?_⟩
  conv_lhs => rw [he,pow_succ]
  linarith only [hm']

lemma pivot_depth (m p : ℕ) (lam u : ℝ) (hl : 0 < lam)
    (hN : 128 ≤ (m:ℝ)*lam) (hpiv : lam*(2:ℝ)^p=u)
    (hu : u ≤ 1) : p+7 ≤ Nat.log 2 m+1 := by
  have h : lam*(2:ℝ)^(p+6)=64*u := by
    rw [pow_add,← mul_assoc,hpiv]; norm_num; ring
  have hh : lam*(2:ℝ)^(p+6) ≤ lam*m := by linarith only [hN,h,hu]
  have hmR : (2:ℝ)^(p+6)≤(m:ℝ) := by
    by_contra! hbad
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left hbad hl)
  have hm : (2:ℕ)^(p+6) ≤ m := by exact_mod_cast hmR
  exact Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) hm)

/-- All 19 relative rows cover the middle exactly. The missing fine
rows when p<12 are harmless because G is nonnegative; the arbitrary
actual fine and coarse tails are paid by geometric sums. -/
theorem dyadic_table_upper (F G : ℕ → ℝ) (K : ℝ → ℝ)
    (p d q : ℕ) (lam u cf cc : ℝ)
    (hl : 0 < lam) (hpiv : lam*(2:ℝ)^p=u)
    (hu0 : 1/2 ≤ u) (hu1 : u ≤ 1)
    (hd : p+7 ≤ d) (hq : 1 ≤ q) (hq3 : q ≤ 3)
    (hcf : 0 ≤ cf) (hcc : 0 ≤ cc)
    (hF : ∀ i, F i=K (lam*(2:ℝ)^i))
    (hG : ∀ j < 19, 0 ≤ G j)
    (hmid : ∀ j < 19, K (u*(2:ℝ)^j/4096) ≤ G j)
    (hf : ∀ t, 0 ≤ t → K t ≤ cf*t^q)
    (hc : ∀ t, 64 ≤ t → K t ≤ cc*t^q*Real.exp (-t)) :
    (∑ i ∈ range d, F i) ≤
      (∑ j ∈ range 19, G j)+cf*(1/4096:ℝ)^q/((2:ℝ)^q-1)+
        2*cc*(64:ℝ)^q*(3/8:ℝ)^64 := by
  let f := p-12
  let h := p+7
  let j0 := f+12-p
  have hfh : f ≤ h := by dsimp [f,h]; omega
  have hj0 : j0+(h-f)=19 := by dsimp [f,h,j0]; omega
  have hsplit : d=f+(h-f)+(d-h) := by dsimp [f,h] at *; omega
  have hFine : (∑ i ∈ range f, F i) ≤
      cf*(1/4096:ℝ)^q/((2:ℝ)^q-1) := by
    by_cases hp : p < 12
    · have hf0 : f=0 := by dsimp [f]; omega
      rw [hf0,Finset.sum_range_zero]
      have hden : 0 < (2:ℝ)^q-1 := by
        have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hq
        norm_num at h
        linarith
      positivity
    · have hf12 : f+12=p := by dsimp [f]; omega
      have htf : lam*(2:ℝ)^f = u/4096 := by
        have he := pivot_layer_eq lam u p f hpiv (by omega)
        rw [hf12,Nat.sub_self,pow_zero,mul_one] at he
        exact he
      have h1 : (∑ i ∈ range f,F i) ≤ cf*(∑ i ∈ range f,(lam*(2:ℝ)^i)^q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [hF]
        exact hf _ (by positivity)
      have h2 := fine_power_sum lam hl.le q f hq
      rw [htf] at h2
      have hden : 0 < (2:ℝ)^q-1 := by
        have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hq
        norm_num at h
        linarith
      have h3 := pow_le_pow_left₀ (show 0≤u/4096 by linarith) (show u/4096≤(1/4096:ℝ) by linarith) q
      calc
        _ ≤ _ := h1
        _ ≤ cf*((u/4096)^q/((2:ℝ)^q-1)) := mul_le_mul_of_nonneg_left h2 hcf
        _ ≤ _ := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hcf) hden.le
  have hMid : (∑ i ∈ range (h-f),F (f+i)) ≤ ∑ j ∈ range 19,G j := by
    have h1 : (∑ i ∈ range (h-f),F (f+i)) ≤ ∑ i ∈ range (h-f),G (j0+i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have hj : j0+i < 19 := by omega
      have he : f+i+12-p=j0+i := by dsimp [j0,f] at *; omega
      rw [hF,pivot_layer_eq lam u p (f+i) hpiv (by dsimp [f]; omega),he]
      exact hmid _ hj
    have h2 := split_sum G j0 (h-f)
    rw [hj0] at h2
    have h3 : 0 ≤ ∑ j ∈ range j0,G j := by
      apply Finset.sum_nonneg
      intro j hj
      exact hG _ (by have := mem_range.mp hj; omega)
    linarith only [h1,h2,h3]
  have ht0 : 64 ≤ lam*(2:ℝ)^h := by
    dsimp [h]
    rw [pow_add,← mul_assoc,hpiv]
    norm_num
    linarith
  have hCoarse : (∑ i ∈ range (d-h),F (h+i)) ≤
      2*cc*(64:ℝ)^q*(3/8:ℝ)^64 := by
    let t := lam*(2:ℝ)^h
    have h1 : (∑ i ∈ range (d-h),F (h+i)) ≤
        cc*(∑ i ∈ range (d-h),(t*(2:ℝ)^i)^q*Real.exp (-(t*(2:ℝ)^i))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [hF,pow_add,← mul_assoc]
      have hpow : 1 ≤ (2:ℝ)^i := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.zero_le i))
      have hpos : 64 ≤ t*(2:ℝ)^i := by
        have h := mul_le_mul_of_nonneg_left hpow (show 0≤t by dsimp [t]; positivity)
        dsimp [t] at h
        linarith only [h,ht0]
      have hp := hc (t*(2:ℝ)^i) hpos
      linarith only [hp]
    have h2 := coarse_sum t ht0 q (d-h) hq3
    have h3 := coarse_start_bound t ht0 q hq3
    have h4 := mul_le_mul_of_nonneg_left h2 hcc
    have h5 := mul_le_mul_of_nonneg_left h3 hcc
    nlinarith only [h1,h4,h5]
  rw [hsplit,split_sum F (f+(h-f)) (d-h),split_sum F f (h-f),
    Nat.add_sub_of_le hfh]
  linarith only [hFine,hMid,hCoarse]

lemma KV_fine (t : ℝ) (ht : 0 ≤ t) : KV t ≤ (1/2)*t := by
  unfold KV
  nlinarith only [mul_le_mul_of_nonneg_left (v_le_quarter t) ht]
lemma KV_coarse (t : ℝ) (ht : 0 ≤ t) : KV t ≤ 2*t*Real.exp (-t) := by
  unfold KV
  exact mul_le_mul_of_nonneg_left (v_le_decay t) (by positivity)

lemma K3_nonneg (t : ℝ) (ht : 0≤t) : 0≤K3 t := by
  unfold K3
  exact mul_nonneg (sq_nonneg _) ((mul_nonneg (by norm_num) (c3_nonneg' t ht)).trans (le_max_left _ _))
lemma K4_nonneg (t : ℝ) (ht : 0≤t) : 0≤K4 t := by
  unfold K4
  exact mul_nonneg (pow_nonneg ht _) ((mul_nonneg (by norm_num) (c4_nonneg' t)).trans (le_max_left _ _))
lemma KV_nonneg (t : ℝ) (ht : 0≤t) : 0≤KV t := by
  unfold KV
  exact mul_nonneg (by positivity) (v_nonneg t ht)
lemma K3_fine (t : ℝ) (ht : 0 ≤ t) : K3 t ≤ 2*t^2 := by
  have h1 := (c3_le_v t ht).trans (v_le_quarter t)
  have h2 := (c3_le_v (2*t) (by positivity)).trans (v_le_quarter (2*t))
  have hm : max (2*c3 t) (8*c3 (2*t)) ≤ 2 := max_le (by linarith only [h1]) (by linarith only [h2])
  unfold K3
  nlinarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg t)]
lemma K4_fine (t : ℝ) (ht : 0 ≤ t) : K4 t ≤ 4*t^3 := by
  have h1 := (c4_le_v t ht).trans (v_le_quarter t)
  have h2 := (c4_le_v (2*t) (by positivity)).trans (v_le_quarter (2*t))
  have hm : max (2*c4 t) (16*c4 (2*t)) ≤ 4 := max_le (by linarith only [h1]) (by linarith only [h2])
  unfold K4
  nlinarith only [mul_le_mul_of_nonneg_left hm (pow_nonneg ht 3)]
lemma K3_coarse (t : ℝ) (ht : 0 ≤ t) : K3 t ≤ 8*t^2*Real.exp (-t) := by
  have h1 := (c3_le_v t ht).trans (v_le_decay t)
  have h2 := (c3_le_v (2*t) (by positivity)).trans
    ((v_le_decay (2*t)).trans (Real.exp_le_exp.mpr (neg_le_neg (by linarith : t ≤ 2*t))))
  have hm : max (2*c3 t) (8*c3 (2*t)) ≤ 8*Real.exp (-t) :=
    max_le (by linarith only [h1,Real.exp_pos (-t)]) (by linarith only [h2])
  unfold K3
  nlinarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg t)]
lemma K4_coarse (t : ℝ) (ht : 0 ≤ t) : K4 t ≤ 16*t^3*Real.exp (-t) := by
  have h1 := (c4_le_v t ht).trans (v_le_decay t)
  have h2 := (c4_le_v (2*t) (by positivity)).trans
    ((v_le_decay (2*t)).trans (Real.exp_le_exp.mpr (neg_le_neg (by linarith : t ≤ 2*t))))
  have hm : max (2*c4 t) (16*c4 (2*t)) ≤ 16*Real.exp (-t) :=
    max_le (by linarith only [h1,Real.exp_pos (-t)]) (by linarith only [h2])
  unfold K4
  nlinarith only [mul_le_mul_of_nonneg_left hm (pow_nonneg ht 3)]

def B3table (a b : ℚ) : ℚ := sumQ ((List.range 19).map (fun j => (row a b j).b3))+1/10^6
def B4table (a b : ℚ) : ℚ := sumQ ((List.range 19).map (fun j => (row a b j).b4))+1/10^6
def VupperTable (a b : ℚ) : ℚ :=
  sumQ ((List.range 19).map (fun j => up (2*(row a b j).tu*(row a b j).vh)))+1/8192+1/10^8
def VlowerTerm (a b N : ℚ) (j : ℕ) : ℚ :=
  down (2*(row a b j).tl*(row a b j).vl*(1-(row a b j).tu/N))
def VlowerTable (a b N : ℚ) : ℚ :=
  sumQ ((List.range 10).map (fun j => VlowerTerm a b N (9+j)))

lemma sumQ_aux (xs : List ℚ) (s : ℚ) :
    xs.foldl (·+·) s = s+xs.sum := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,List.sum_cons,ih]
    ring
lemma sumQ_eq (xs : List ℚ) : sumQ xs = xs.sum := by
  unfold sumQ
  rw [sumQ_aux,zero_add]
lemma sumQ_range (g : ℕ → ℚ) (d : ℕ) :
    (sumQ ((List.range d).map g):ℝ)=∑ i ∈ range d,(g i:ℝ) := by
  rw [sumQ_eq]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Rat.cast_add,ih,
      Finset.sum_range_succ]
    simp

/-- These are the exact constants in #422, not newly tuned pads. -/
theorem table_sums (a b : ℚ) (p d : ℕ) (lam u : ℝ)
    (ha : 0 ≤ a) (hau : (a:ℝ) ≤ u) (hub : u ≤ (b:ℝ))
    (hl : 0 < lam) (hpiv : lam*(2:ℝ)^p=u)
    (hu0 : 1/2 ≤ u) (hu1 : u ≤ 1) (hd : p+7 ≤ d) :
    (∑ i ∈ range d, KV (lam*(2:ℝ)^i)) ≤ (VupperTable a b:ℝ) ∧
    (∑ i ∈ range d, K3 (lam*(2:ℝ)^i)) ≤ (B3table a b:ℝ) ∧
    (∑ i ∈ range d, K4 (lam*(2:ℝ)^i)) ≤ (B4table a b:ℝ) := by
  have ht (j : ℕ) : 0 ≤ u*(2:ℝ)^j/4096 := by
    have : 0 ≤ u := by linarith
    positivity
  have hV (j : ℕ) : KV (u*(2:ℝ)^j/4096) ≤
      (up (2*(row a b j).tu*(row a b j).vh):ℝ) := by
    have hr := row_sound a b u j ha hau hub
    unfold KV
    apply le_trans _ (ru _)
    push_cast
    exact mul_le_mul (by linarith only [hr.le_tu] :
      2*(u*(2:ℝ)^j/4096) ≤ 2*((row a b j).tu:ℝ)) hr.le_vh
      (v_nonneg _ (ht j)) (by linarith only [hr.le_tu,ht j])
  have h3 (j : ℕ) := (row_sound a b u j ha hau hub).b3_le
  have h4 (j : ℕ) := (row_sound a b u j ha hau hub).b4_le
  have sV := dyadic_table_upper _ _ KV p d 1 lam u (1/2) 2 hl hpiv hu0 hu1 hd
    (by decide) (by decide) (by norm_num) (by norm_num) (fun _ => rfl)
    (fun j _ => (KV_nonneg _ (ht j)).trans (hV j)) (fun j _ => hV j)
    (fun t ht => by simpa using KV_fine t ht)
    (fun t ht => by simpa using KV_coarse t (by linarith))
  have s3 := dyadic_table_upper _ _ K3 p d 2 lam u 2 8 hl hpiv hu0 hu1 hd
    (by decide) (by decide) (by norm_num) (by norm_num) (fun _ => rfl)
    (fun j _ => (K3_nonneg _ (ht j)).trans (h3 j)) (fun j _ => h3 j)
    K3_fine (fun t ht => K3_coarse t (by linarith))
  have s4 := dyadic_table_upper _ _ K4 p d 3 lam u 4 16 hl hpiv hu0 hu1 hd
    (by decide) (by decide) (by norm_num) (by norm_num) (fun _ => rfl)
    (fun j _ => (K4_nonneg _ (ht j)).trans (h4 j)) (fun j _ => h4 j)
    K4_fine (fun t ht => K4_coarse t (by linarith))
  unfold VupperTable B3table B4table
  push_cast
  rw [sumQ_range,sumQ_range,sumQ_range]
  norm_num at sV s3 s4 ⊢
  constructor
  · linarith only [sV]
  constructor
  · linarith only [s3]
  · linarith only [s4]

/-- Actual capacity, including the integer floor. -/
lemma capacity_bounds (m i : ℕ) (lam : ℝ) (hl : 0 < lam) :
    (m:ℝ)*lam-lam*(2:ℝ)^i ≤
      (levelRow i m:ℝ)*(lam*(2:ℝ)^i) ∧
    (levelRow i m:ℝ)*(lam*(2:ℝ)^i) ≤ (m:ℝ)*lam := by
  have hpos : 0 < (2:ℕ)^i := by positivity
  have he : m/2^i*2^i + m%2^i = m := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod m (2^i)
  have hmod := Nat.mod_lt m hpos
  have heR : ((m/2^i:ℕ):ℝ)*(2:ℝ)^i + (m%2^i:ℕ) = (m:ℝ) := by exact_mod_cast he
  have hmR : ((m%2^i:ℕ):ℝ) < (2:ℝ)^i := by exact_mod_cast hmod
  have hm0 : 0 ≤ ((m%2^i:ℕ):ℝ) := by positivity
  rw [levelRow_div]
  constructor
  · have h1 : (m:ℝ)-(2:ℝ)^i ≤ ((m/2^i:ℕ):ℝ)*(2:ℝ)^i := by linarith only [heR,hmR]
    nlinarith only [mul_le_mul_of_nonneg_left h1 hl.le]
  · have h1 : ((m/2^i:ℕ):ℝ)*(2:ℝ)^i ≤ (m:ℝ) := by linarith only [heR,hm0]
    nlinarith only [mul_le_mul_of_nonneg_left h1 hl.le]

lemma tilt_probability (i : ℕ) (lam : ℝ) :
    RetainedFourier.GoodPath.probability (levelTilt i (Real.exp (-lam))) = p (lam*(2:ℝ)^i) ∧
    RetainedFourier.GoodPath.probability ((levelTilt i (Real.exp (-lam)))^2) = p (2*(lam*(2:ℝ)^i)) := by
  rw [levelTilt_exp_neg,D_eq,probability_exp_neg,← exp_double_neg,probability_exp_neg]
  exact ⟨rfl,rfl⟩

def cubicCost (x : ℝ) : ℝ := variance x*|1-2*x|
def fourthCost' (x : ℝ) : ℝ := fourthCost (variance x)
def sourceMoment (q : ℕ) (cost : ℝ → ℝ) (d m : ℕ) (z : ℝ) (l : ℕ → ℕ) : ℝ :=
  bitSum (fun a => cost a.1*|a.2|^(q+1)) (actualBits d m z l)

def kernelMoment (q : ℕ) (cost : ℝ → ℝ) (t : ℝ) : ℝ :=
  t^q*max (2*cost (p t)) ((2:ℝ)^(q+1)*cost (p (2*t)))

/-- All actual lags at each actual row are allowed, and all original
and merged factors are charged. No independent law or previous LC. -/
theorem literal_moment_transport (q d m : ℕ) (cost : ℝ → ℝ)
    (lam : ℝ) (hl : 0 < lam) (l : ℕ → ℕ) (hcap : CapOK d m l)
    (hc : ∀ t, 0 ≤ t → 0 ≤ cost (p t)) :
    lam^(q+1)*sourceMoment q cost d m (Real.exp (-lam)) l ≤
      ((m:ℝ)*lam)*∑ i ∈ range d,kernelMoment q cost (lam*(2:ℝ)^i) := by
  unfold sourceMoment
  rw [actual_bitSum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hL : l i ≤ levelRow i m := by rw [levelRow_div]; exact hcap i (mem_range.mp hi)
  let M := (levelRow i m:ℝ)
  let L := (l i:ℝ)
  let t := lam*(2:ℝ)^i
  have ht : 0 < t := by dsimp [t]; positivity
  have hLM : L ≤ M := by dsimp [L,M]; exact_mod_cast hL
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨hp,hp2⟩ := tilt_probability i lam
  rw [hp,hp2]
  simp only [abs_of_nonneg (show (0:ℝ)≤2^i by positivity),
    abs_of_nonneg (show (0:ℝ)≤2*2^i by positivity)]
  push_cast [Nat.cast_sub hL]
  let A := 2*cost (p t)
  let B := (2:ℝ)^(q+1)*cost (p (2*t))
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (hc t ht.le)
  have hm1 : (M-L)*A+L*B ≤ M*max A B := by
    have h2 := mul_le_mul_of_nonneg_left (le_max_left A B) (sub_nonneg.mpr hLM)
    have h3 := mul_le_mul_of_nonneg_left (le_max_right A B) hL0
    nlinarith only [h2,h3]
  have hm2 : M*t ≤ (m:ℝ)*lam := (capacity_bounds m i lam hl).2
  have hK : 0 ≤ t^q*max A B := mul_nonneg (pow_nonneg ht.le _) (hA.trans (le_max_left _ _))
  have he : lam^(q+1)*
      (2*(M-L)*(cost (p t)*((2:ℝ)^i)^(q+1))+
        L*(cost (p (2*t))*(2*(2:ℝ)^i)^(q+1))) =
        t^(q+1)*((M-L)*A+L*B) := by
    dsimp [t,A,B]
    simp only [mul_pow]
    ring
  change lam^(q+1)*(2*(M-L)*(cost (p t)*((2:ℝ)^i)^(q+1))+
    L*(cost (p (2*t))*(2*(2:ℝ)^i)^(q+1))) ≤
      ((m:ℝ)*lam)*kernelMoment q cost t
  rw [he]
  calc
    _ ≤ t^(q+1)*(M*max A B) := mul_le_mul_of_nonneg_left hm1 (pow_nonneg ht.le _)
    _ = (M*t)*(t^q*max A B) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm2 hK

lemma cubic_kernel_eq (t : ℝ) (ht : 0≤t) :
    kernelMoment 2 cubicCost t = K3 t := by
  unfold kernelMoment cubicCost K3 c3
  have hp := p_le_half t ht
  have hp2 := p_le_half (2*t) (by positivity)
  rw [abs_of_nonneg (by linarith : 0≤1-2*p t),
      abs_of_nonneg (by linarith : 0≤1-2*p (2*t))]
  norm_num [v,variance]

lemma fourth_kernel_eq (t : ℝ) : kernelMoment 3 fourthCost' t = K4 t := by
  unfold kernelMoment fourthCost' K4 c4
  norm_num [v,variance]

/-- Direct source-level cubic/fourth envelopes, matching the literal
B3 and B4 sums used by the checker. Every actual row, any depth, all
allowed lags. The units are lambda^3 and lambda^4 respectively. -/
theorem actual_table_Taylor (a b : ℚ) (p d m : ℕ) (lam u : ℝ) (l : ℕ→ℕ)
    (ha : 0 ≤ a) (hau : (a:ℝ) ≤ u) (hub : u ≤ (b:ℝ))
    (hl : 0 < lam) (hpiv : lam*(2:ℝ)^p=u)
    (hu0 : 1/2 ≤ u) (hu1 : u ≤ 1) (hd : p+7 ≤ d) (hcap : CapOK d m l) :
    lam^3*sourceMoment 2 cubicCost d m (Real.exp (-lam)) l ≤
      ((m:ℝ)*lam)*(B3table a b:ℝ) ∧
    lam^4*sourceMoment 3 fourthCost' d m (Real.exp (-lam)) l ≤
      ((m:ℝ)*lam)*(B4table a b:ℝ) := by
  have h3 := literal_moment_transport 2 d m cubicCost lam hl l hcap
    (fun t ht => mul_nonneg (v_nonneg t ht) (abs_nonneg _))
  have h4 := literal_moment_transport 3 d m fourthCost' lam hl l hcap
    (fun t _ => c4_nonneg' t)
  have e3 : (∑ i ∈ range d,kernelMoment 2 cubicCost (lam*(2:ℝ)^i)) =
      ∑ i ∈ range d,K3 (lam*(2:ℝ)^i) := Finset.sum_congr rfl (fun i _ => cubic_kernel_eq _ (by positivity))
  have e4 : (∑ i ∈ range d,kernelMoment 3 fourthCost' (lam*(2:ℝ)^i)) =
      ∑ i ∈ range d,K4 (lam*(2:ℝ)^i) := Finset.sum_congr rfl (fun i _ => fourth_kernel_eq _)
  rw [e3] at h3
  rw [e4] at h4
  have hs := table_sums a b p d lam u ha hau hub hl hpiv hu0 hu1 hd
  exact ⟨h3.trans (mul_le_mul_of_nonneg_left hs.2.1 (by positivity)),
    h4.trans (mul_le_mul_of_nonneg_left hs.2.2 (by positivity))⟩

/-- Actual upper reference variance, not a user-supplied interval
hypothesis. The same V used in the Fourier saddle is bounded. -/
theorem actual_table_reference_upper (a b : ℚ) (p m : ℕ) (lam u : ℝ)
    (ha : 0 ≤ a) (hau : (a:ℝ) ≤ u) (hub : u ≤ (b:ℝ))
    (hl : 0 < lam) (hpiv : lam*(2:ℝ)^p=u)
    (hu0 : 1/2 ≤ u) (hu1 : u ≤ 1) (hN : 128 ≤ (m:ℝ)*lam) :
    lam^2*V m lam ≤ ((m:ℝ)*lam)*(VupperTable a b:ℝ) := by
  let d := Nat.log 2 m+1
  have hd := pivot_depth m p lam u hl hN hpiv hu1
  have hh : lam^2*refVariance d m (Real.exp (-lam)) ≤
      ((m:ℝ)*lam)*∑ i ∈ range d, KV (lam*(2:ℝ)^i) := by
    unfold refVariance
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let t := lam*(2:ℝ)^i
    have hM := (capacity_bounds m i lam hl).2
    rw [(tilt_probability i lam).1]
    have h := mul_le_mul_of_nonneg_right hM (KV_nonneg t (by dsimp [t]; positivity))
    unfold KV v variance at *
    dsimp [t] at *
    nlinarith only [h]
  rw [refVariance_eq_V] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (table_sums a b p d lam u ha hau hub hl hpiv hu0 hu1 hd).1 (by positivity))

#print axioms actual_table_Taylor
#print axioms actual_table_reference_upper

end
end Swarm.BBFM7.LiteralTableMoments
