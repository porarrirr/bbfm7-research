import Swarm.Contributions.BBFM7CentralPackedRows
import Swarm.Contributions.BBFM7CentralPackedEngineBridge
import Swarm.Contributions.BBFM7CentralPackedReference

/-!
Full semantic connection of the #372 optimized replay to #367.
The final theorem has just the finite Boolean acceptance premise
packedFull=true; in particular there is no remaining abstract
ReplaySound, digit identity, normalized source, or geometry premise.

The expensive closed computation is intentionally in the separate
#376 replay modules. This file does not assert its acceptance.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.CentralWitnessData
open Swarm.BBFM7.CentralConcreteAssembly
open Swarm.BBFM7.CentralConcreteBand

namespace Swarm.BBFM7.CentralPackedConnection

open Swarm.BBFM7.CentralPackedEngine
open Swarm.BBFM7.CentralPackedEngineBridge
open Swarm.BBFM7.CentralPackedTable
open Swarm.BBFM7.CentralPackedDigits (Lower)
open Swarm.BBFM7.CentralPackedEnvelope (normalizedPoly normalized_coeff normalized_mass actual_prefix_henv)
open Swarm.BBFM7.CentralHomogeneousMass
open Swarm.BBFM7.TiltedUniformLoss

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

lemma normAt_eq_normalized (P : ℤ[X]) (z : ℝ) :
    normAt P z = normalizedPoly (tiltedPoly P z) := by
  unfold normAt normalizedPoly
  rw [← polyMass_tiltedPoly] <;> rfl

lemma tail_mass_pos (M a : ℕ) (ha : a ≤ M) (z : ℝ) (hz : 0 ≤ z) :
    0 < mass z (tailFactor M a) := by
  apply mass_positive_of_constant z hz _ (tailFactor_nonneg M a)
  rw [(tailFactor_low_coefficients M a ha).1]
  norm_num

lemma tail_bottom (M a : ℕ) (ha : a < M) :
    tailFactor M a = jump a*tailFactor M (a+1) := by
  unfold tailFactor
  exact Finset.prod_eq_prod_Ico_succ_bot ha jump

/-- Reverse prefix construction: the accumulator represents the
literal normalized tail at cutoff M-d, and all future list positions
represent exactly the protected prefixes, not arbitrary arrays. -/
theorem prefixPacks_entry (D M n q f d t i : ℕ) (T : Table) (N : ℕ)
    (hT : TableRep T N n q 1) (hq : 0 < q) (hM : M ≤ N)
    (hi : i < f) (hd : d+i ≤ M)
    (ht : Lower t (normAt (tailFactor M (M-d)) ((n:ℝ)/(q:ℝ)))) :
    Lower ((prefixPacks (CentralPackedEngine.mask D) T M f d t).getD i 0)
      (normAt (prefixNumerator M (M-(d+i))) ((n:ℝ)/(q:ℝ))) := by
  let z : ℝ := (n:ℝ)/(q:ℝ)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  induction f generalizing d t i with
  | zero => omega
  | succ f ih =>
    cases i with
    | zero =>
      have hr := (hT.row_rep (M-d) (by omega)).1
      have hr' : Lower (T.row (M-d)).lower (normAt (numB (2*(M-d))) z) := by
        simpa only [rowLaw,pow_one,Polynomial.comp_X] using hr
      have hp := mulFloor_lower D _ _ _ _ hr' ht
        (normAt_mass_one _ _ (source_mass_pos _ _ hz)).le
        (normAt_mass_one _ _ (tail_mass_pos M (M-d) (by omega) z hz)).le
      simp only [prefixPacks,List.getD_cons_zero,Nat.add_zero]
      unfold prefixNumerator
      rw [normAt_mul _ _ _ (tail_mass_pos M (M-d) (by omega) z hz)
        (source_mass_pos _ _ hz),mul_comm]
      exact hp
    | succ i =>
      have hm : 0 < M-d := by omega
      have hj := (hT.jump_rep (M-d) hm (by omega)).1
      have hj' : Lower (T.jumpAt (M-d)).lower (normAt (jump (M-d-1)) z) := by
        simpa only [jumpLaw,pow_one,Polynomial.comp_X] using hj
      have hnext := mulFloor_lower D t (T.jumpAt (M-d)).lower _ _ ht hj'
        (normAt_mass_one _ _ (tail_mass_pos M (M-d) (by omega) z hz)).le
        (normAt_mass_one _ _ (jump_mass_pos _ _ hz)).le
      have hcut : M-d-1+1=M-d := by omega
      have he : tailFactor M (M-(d+1)) =
          jump (M-d-1)*tailFactor M (M-d) := by
        rw [show M-(d+1)=M-d-1 by omega,tail_bottom M (M-d-1) (by omega),hcut]
      have ht' : Lower (mulFloor (CentralPackedEngine.mask D) t (T.jumpAt (M-d)).lower)
          (normAt (tailFactor M (M-(d+1))) z) := by
        rw [he,normAt_mul _ _ _ (jump_mass_pos _ _ hz)
          (tail_mass_pos M (M-d) (by omega) z hz),mul_comm]
        exact hnext
      simp only [prefixPacks,List.getD_cons_succ]
      have hh := ih (d+1) _ i (by omega) (by omega) ht'
      simpa only [show d+1+i=d+(i+1) by omega] using hh

theorem prefixes_lower (D M n q N i : ℕ) (T : Table)
    (hT : TableRep T N n q 1) (hq : 0 < q) (hM : M ≤ N)
    (hM32 : 32 ≤ M) (hi : i < 33) :
    Lower ((prefixPacks (CentralPackedEngine.mask D) T M 33 0
      CentralPackedEngine.scale).getD i 0)
      (normalizedPoly (tiltedPoly (prefixNumerator M (M-i)) ((n:ℝ)/(q:ℝ)))) := by
  have hinit : Lower CentralPackedEngine.scale
      (normAt (tailFactor M (M-0)) ((n:ℝ)/(q:ℝ))) := by
    simpa [tailFactor_self,normAt,tiltedPoly] using unit_lower
  have h := prefixPacks_entry D M n q 33 0 CentralPackedEngine.scale i T N
    hT hq hM hi (by omega) hinit
  simpa only [Nat.zero_add,normAt_eq_normalized] using h

/-! Actual task schedule bounds, including lower/upper coarse row
bounds and the maximum used to generate each shared table. -/

theorem schedule_member_source (f lo : ℕ) (ts : List Task) (g : ℕ × List Task)
    (hg : g ∈ schedule f lo ts) (t : Task) (ht : t ∈ g.2) : t ∈ ts := by
  induction f generalizing lo ts g with
  | zero =>
    cases ts with
    | nil => simp [schedule] at hg
    | cons a ts =>
      have he : g=(lo,a::ts) := by simpa [schedule] using hg
      simpa [he] using ht
  | succ f ih =>
    simp only [schedule,List.mem_append] at hg
    rcases hg with h | h
    · have hm := ih lo _ g h ht
      exact (List.mem_filter.mp hm).1
    · have hm := ih (lo+2^f) _ g h ht
      exact (List.mem_filter.mp hm).1

lemma task_row_bounds (t : Task) (ht : t ∈ allTasks) :
    256 ≤ t.1 ∧ t.1 ≤ 511 := by
  unfold allTasks at ht
  obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨j,_,he⟩ := List.mem_map.mp ht
  have hi' := List.mem_range.mp hi
  have he' : 256+i = t.1 := congrArg Prod.fst he
  omega

private lemma max_fold_ge_start (ts : List Task) (x : ℕ) :
    x ≤ ts.foldl (fun a t => max a t.1) x := by
  induction ts generalizing x with
  | nil => exact le_rfl
  | cons t ts ih =>
    simp only [List.foldl_cons]
    exact (le_max_left _ _).trans (ih _)

private lemma max_fold_ge_member (ts : List Task) (x : ℕ) (t : Task)
    (ht : t ∈ ts) : t.1 ≤ ts.foldl (fun a u => max a u.1) x := by
  induction ts generalizing x with
  | nil => simp at ht
  | cons a ts ih =>
    simp only [List.mem_cons] at ht
    simp only [List.foldl_cons]
    rcases ht with rfl | ht
    · exact (le_max_right _ _).trans (max_fold_ge_start ts _)
    · exact ih _ ht

private lemma max_fold_le (ts : List Task) (x B : ℕ)
    (hx : x ≤ B) (h : ∀ t ∈ ts,t.1 ≤ B) :
    ts.foldl (fun a t => max a t.1) x ≤ B := by
  induction ts generalizing x with
  | nil => exact hx
  | cons a ts ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le hx (h a (by simp))) (fun t ht => h t (by simp [ht]))

lemma group_bounds (g : ℕ × List Task) (hg : g ∈ schedule 13 0 allTasks)
    (t : Task) (ht : t ∈ g.2) :
    256 ≤ t.1 ∧ t.1 ≤ groupTop g ∧ groupTop g ≤ 511 := by
  have h := task_row_bounds t (schedule_member_source 13 0 allTasks g hg t ht)
  refine ⟨h.1,max_fold_ge_member g.2 0 t ht,?_⟩
  exact max_fold_le g.2 0 511 (by decide)
    (fun u hu => (task_row_bounds u
      (schedule_member_source 13 0 allTasks g hg u hu)).2)

/-- A tiny scalar check, separate from all 213477 coefficient guards.
It identifies the actual polynomial degree and proves the moment fuel
bound for every concrete coarse row. -/
lemma foldl_range_add_nat (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun s i => s+f i) 0 =
      ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ← ih]

lemma degree9_eq_two_center (M : ℕ) (hlo : 256 ≤ M) (hhi : M ≤ 511) :
    degree9 M = 2*center (2*M) := by
  unfold degree9 center
  rw [foldl_range_add_nat]
  nth_rewrite 1 [show 2*M = 9+(2*M-9) by omega]
  rw [Finset.sum_range_add]
  have hzero : (∑ x ∈ Finset.range (2*M-9),
      2^(9+x)*((2*M)/2^((9+x)+1))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hlt : 2*M < 2^((9+j)+1) := by
      have hle : (1024:ℕ) ≤ 2^((9+j)+1) := by
        have hpow : (2:ℕ)^10 ≤ 2^((9+j)+1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at hpow
        exact hpow
      omega
    rw [Nat.div_eq_of_lt hlt, mul_zero]
  rw [hzero, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hdiv : (2*M)/2^(j+1) = M/2^j := by
    rw [pow_succ, show 2*M = M*2 by omega]
    exact Nat.mul_div_mul_right M (2^j) (by decide)
  rw [hdiv]
  ring

lemma degree9_le_18 (M : ℕ) : degree9 M ≤ 18*M := by
  unfold degree9
  rw [foldl_range_add_nat]
  calc
    (∑ i ∈ Finset.range 9, 2*(M/2^i)*2^i) ≤
        ∑ _i ∈ Finset.range 9, 2*M := by
      apply Finset.sum_le_sum
      intro i _
      have hdiv := Nat.div_mul_le_self M (2^i)
      have hm := Nat.mul_le_mul_left 2 hdiv
      simpa [mul_assoc] using hm
    _ = 9*(2*M) := by
      simp [Finset.sum_const]
    _ = 18*M := by ring

private theorem degree_check (i : Fin 256) :
    degree9 (256+i.val) = 2*center (2*(256+i.val)) ∧
      degree9 (256+i.val) ≤ 10000 := by
  have hlo : 256 ≤ 256+i.val := Nat.le_add_right _ _
  have hhi : 256+i.val ≤ 511 := by omega
  exact ⟨degree9_eq_two_center _ hlo hhi,
    (degree9_le_18 _).trans (by omega)⟩

lemma degree_bounds (M : ℕ) (hlo : 256 ≤ M) (hhi : M ≤ 511) :
    degree9 M = 2*center (2*M) ∧ degree9 M ≤ 10000 := by
  have h := degree_check ⟨M-256,by omega⟩
  simpa only [Nat.add_sub_of_le hlo] using h

lemma reduced_ratio (n : ℕ) :
    let c := Nat.gcd n 4096
    ((n/c : ℕ) : ℝ)/((4096/c : ℕ) : ℝ) = (n:ℝ)/4096 := by
  intro c
  have hq : 0 < 4096/c := Nat.div_gcd_pos_of_pos_right n (by decide)
  have hn := Nat.div_mul_cancel (Nat.gcd_dvd_left n 4096)
  have hq' := Nat.div_mul_cancel (Nat.gcd_dvd_right n 4096)
  have hnR : ((n/c : ℕ):ℝ)*(c:ℝ) = (n:ℝ) := by exact_mod_cast hn
  have hqR : ((4096/c : ℕ):ℝ)*(c:ℝ) = 4096 := by exact_mod_cast hq'
  apply (div_eq_div_iff (by positivity : ((4096/c:ℕ):ℝ) ≠ 0) (by norm_num : (4096:ℝ) ≠ 0)).2
  calc
    _ = ((n/c:ℕ):ℝ)*(((4096/c:ℕ):ℝ)*(c:ℝ)) := by rw [hqR]
    _ = (n:ℝ)*((4096/c:ℕ):ℝ) := by rw [← hnR]; ring

theorem group_table_rep (g : ℕ × List Task) (h : groupTop g ≤ 511) :
    let c := Nat.gcd g.1 4096
    TableRep (groupTable g) (groupTop g) (g.1/c) (4096/c) 1 := by
  intro c
  have hq : 0 < 4096/c := Nat.div_gcd_pos_of_pos_right g.1 (by decide)
  exact rows_rep (degree9 (groupTop g)) 9 (groupTop g) (g.1/c) (4096/c) 1 hq
    (by norm_num; omega)

/-- The actual accepted packed prefix supplies the real envelope field.
All source and guard premises are discharged by the executable table
and the concrete accepted Boolean. -/
theorem accepted_prefix_envelope (g : ℕ × List Task) (M : ℕ)
    (i : Fin (concreteRow M).length)
    (hg : g ∈ schedule 13 0 allTasks) (hn : g.1 = taskTilt (M,i.val))
    (ht : (M,i.val) ∈ g.2) (hc : taskInGroup g (M,i.val) = true)
    (p : Fin 33) :
    let w := atWitness (concreteRow M) i.val
    let d := 32-p.val
    let a := M-d
    let A := tiltedPoly (prefixNumerator (a+d) a) ((w.n : ℝ)/4096)
    0 < w.B ∧ w.modeAt p.val ≤ PackedCentralSource.prefixDegree a d ∧
      ∀ j : ℤ, polyMass A * ((w.B : ℝ)/2^60) *
        ((w.R2 : ℝ)-((j : ℝ)-(w.modeAt p.val : ℝ))^2) ≤ second (coeffZ A) j := by
  intro w d a A
  obtain ⟨hM,hMT,hT⟩ := group_bounds g hg (M,i.val) ht
  change 256 ≤ M at hM
  change M ≤ groupTop g at hMT
  have hMhi : M ≤ 511 := hMT.trans hT
  obtain ⟨hD,hDmax⟩ := degree_bounds M hM hMhi
  have hd : d < 33 := by dsimp [d]; omega
  have ha : a ≤ M := by dsimp [a]; omega
  have had : a+d=M := by dsimp [a,d]; omega
  have hp : 32-d=p.val := by dsimp [d]; omega
  let K := groupMask g
  let T := groupTable g
  let x := (prefixPacks K T M 33 0 CentralPackedEngine.scale).getD d 0
  let c := Nat.gcd g.1 4096
  have hq : 0 < 4096/c := Nat.div_gcd_pos_of_pos_right g.1 (by decide)
  have hrep : TableRep T (groupTop g) (g.1/c) (4096/c) 1 := group_table_rep g hT
  have hLower := prefixes_lower (degree9 (groupTop g)) M (g.1/c) (4096/c)
    (groupTop g) d T hrep hq hMT (by omega) hd
  have hratio : ((g.1/c:ℕ):ℝ)/((4096/c:ℕ):ℝ) = (w.n:ℝ)/4096 := by
    have h := reduced_ratio g.1
    change ((g.1/c:ℕ):ℝ)/((4096/c:ℕ):ℝ) = (g.1:ℝ)/4096 at h
    rw [h]
    have he : g.1=w.n := hn
    rw [he]
  rw [hratio] at hLower
  have hx : Lower x (normalizedPoly (tiltedPoly (prefixNumerator M a) ((w.n:ℝ)/4096))) := hLower
  have hc' : (List.range 33).all (fun r =>
      packedGuard (degree9 M) ((prefixPacks K T M 33 0 CentralPackedEngine.scale).getD r 0)
        w.B w.R2 (w.modeAt (32-r)) (moments 14 (degree9 M+3))) = true := hc
  have hguard := List.all_eq_true.mp hc' d (List.mem_range.mpr hd)
  rw [hp] at hguard
  have hguard' : packedGuard (degree9 M) x w.B w.R2 (w.modeAt p.val)
      (moments 14 (degree9 M+3)) = true := hguard
  have hf : degree9 M+3 < 2^14 := by norm_num; omega
  let P := tiltedPoly (prefixNumerator M a) ((w.n:ℝ)/4096)
  have hmP : 0 < P.eval 1 := by
    change 0 < polyMass P
    rw [polyMass_tiltedPoly]
    exact mass_prefix_positive M a ha _ (by positivity)
  have hsupp (k : ℕ) (hk : degree9 M < k) :
      (normalizedPoly P).coeff k = 0 := by
    rw [normalized_coeff]
    change (1/P.eval 1)*(tiltedPoly (prefixNumerator M a) ((w.n:ℝ)/4096)).coeff k=0
    rw [tiltedPoly_coeff,PackedCentralSource.prefix_support M a k ha (by omega),Int.cast_zero,zero_mul,mul_zero]
  have haccept := engine_guard_accepts x (degree9 M) w.B w.R2 (w.modeAt p.val)
    14 (normalizedPoly P) hx (normalized_mass P hmP) hsupp hDmax hf hguard'
  have hmeta := engine_guard_implies (degree9 M) x w.B w.R2 (w.modeAt p.val) 14 hf hguard'
  rw [hD] at haccept
  refine ⟨hmeta.2.1,?_,?_⟩
  · change w.modeAt p.val ≤ 2*center (2*(a+d))
    rw [had,← hD]
    exact hmeta.1
  · intro j
    have h := actual_prefix_henv x (w.modeAt p.val) w.R2 w.B M a ha
      ((w.n:ℝ)/4096) (by positivity) hx haccept j
    dsimp only [A]
    rw [had]
    exact h

/-- No abstract ReplaySound assumption remains. -/
theorem replay_sound : ReplaySound :=
  CentralPackedReference.packed_sound_of_envelopes accepted_prefix_envelope

theorem fullReplay_of_concrete_packed (h : packedFull = true) : fullReplay = true :=
  fullReplay_of_packed replay_sound h

/-- The actual unconditional central transport is now reduced to the
single executable finite replay equality being attempted in #376. -/
theorem actual_central_band_of_packed (h : packedFull = true)
    (m q d k : ℕ) (hm : 512 ≤ m) (hq : q ≤ 2) (hd : m < 2^d)
    (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m d (Real.exp (-(128:ℝ)/(m:ℝ))) -
      5*(m:ℝ)/128 ≤ (k:ℝ))
    (hkhi : (k:ℝ) ≤ (BinaryResearch.center (2*m):ℝ)-(q:ℝ)/2) :
    let F := sourceFamily m q
    0 < (F.coeff k : ℝ) ∧
    (F.coeff k : ℝ)^2 <
      (2:ℝ)^28*(m:ℝ)^2*((F.coeff k : ℝ)^2-
        (F.coeff (k-1):ℝ)*(F.coeff (k+1):ℝ)) ∧
    F.coeff (k-1)*F.coeff (k+1) < F.coeff k^2 :=
  actual_central_band_concrete (fullReplay_of_concrete_packed h)
    m q d k hm hq hd hk hklo hkhi

end Swarm.BBFM7.CentralPackedConnection

#print axioms Swarm.BBFM7.CentralPackedConnection.prefixes_lower
#print axioms Swarm.BBFM7.CentralPackedConnection.accepted_prefix_envelope
#print axioms Swarm.BBFM7.CentralPackedConnection.replay_sound
#print axioms Swarm.BBFM7.CentralPackedConnection.actual_central_band_of_packed
