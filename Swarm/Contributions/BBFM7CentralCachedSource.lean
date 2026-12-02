import Swarm.Contributions.BBFM7PackedCentralSource

/-!
Shared exact source generation for the concrete central witness checker.
The child table at the squared radix is built once, and each parent row
uses the previous parent and a cached child. The same radix is used for
every coarse row and prefix. The radix bound itself is a closed scalar
kernel computation, not an input from an external coefficient generator.
-/

open Polynomial Finset BinaryResearch BinaryCertificate
open Swarm.BBFM7.PackedCentralSource
open scoped BigOperators

namespace Swarm.BBFM7.CentralCachedSource

/-- Sparse carry-product evaluation rather than a sum of exponentially
spaced powers evaluated independently. -/
def fastJump (m b : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (padicValNat 2 (m+1)+1), (1+b^(2^(j+1)))

theorem fastJump_eq (m b : ℕ) : fastJump m b = packedJump m b := by
  have h := congrArg (fun P : ℤ[X] => P.eval (b : ℤ)) (jump_carry_product m)
  rw [jump_eval_packed] at h
  simp only [eval_prod, eval_add, eval_one, eval_pow, eval_X] at h
  exact_mod_cast h.symm


/-- Apply each sparse carry factor by a shift and addition. -/
def jumpMul (b : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t+1, x =>
    let v := jumpMul b t x
    v + v*b^(2^(t+1))

theorem jumpMul_eq (b t x : ℕ) :
    jumpMul b t x =
      (∏ j ∈ Finset.range t, (1+b^(2^(j+1))))*x := by
  induction t with
  | zero => simp [jumpMul]
  | succ t ih =>
    simp only [jumpMul,ih,Finset.prod_range_succ]
    ring

def applyJump (m b x : ℕ) : ℕ :=
  jumpMul b (padicValNat 2 (m+1)+1) x

theorem applyJump_eq (m b x : ℕ) :
    applyJump m b x = packedJump m b*x := by
  unfold applyJump
  rw [jumpMul_eq]
  change fastJump m b*x = _
  rw [fastJump_eq]

/-- The reversed row table and the current binomial factor are carried
together. No recursive call to packedEven is used in this evaluator. -/
def buildRows (b : ℕ) (child : ℕ → ℕ) : ℕ → List ℕ × ℕ
  | 0 => ([1], 1)
  | m+1 =>
    let t := buildRows b child m
    let f := t.2 * (1+b)^2
    ((applyJump m b (t.1.getD 0 0) + f * child ((m+1)/2)) :: t.1, f)

lemma build_factor (b : ℕ) (child : ℕ → ℕ) (m : ℕ) :
    (buildRows b child m).2 = (1+b)^(2*m) := by
  induction m with
  | zero => simp [buildRows]
  | succ m ih =>
    simp only [buildRows, ih]
    rw [show 2*(m+1)=2*m+2 by omega, pow_add]

theorem build_get (b : ℕ) (child : ℕ → ℕ) (m k : ℕ)
    (hc : ∀ i ≤ m/2, child i = packedEven i (b^2))
    (hk : k ≤ m) :
    (buildRows b child m).1.getD k 0 = packedEven (m-k) b := by
  induction m generalizing k with
  | zero =>
    have h : k = 0 := by omega
    subst k
    simp [buildRows, packedEven]
  | succ m ih =>
    have hc' : ∀ i ≤ m/2, child i = packedEven i (b^2) :=
      fun i hi => hc i (by omega)
    cases k with
    | zero =>
      have hp : (buildRows b child m).1.getD 0 0 = packedEven m b := by
        simpa using ih 0 hc' (by omega)
      change applyJump m b ((buildRows b child m).1.getD 0 0) +
        ((buildRows b child m).2 * (1+b)^2) * child ((m+1)/2) =
          packedEven (m+1) b
      rw [applyJump_eq, hp, build_factor, hc _ (by omega)]
      conv_rhs => rw [packedEven]
      rw [pow_add]
    | succ k =>
      change (buildRows b child m).1.getD k 0 = packedEven (m+1-(k+1)) b
      rw [show m+1-(k+1)=m-k by omega]
      exact ih k hc' (by omega)

/-- At depth d the largest supported row is strictly below 2^d. The
function carries only one shared child table per depth. -/
def table : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => [1]
  | depth+1, m, b =>
    let sub := table depth (m/2) (b^2)
    (buildRows b (fun i => sub.getD (m/2-i) 0) m).1

theorem table_get (depth m b k : ℕ) (hm : m < 2^depth) (hk : k ≤ m) :
    (table depth m b).getD k 0 = packedEven (m-k) b := by
  induction depth generalizing m b k with
  | zero =>
    have hm0 : m = 0 := by norm_num at hm; omega
    subst m
    have hk0 : k = 0 := by omega
    subst k
    simp [table, packedEven]
  | succ depth ih =>
    have hhalf : m/2 < 2^depth := by rw [pow_succ] at hm; omega
    change (buildRows b (fun i =>
      (table depth (m/2) (b^2)).getD (m/2-i) 0) m).1.getD k 0 = _
    apply build_get b _ m k _ hk
    intro i hi
    have h := ih (m/2) (b^2) (m/2-i) hhalf (by omega)
    rw [show m/2-(m/2-i)=i by omega] at h
    exact h

def extendPacked (a b : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | d+1, v => applyJump (a+d) b (extendPacked a b d v)

theorem extendPacked_eq (a b d : ℕ) :
    extendPacked a b d (packedEven a b) = packedPrefix a d b := by
  induction d with
  | zero => simp [extendPacked, packedPrefix]
  | succ d ih => simp only [extendPacked, packedPrefix, applyJump_eq, ih]

def cachedPrefix (depth M a d b : ℕ) : ℕ :=
  extendPacked a b d ((table depth M b).getD (M-a) 0)

theorem cachedPrefix_eq (depth M a d b : ℕ)
    (ha : a ≤ M) (hM : M < 2^depth) :
    cachedPrefix depth M a d b = packedPrefix a d b := by
  unfold cachedPrefix
  rw [table_get depth M b (M-a) hM (by omega),
    show M-(M-a)=a by omega, extendPacked_eq]

lemma packedPrefix_mass_le (a d : ℕ) :
    packedPrefix a d 1 ≤ packedEven (a+d) 1 := by
  induction d with
  | zero => simp [packedPrefix]
  | succ d ih =>
    rw [packedPrefix]
    calc
      _ ≤ packedJump (a+d) 1 * packedEven (a+d) 1 :=
        Nat.mul_le_mul_left _ ih
      _ ≤ packedEven (a+(d+1)) 1 := by
        rw [show a+(d+1)=a+d+1 by omega]
        conv_rhs => rw [packedEven]
        omega

lemma packedEven_one_step (m : ℕ) : packedEven m 1 ≤ packedEven (m+1) 1 := by
  have hj : 1 ≤ packedJump m 1 := by
    simpa [packedJump] using Nat.succ_le_of_lt (jumpLength_pos m)
  calc
    _ ≤ packedJump m 1 * packedEven m 1 := by
      simpa using Nat.mul_le_mul_right (packedEven m 1) hj
    _ ≤ _ := by
      conv_rhs => rw [packedEven]
      omega

lemma packedEven_one_mono (m n : ℕ) (h : m ≤ n) :
    packedEven m 1 ≤ packedEven n 1 := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (packedEven_one_step n)

def radix : ℕ := 2^2048

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem radix_mass_bound : packedEven 511 1 < radix := by
  have h : (table 9 511 1).getD 0 0 < radix := by decide +kernel
  rw [table_get 9 511 1 0 (by decide) (by decide)] at h
  exact h

theorem prefix_radix_bound (a d : ℕ) (h : a+d ≤ 511) :
    packedPrefix a d 1 < radix :=
  ((packedPrefix_mass_le a d).trans (packedEven_one_mono _ _ h)).trans_lt
    radix_mass_bound

/-- Carry-free digits at an arbitrary checked common radix. -/
theorem digit_eq (a d b k : ℕ) (hbase : packedPrefix a d 1 < b) :
    ((packedPrefix a d b / b^k % b : ℕ) : ℤ) =
      (prefixNumerator (a+d) a).coeff k := by
  let P := prefixNumerator (a+d) a
  let D := prefixDegree a d
  let p := coeffList P D
  have hpoly : listPoly p = P := by
    apply listPoly_coeffList
    · intro i hi
      exact prefix_support (a+d) a i (by omega) hi
    · exact prefix_nonneg (a+d) a
  have hval (t : ℕ) : ((Nat.ofDigits t p : ℕ) : ℤ) = (packedPrefix a d t : ℤ) := by
    rw [← listPoly_eval, hpoly]
    exact prefix_eval_packed a d t
  have hv (t : ℕ) : Nat.ofDigits t p = packedPrefix a d t := by
    exact_mod_cast hval t
  have hb : 0 < b := (Nat.zero_le _).trans_lt hbase
  have hm : Nat.ofDigits 1 p < b := by rw [hv]; exact hbase
  have hl : ∀ x ∈ p, x < b :=
    fun x hx => (mem_le_ofDigits_one p hx).trans_lt hm
  have hdigit := getD_eq_packed_digit p b hb hl k
  have hc := congrArg (fun Q : ℤ[X] => Q.coeff k) hpoly
  change (listPoly p).coeff k = P.coeff k at hc
  rw [listPoly_coeff, hdigit, hv b] at hc
  exact hc

/-- Streaming quotient/remainder extraction. It does not construct a new
power of the radix or recompute the polynomial for each coefficient. -/
def streamDigits (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | len+1, v => v % b :: streamDigits b len (v/b)

lemma stream_length (b len v : ℕ) : (streamDigits b len v).length = len := by
  induction len generalizing v with
  | zero => rfl
  | succ len ih => simp [streamDigits, ih]

theorem stream_get (b len v k : ℕ) (hk : k < len) :
    (streamDigits b len v).getD k 0 = v / b^k % b := by
  induction len generalizing v k with
  | zero => omega
  | succ len ih =>
    cases k with
    | zero => simp [streamDigits, List.getD]
    | succ k =>
      change (streamDigits b len (v/b)).getD k 0 = _
      rw [ih _ _ (by omega), Nat.div_div_eq_div_mul, pow_succ']


lemma append_get_left (xs ys : List ℕ) (i : ℕ) (hi : i < xs.length) :
    (xs++ys).getD i 0 = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

lemma append_get_right (xs ys : List ℕ) (i : ℕ) (hi : xs.length ≤ i) :
    (xs++ys).getD i 0 = ys.getD (i-xs.length) 0 := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      change (xs++ys).getD i 0 = ys.getD (i+1-(xs.length+1)) 0
      rw [show i+1-(xs.length+1)=i-xs.length by omega]
      exact ih i (by simpa using hi)

/-- Taking a low block of digits leaves each digit strictly below the
block boundary unchanged. -/
lemma low_digit (b v k t : ℕ) (hb : 0 < b) (hk : k < t) :
    (v%b^t)/b^k%b = v/b^k%b := by
  have hp : 0 < b^k := pow_pos hb _
  have he : b^t = b^k*(b*b^(t-k-1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  let q := v / b^t
  have hq : v = b^t*q+v%b^t := by
    dsimp [q]
    exact (Nat.div_add_mod v (b^t)).symm
  have hfactor : b^t*q = b^k*(b*(b^(t-k-1)*q)) := by
    calc
      b^t*q = (b^k*(b*b^(t-k-1)))*q := by rw [he]
      _ = b^k*(b*(b^(t-k-1)*q)) := by ring
  have hv : v = v%b^t+b^k*(b*(b^(t-k-1)*q)) := by
    calc
      v = b^t*q+v%b^t := hq
      _ = v%b^t+b^k*(b*(b^(t-k-1)*q)) := by rw [hfactor]; ring
  conv_rhs => rw [hv]
  rw [Nat.add_mul_div_left _ _ hp]
  simp [Nat.add_mod]

/-- Balanced extraction splits the packed integer into two independent
blocks. Unlike a linear quotient stream, it does not repeatedly traverse
the full surviving suffix. -/
def balancedDigits (b : ℕ) (len v : ℕ) : List ℕ :=
  if len ≤ 1 then streamDigits b len v
  else
    let half := len/2
    let cut := b^half
    balancedDigits b half (v%cut) ++ balancedDigits b (len-half) (v/cut)
termination_by len
decreasing_by all_goals omega

theorem balanced_length (b len v : ℕ) : (balancedDigits b len v).length = len := by
  induction len using Nat.strong_induction_on generalizing v with
  | h len ih =>
    rw [balancedDigits]
    split_ifs with h
    · exact stream_length _ _ _
    · simp only [List.length_append]
      rw [ih (len/2) (by omega), ih (len-len/2) (by omega)]
      omega

theorem balanced_get (b len v k : ℕ) (hb : 0 < b) (hk : k < len) :
    (balancedDigits b len v).getD k 0 = v/b^k%b := by
  induction len using Nat.strong_induction_on generalizing v k with
  | h len ih =>
    rw [balancedDigits]
    split_ifs with h
    · exact stream_get _ _ _ _ hk
    · by_cases hleft : k < len/2
      · rw [append_get_left _ _ _ (by rw [balanced_length]; exact hleft)]
        rw [ih (len/2) (by omega) _ _ hleft]
        exact low_digit b v k (len/2) hb hleft
      · rw [append_get_right _ _ _ (by rw [balanced_length]; omega)]
        rw [balanced_length, ih (len-len/2) (by omega) _ _ (by omega)]
        rw [Nat.div_div_eq_div_mul, ← pow_add,
          show len/2+(k-len/2)=k by omega]

def sourceDigits (M d : ℕ) : List ℕ :=
  let a := M-d
  balancedDigits radix (prefixDegree a d+1) (cachedPrefix 9 M a d radix)

theorem sourceDigits_length (M d : ℕ) :
    (sourceDigits M d).length = prefixDegree (M-d) d+1 := by
  simp [sourceDigits, balanced_length]

theorem sourceDigits_eq (M d k : ℕ) (hM : M ≤ 511) (hd : d ≤ M)
    (hk : k ≤ prefixDegree (M-d) d) :
    ((sourceDigits M d).getD k 0 : ℤ) =
      (prefixNumerator M (M-d)).coeff k := by
  unfold sourceDigits
  rw [balanced_get _ _ _ _ (by unfold radix; positivity) (by omega),
    cachedPrefix_eq 9 M (M-d) d radix (by omega) (by norm_num; omega),
    digit_eq _ _ _ _ (prefix_radix_bound _ _ (by omega)),
    Nat.sub_add_cancel hd]

theorem sourceDigits_packedCoeff (M d k : ℕ) (hM : M ≤ 511) (hd : d ≤ M)
    (hk : k ≤ prefixDegree (M-d) d) :
    (sourceDigits M d).getD k 0 = packedCoeff (M-d) d k := by
  have h := sourceDigits_eq M d k hM hd hk
  have h' := packedCoeff_eq (M-d) d k
  rw [Nat.sub_add_cancel hd] at h'
  exact_mod_cast h.trans h'.symm

#print axioms balanced_get
#print axioms table_get
#print axioms radix_mass_bound
#print axioms sourceDigits_eq
#print axioms sourceDigits_packedCoeff

end Swarm.BBFM7.CentralCachedSource
