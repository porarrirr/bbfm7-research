import Swarm.Contributions.BBFM7TerminalResidueReplay

/-!
Directed real semantics of the *existing* cumulative residue evaluator.
All intermediate quantities are nonnegative raw moments, not rounded
normalized probabilities. The exact recurrence uses the same buckets
and the same forced-carry cuts as TerminalResidueReplay.residueBuckets.
-/

namespace Swarm.BBFM7.TerminalIntervalDP
open Swarm.BBFM7.PositiveCarryReplay
open Swarm.BBFM7.TerminalResidueReplay
noncomputable section

/-- An enclosure also records the sign needed for directed multiplication. -/
def Encl (b : Box) (x : ℝ) : Prop :=
  0 ≤ b.lo ∧ (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)

lemma encl_nonneg {b : Box} {x : ℝ} (h : Encl b x) : 0 ≤ x :=
  (show (0 : ℝ) ≤ (b.lo : ℝ) by exact_mod_cast h.1).trans h.2.1

lemma encl_hi_nonneg {b : Box} {x : ℝ} (h : Encl b x) : 0 ≤ (b.hi : ℝ) :=
  (encl_nonneg h).trans h.2.2

lemma down_nonneg (s : ℕ) (_hs : 0 < s) (x : ℚ) (hx : 0 ≤ x) :
    0 ≤ downAt s x := by
  unfold downAt
  apply div_nonneg _ (by positivity)
  have h : (0 : ℤ) ≤ ⌊x * (s : ℚ)⌋ := by
    apply Int.le_floor.mpr
    push_cast
    positivity
  exact_mod_cast h

lemma encl_round {b : Box} {x : ℝ} (h : Encl b x) :
    Encl (roundBox b) x := by
  refine ⟨down_nonneg fineGrid (by decide) b.lo h.1, ?_, ?_⟩
  · exact (show (downAt fineGrid b.lo : ℝ) ≤ (b.lo : ℝ) by
      exact_mod_cast downAt_le fineGrid (by decide) b.lo).trans h.2.1
  · exact h.2.2.trans (show (b.hi : ℝ) ≤ (upAt fineGrid b.hi : ℝ) by
      exact_mod_cast le_upAt fineGrid (by decide) b.hi)

lemma encl_point (a : ℚ) (ha : 0 ≤ a) : Encl (point a) (a : ℝ) := by
  apply encl_round
  exact ⟨ha, le_rfl, le_rfl⟩

lemma encl_zero : Encl bzero 0 := by norm_num [Encl, bzero]
lemma encl_one : Encl bone 1 := by norm_num [Encl, bone]

lemma encl_add {a b : Box} {x y : ℝ}
    (ha : Encl a x) (hb : Encl b y) : Encl (badd a b) (x+y) := by
  refine ⟨add_nonneg ha.1 hb.1, ?_, ?_⟩
  · change ((a.lo+b.lo : ℚ) : ℝ) ≤ x+y
    push_cast
    exact add_le_add ha.2.1 hb.2.1
  · change x+y ≤ ((a.hi+b.hi : ℚ) : ℝ)
    push_cast
    exact add_le_add ha.2.2 hb.2.2

lemma encl_exactMul {a b : Box} {x y : ℝ}
    (ha : Encl a x) (hb : Encl b y) : Encl (exactMul a b) (x*y) := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_, ?_⟩
  · change ((a.lo*b.lo : ℚ) : ℝ) ≤ x*y
    push_cast
    exact mul_le_mul ha.2.1 hb.2.1 (by exact_mod_cast hb.1) (encl_nonneg ha)
  · change x*y ≤ ((a.hi*b.hi : ℚ) : ℝ)
    push_cast
    exact mul_le_mul ha.2.2 hb.2.2 (encl_nonneg hb) (encl_hi_nonneg ha)

lemma encl_mul {a b : Box} {x y : ℝ}
    (ha : Encl a x) (hb : Encl b y) : Encl (bmul a b) (x*y) :=
  encl_round (encl_exactMul ha hb)

lemma encl_pow {a : Box} {x : ℝ} (ha : Encl a x) (n : ℕ) :
    Encl (bpow a n) (x^n) := by
  refine ⟨pow_nonneg ha.1 _, ?_, ?_⟩
  · change ((a.lo^n : ℚ) : ℝ) ≤ x^n
    push_cast
    exact pow_le_pow_left₀ (by exact_mod_cast ha.1) ha.2.1 _
  · change x^n ≤ ((a.hi^n : ℚ) : ℝ)
    push_cast
    exact pow_le_pow_left₀ (encl_nonneg ha) ha.2.2 _

lemma encl_div {a b : Box} {x y : ℝ}
    (ha : Encl a x) (hb : Encl b y) (hpos : 0 < b.lo) :
    Encl (bdiv a b) (x/y) := by
  have hb0 : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast hpos
  have hy : 0 < y := hb0.trans_le hb.2.1
  have hbh : (0 : ℝ) < (b.hi : ℝ) := hy.trans_le hb.2.2
  have hbhi : 0 ≤ b.hi := by exact_mod_cast hbh.le
  apply encl_round
  refine ⟨div_nonneg ha.1 hbhi, ?_, ?_⟩
  · change ((a.lo/b.hi : ℚ) : ℝ) ≤ x/y
    push_cast
    apply (div_le_div_iff₀ hbh hy).2
    calc
      _ ≤ x*y := mul_le_mul_of_nonneg_right ha.2.1 hy.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hb.2.2 (encl_nonneg ha)
  · change x/y ≤ ((a.hi/b.lo : ℚ) : ℝ)
    push_cast
    apply (div_le_div_iff₀ hy hb0).2
    calc
      _ ≤ x*y := mul_le_mul_of_nonneg_left hb.2.1 (encl_nonneg ha)
      _ ≤ _ := mul_le_mul_of_nonneg_right ha.2.2 hy.le

structure RealTriple where
  mass : ℝ
  first : ℝ
  second : ℝ

def rzero : RealTriple := ⟨0,0,0⟩
def rone : RealTriple := ⟨1,0,0⟩
def radd (p q : RealTriple) : RealTriple :=
  ⟨p.mass+q.mass,p.first+q.first,p.second+q.second⟩
def rsum (xs : List RealTriple) : RealTriple := xs.foldl radd rzero
def rshift (p : RealTriple) (c w : ℝ) : RealTriple :=
  ⟨w*p.mass,w*(p.first+c*p.mass),
    w*(p.second+((c*p.first+c*p.first)+(c*c)*p.mass))⟩

def TEncl (p : Triple) (q : RealTriple) : Prop :=
  Encl p.mass q.mass ∧ Encl p.first q.first ∧ Encl p.second q.second

lemma tencl_zero : TEncl tzero rzero := ⟨encl_zero,encl_zero,encl_zero⟩
lemma tencl_one : TEncl tone rone := ⟨encl_one,encl_zero,encl_zero⟩

lemma tencl_add {p q : Triple} {P Q : RealTriple}
    (hp : TEncl p P) (hq : TEncl q Q) : TEncl (tadd p q) (radd P Q) :=
  ⟨encl_add hp.1 hq.1,encl_add hp.2.1 hq.2.1,encl_add hp.2.2 hq.2.2⟩

lemma tencl_shift {p : Triple} {P : RealTriple} {c w : Box} {C W : ℝ}
    (hp : TEncl p P) (hc : Encl c C) (hw : Encl w W) :
    TEncl (shift p c w) (rshift P C W) :=
  ⟨encl_mul hw hp.1,
    encl_mul hw (encl_add hp.2.1 (encl_mul hc hp.1)),
    encl_mul hw (encl_add hp.2.2 (encl_add
      (encl_add (encl_mul hc hp.2.1) (encl_mul hc hp.2.1))
      (encl_mul (encl_mul hc hc) hp.1)))⟩

/-- Pointwise relation with identical list shape; includes empty buckets. -/
inductive Align {α β : Type*} (R : α → β → Prop) : List α → List β → Prop
  | nil : Align R [] []
  | cons {a b as bs} : R a b → Align R as bs → Align R (a::as) (b::bs)

lemma align_length {α β : Type*} {R : α → β → Prop} {xs ys}
    (h : Align R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

lemma align_getD {α β : Type*} {R : α → β → Prop} {xs ys}
    (h : Align R xs ys) {a b} (hab : R a b) (i : ℕ) :
    R (xs.getD i a) (ys.getD i b) := by
  induction h generalizing i with
  | nil => simpa using hab
  | cons h₁ _ ih =>
    cases i with
    | zero => simpa using h₁
    | succ i => simpa using ih i

lemma align_take {α β : Type*} {R : α → β → Prop} {xs ys}
    (h : Align R xs ys) (k : ℕ) : Align R (xs.take k) (ys.take k) := by
  induction h generalizing k with
  | nil => simpa using (Align.nil : Align R [] [])
  | cons h₁ _ ih =>
    cases k with
    | zero => exact Align.nil
    | succ k => exact Align.cons h₁ (ih k)

lemma align_drop {α β : Type*} {R : α → β → Prop} {xs ys}
    (h : Align R xs ys) (k : ℕ) : Align R (xs.drop k) (ys.drop k) := by
  induction h generalizing k with
  | nil => simpa using (Align.nil : Align R [] [])
  | cons h₁ h₂ ih =>
    cases k with
    | zero => exact Align.cons h₁ h₂
    | succ k => exact ih k

lemma align_map_same {α β γ : Type*} {R : β → γ → Prop}
    (xs : List α) (f : α → β) (g : α → γ)
    (h : ∀ x, R (f x) (g x)) : Align R (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact Align.nil
  | cons x xs ih => exact Align.cons (h x) ih

lemma align_map_pair {α β γ δ : Type*}
    {R : α → β → Prop} {S : γ → δ → Prop} {xs ys}
    (h : Align R xs ys) (f : α → γ) (g : β → δ)
    (hs : ∀ a b, R a b → S (f a) (g b)) :
    Align S (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact Align.nil
  | cons h₁ _ ih => exact Align.cons (hs _ _ h₁) ih

lemma align_fold_same {α β γ : Type*} (R : β → γ → Prop)
    (xs : List α) (f : β → α → β) (g : γ → α → γ)
    (a : β) (b : γ) (hab : R a b)
    (hs : ∀ x y i, R x y → R (f x i) (g y i)) :
    R (xs.foldl f a) (xs.foldl g b) := by
  induction xs generalizing a b with
  | nil => exact hab
  | cons i xs ih => exact ih _ _ (hs _ _ _ hab)

lemma align_fold_pair {α β γ δ : Type*}
    {R : α → β → Prop} {S : γ → δ → Prop} {xs ys}
    (h : Align R xs ys) (f : γ → α → γ) (g : δ → β → δ)
    (a : γ) (b : δ) (hab : S a b)
    (hs : ∀ x y i j, S x y → R i j → S (f x i) (g y j)) :
    S (xs.foldl f a) (ys.foldl g b) := by
  induction h generalizing a b with
  | nil => exact hab
  | cons h₁ _ ih => exact ih _ _ (hs _ _ _ _ hab h₁)

lemma tencl_sum {xs ys} (h : Align TEncl xs ys) : TEncl (tsum xs) (rsum ys) :=
  align_fold_pair h tadd radd _ _ tencl_zero (fun _ _ _ _ h₁ h₂ => tencl_add h₁ h₂)

/-- Exact real counterpart of the submitted evaluator. The score uses the
same rational upper coefficients as the evaluator, interpreted exactly.
The supplied real ratios and suffix ratios are not rounded. -/
def realBuckets (rs : List Row) (parity : ℕ)
    (cs : List ℚ) (r P : ℕ → ℝ) : List (List RealTriple) :=
  let h := rs.length
  let r0 := rs.getD 0 default
  let start := [(List.range (rad h 0)).map (fun a : ℕ =>
    rshift rone ((r0.ac*(↑a:ℚ)):ℝ) (r 0 ^ a))]
  (List.range (h-1)).foldl (fun v j =>
    let i := j+1
    let e := (parity/2^j)%2
    let ri := rs.getD i default
    let C := cs.getD i 0
    (List.range (i+1)).map (fun cnt =>
      let below := v.getD cnt []
      let above := if cnt=0 then [] else v.getD (cnt-1) []
      (List.range (rad h i)).map (fun b : ℕ =>
        let k := 2*b+e+1
        let x := ri.ac*(↑b:ℚ)
        let w := r i ^ b
        radd (rshift (rsum (below.take k)) (x:ℝ) w)
          (rshift (rsum (above.drop k)) ((x+C:ℚ):ℝ) (w*P i))))) start

/-- All directed interval states enclose their exact real moment states.
In particular this theorem is for the literal fold in residueBuckets,
including missing predecessor buckets and zero-length take/drop cases. -/
theorem residueBuckets_sound (rs : List Row) (parity : ℕ)
    (ps : List Box) (cs : List ℚ) (r P : ℕ → ℝ)
    (hr : ∀ i, Encl (rs.getD i default).ratio (r i))
    (hP : ∀ i, Encl (ps.getD i bone) (P i))
    (hc : ∀ i, 0 ≤ (rs.getD i default).ac)
    (hC : ∀ i, 0 ≤ cs.getD i 0) :
    Align (Align TEncl) (residueBuckets rs parity ps cs)
      (realBuckets rs parity cs r P) := by
  unfold residueBuckets realBuckets
  apply align_fold_same
  · apply Align.cons
    · apply align_map_same
      intro a
      have hp0 := encl_point _ (mul_nonneg (hc 0) (Nat.cast_nonneg (α:=ℚ) a))
      push_cast at hp0
      exact tencl_shift tencl_one hp0 (encl_round (encl_pow (hr 0) a))
    · exact Align.nil
  · intro v V j hv
    apply align_map_same
    intro cnt
    have hb := align_getD hv (Align.nil : Align TEncl [] []) cnt
    have ha : Align TEncl
        (if cnt=0 then [] else v.getD (cnt-1) [])
        (if cnt=0 then [] else V.getD (cnt-1) []) := by
      by_cases h : cnt=0
      · simpa [h] using (Align.nil : Align TEncl [] [])
      · simpa [h] using align_getD hv (Align.nil : Align TEncl [] []) (cnt-1)
    apply align_map_same
    intro b
    have hx : 0 ≤ (rs.getD (j+1) default).ac*(b:ℚ) := by
      exact mul_nonneg (hc (j+1)) (by positivity)
    have hw := encl_pow (hr (j+1)) b
    exact tencl_add
      (tencl_shift (tencl_sum (align_take hb _)) (encl_point _ hx) (encl_round hw))
      (tencl_shift (tencl_sum (align_drop ha _)) (encl_point _ (add_nonneg hx (hC _)))
        (encl_round (encl_exactMul hw (hP _))))

def realCumulative (bs : List (List RealTriple)) : List RealTriple :=
  (List.range bs.length).map (fun j => rsum ((bs.take (j+1)).map rsum))

theorem cumulative_sound {bs : List (List Triple)} {Bs : List (List RealTriple)}
    (h : Align (Align TEncl) bs Bs) :
    Align TEncl (cumulative bs) (realCumulative Bs) := by
  unfold cumulative realCumulative
  rw [align_length h]
  apply align_map_same
  intro j
  exact tencl_sum (align_map_pair (align_take h (j+1)) tsum rsum
    (fun _ _ hh => tencl_sum hh))

/-- Literal cumulative checker, before normalization, for every class at once. -/
theorem cumulative_buckets_sound (rs : List Row) (parity : ℕ)
    (ps : List Box) (cs : List ℚ) (r P : ℕ → ℝ)
    (hr : ∀ i, Encl (rs.getD i default).ratio (r i))
    (hP : ∀ i, Encl (ps.getD i bone) (P i))
    (hc : ∀ i, 0 ≤ (rs.getD i default).ac)
    (hC : ∀ i, 0 ≤ cs.getD i 0) :
    Align TEncl (cumulative (residueBuckets rs parity ps cs))
      (realCumulative (realBuckets rs parity cs r P)) :=
  cumulative_sound (residueBuckets_sound rs parity ps cs r P hr hP hc hC)

/-- The actual normalization used by classMoment, including the variance
subtraction, is directed. No independently rounded probability is used. -/
theorem normalized_variance_sound (t : Triple) (T : RealTriple)
    (h : TEncl t T) (hp : 0 < t.mass.lo) :
    let mu := bdiv t.first t.mass
    let sec := bdiv t.second t.mass
    Encl mu (T.first/T.mass) ∧
      T.second/T.mass-(T.first/T.mass)^2 ≤ ((sec.hi-mu.lo^2:ℚ):ℝ) := by
  intro mu sec
  have hm : Encl mu (T.first/T.mass) := encl_div h.2.1 h.1 hp
  have hs : Encl sec (T.second/T.mass) := encl_div h.2.2 h.1 hp
  have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ (mu.lo:ℝ) by
    exact_mod_cast hm.1) hm.2.1 2
  refine ⟨hm, ?_⟩
  push_cast
  linarith only [hs.2.2,hsq]

#print axioms cumulative_buckets_sound
#print axioms normalized_variance_sound

end
end Swarm.BBFM7.TerminalIntervalDP
