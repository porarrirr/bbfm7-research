import Swarm.Contributions.BBFM7TerminalResidueReplay
import Swarm.Contributions.BBFM7TerminalSignedMoments

/-! Real semantics of the positive directed arithmetic in the terminal
certificate. This file does not trust the output of a rational operation. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.TerminalIntervalSoundness
open PositiveCarryReplay
open PositiveCarryResidue
open FiniteGeometricCompletion TerminalResidueMixture

noncomputable section

def Encl (b : Box) (x : ℝ) : Prop :=
  0 ≤ b.lo ∧ (b.lo:ℝ) ≤ x ∧ x ≤ (b.hi:ℝ)

lemma Encl.nonneg {b : Box} {x : ℝ} (h : Encl b x) : 0≤x :=
  (by exact_mod_cast h.1 : (0:ℝ)≤(b.lo:ℝ)).trans h.2.1

lemma Encl.hi_nonneg {b : Box} {x : ℝ} (h : Encl b x) : 0≤b.hi := by
  exact_mod_cast h.nonneg.trans h.2.2

lemma downAt_nonneg (s : ℕ) (hs : 0<s) (x : ℚ) (hx : 0≤x) :
    0≤downAt s x := by
  unfold downAt
  apply div_nonneg _ (by positivity)
  have h : (0:ℤ)≤⌊x*(s:ℚ)⌋ := Int.floor_nonneg.mpr (mul_nonneg hx (by positivity))
  exact_mod_cast h

lemma round_encl (b : Box) (x : ℝ) (h : Encl b x) :
    Encl (roundBox b) x := by
  refine ⟨downAt_nonneg fineGrid (by decide) _ h.1,?_,?_⟩
  · exact (by exact_mod_cast downAt_le fineGrid (by decide) b.lo :
      ((downAt fineGrid b.lo:ℚ):ℝ)≤(b.lo:ℝ)).trans h.2.1
  · exact h.2.2.trans (by exact_mod_cast le_upAt fineGrid (by decide) b.hi)

lemma point_encl (q : ℚ) (hq : 0≤q) : Encl (point q) (q:ℝ) :=
  round_encl _ _ ⟨hq,le_rfl,le_rfl⟩

lemma zero_encl : Encl bzero 0 := by norm_num [Encl,bzero]
lemma one_encl : Encl bone 1 := by norm_num [Encl,bone]

lemma add_encl (a b : Box) (x y : ℝ) (ha : Encl a x) (hb : Encl b y) :
    Encl (badd a b) (x+y) := by
  refine ⟨add_nonneg ha.1 hb.1,?_,?_⟩
  · simpa only [badd,Rat.cast_add] using add_le_add ha.2.1 hb.2.1
  · simpa only [badd,Rat.cast_add] using add_le_add ha.2.2 hb.2.2

lemma exact_mul_encl (a b : Box) (x y : ℝ) (ha : Encl a x) (hb : Encl b y) :
    Encl (exactMul a b) (x*y) := by
  have ha0 : (0:ℝ)≤(a.lo:ℝ) := by exact_mod_cast ha.1
  have hbhi : (0:ℝ)≤(b.hi:ℝ) := by exact_mod_cast hb.hi_nonneg
  refine ⟨mul_nonneg ha.1 hb.1,?_,?_⟩
  · simpa only [exactMul,Rat.cast_mul] using
      mul_le_mul ha.2.1 hb.2.1 (by exact_mod_cast hb.1) ha.nonneg
  · simpa only [exactMul,Rat.cast_mul] using
      mul_le_mul ha.2.2 hb.2.2 hb.nonneg (by exact_mod_cast ha.hi_nonneg)

lemma mul_encl (a b : Box) (x y : ℝ) (ha : Encl a x) (hb : Encl b y) :
    Encl (bmul a b) (x*y) :=
  round_encl _ _ (exact_mul_encl _ _ _ _ ha hb)

lemma pow_encl (a : Box) (x : ℝ) (ha : Encl a x) (n : ℕ) :
    Encl (bpow a n) (x^n) := by
  refine ⟨pow_nonneg ha.1 _,?_,?_⟩
  · simpa only [bpow,Rat.cast_pow] using
      pow_le_pow_left₀ (by exact_mod_cast ha.1 : (0:ℝ)≤(a.lo:ℝ)) ha.2.1 n
  · simpa only [bpow,Rat.cast_pow] using
      pow_le_pow_left₀ ha.nonneg ha.2.2 n

lemma div_encl (a b : Box) (x y : ℝ) (ha : Encl a x) (hb : Encl b y)
    (hpos : 0<b.lo) : Encl (bdiv a b) (x/y) := by
  have hbl : (0:ℝ)<(b.lo:ℝ) := by exact_mod_cast hpos
  have hy : 0<y := hbl.trans_le hb.2.1
  have hbh : (0:ℝ)<(b.hi:ℝ) := hy.trans_le hb.2.2
  apply round_encl
  refine ⟨div_nonneg ha.1 hb.hi_nonneg,?_,?_⟩
  · push_cast
    exact (div_le_div_iff₀ hbh hy).2
      ((mul_le_mul_of_nonneg_right ha.2.1 hy.le).trans
        (mul_le_mul_of_nonneg_left hb.2.2 ha.nonneg))
  · push_cast
    exact (div_le_div_iff₀ hy hbl).2
      ((mul_le_mul_of_nonneg_left hb.2.1 ha.nonneg).trans
        (mul_le_mul_of_nonneg_right ha.2.2 hy.le))

def RTriple := ℝ×ℝ×ℝ
def rz : RTriple := (0,0,0)
def ro : RTriple := (1,0,0)

def Encl3 (t : Triple) (x : RTriple) : Prop :=
  Encl t.mass x.1 ∧ Encl t.first x.2.1 ∧ Encl t.second x.2.2

lemma zero3 : Encl3 tzero rz := ⟨zero_encl,zero_encl,zero_encl⟩
lemma one3 : Encl3 tone ro := ⟨one_encl,zero_encl,zero_encl⟩

lemma add3 (p q : Triple) (x y : RTriple) (hp : Encl3 p x) (hq : Encl3 q y) :
    Encl3 (tadd p q) (addMoments x y) :=
  ⟨add_encl _ _ _ _ hp.1 hq.1,add_encl _ _ _ _ hp.2.1 hq.2.1,
    add_encl _ _ _ _ hp.2.2 hq.2.2⟩

lemma shift3 (p : Triple) (x : RTriple) (c w : Box) (C W : ℝ)
    (hp : Encl3 p x) (hc : Encl c C) (hw : Encl w W) :
    Encl3 (shift p c w) (shiftMoments C W x) := by
  refine ⟨mul_encl _ _ _ _ hw hp.1,
    mul_encl _ _ _ _ hw (add_encl _ _ _ _ hp.2.1 (mul_encl _ _ _ _ hc hp.1)),?_⟩
  have hcs := mul_encl _ _ _ _ hc hp.2.1
  have hcc := mul_encl _ _ _ _ hc hc
  have h := mul_encl _ _ _ _ hw
    (add_encl _ _ _ _ hp.2.2 (add_encl _ _ _ _ (add_encl _ _ _ _ hcs hcs)
      (mul_encl _ _ _ _ hcc hp.1)))
  convert h using 1 <;> simp only [shift,shiftMoments] <;> ring

def rsum (xs : List RTriple) : RTriple := xs.foldl addMoments rz

lemma addMoments_assoc (a b c : RTriple) :
    addMoments (addMoments a b) c = addMoments a (addMoments b c) := by
  rcases a with ⟨a,b,c'⟩
  rcases b with ⟨d,e,f⟩
  rcases c with ⟨g,h,i⟩
  simp only [addMoments,add_assoc]

lemma addMoments_zero (a : RTriple) : addMoments rz a=a := by
  rcases a with ⟨a,b,c⟩
  simp [addMoments,rz]

lemma tadd_assoc (a b c : Triple) :
    tadd (tadd a b) c=tadd a (tadd b c) := by
  rcases a with ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩
  rcases b with ⟨⟨g,h⟩,⟨i,j⟩,⟨k,l⟩⟩
  rcases c with ⟨⟨m,n⟩,⟨o,p⟩,⟨q,r⟩⟩
  simp [tadd,badd,add_assoc]

lemma fold_encl (xs : List Triple) (ys : List RTriple)
    (h : List.Forall₂ Encl3 xs ys) (p : Triple) (x : RTriple)
    (hp : Encl3 p x) :
    Encl3 (xs.foldl tadd p) (ys.foldl addMoments x) := by
  induction h generalizing p x with
  | nil => exact hp
  | cons hab htail ih =>
    exact ih _ _ (add3 _ _ _ _ hp hab)

theorem tsum_encl (xs : List Triple) (ys : List RTriple)
    (h : List.Forall₂ Encl3 xs ys) : Encl3 (tsum xs) (rsum ys) :=
  fold_encl xs ys h _ _ zero3

/-- The exact natural square-root witness used in the *existing* replay.
No floating point, and no external oracle. -/
theorem sqrt_bounds (x : ℚ) (hx : 0≤x) :
    (sl x:ℝ)≤Real.sqrt (x:ℝ) ∧ Real.sqrt (x:ℝ)≤(su x:ℝ) := by
  let A : ℕ := x.num.toNat*grid*grid
  let B : ℕ := x.den
  let q : ℕ := A/B
  let s : ℕ := Nat.sqrt q
  have hnum : 0≤x.num := Rat.num_nonneg.mpr hx
  have hB : 0<B := by dsimp [B]; positivity
  have hlo : s^2*B≤A := (Nat.le_div_iff_mul_le hB).mp (Nat.sqrt_le' q)
  have hhi : A<(s+1)^2*B := (Nat.div_lt_iff_lt_mul hB).mp (by
    simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' q)
  have hBR : 0<(B:ℝ) := by exact_mod_cast hB
  have hg : 0<(grid:ℝ) := by norm_num [grid]
  have hgs : 0<(grid:ℝ)^2 := sq_pos_of_pos hg
  have hnat : (x.num.toNat:ℤ)=x.num := Int.toNat_of_nonneg hnum
  have hnatR : (x.num.toNat:ℝ)=(x.num:ℝ) := by exact_mod_cast hnat
  have hxR : (x:ℝ)=(x.num.toNat:ℝ)/(B:ℝ) := by rw [Rat.cast_def,hnatR]
  have hloR : (s:ℝ)^2*(B:ℝ)≤(x.num.toNat:ℝ)*(grid:ℝ)*(grid:ℝ) := by
    exact_mod_cast hlo
  have hhiR : (x.num.toNat:ℝ)*(grid:ℝ)*(grid:ℝ)<((s:ℝ)+1)^2*(B:ℝ) := by
    exact_mod_cast hhi
  have hl : (sl x:ℝ)=(s:ℝ)/(grid:ℝ) := by simp [sl,s,q,A,B]
  have hu : (su x:ℝ)=((s:ℝ)+1)/(grid:ℝ) := by
    rw [su,Rat.cast_add,hl]
    push_cast
    ring
  have hs0 : 0≤(s:ℝ)/grid := by positivity
  have hs1 : 0≤((s:ℝ)+1)/grid := by positivity
  have hx0 : 0≤(x:ℝ) := by exact_mod_cast hx
  have hl2 : ((s:ℝ)/grid)^2≤(x:ℝ) := by
    rw [hxR,div_pow]
    apply (div_le_div_iff₀ hgs hBR).2
    nlinarith only [hloR]
  have hu2 : (x:ℝ)≤(((s:ℝ)+1)/grid)^2 := by
    rw [hxR,div_pow]
    apply (div_le_div_iff₀ hBR hgs).2
    nlinarith only [hhiR]
  rw [hl,hu]
  constructor
  · by_contra! h
    nlinarith only [Real.sq_sqrt hx0,Real.sqrt_nonneg (x:ℝ),hs0,hl2,
      mul_pos (sub_pos.mpr h) (show 0<(s:ℝ)/grid+Real.sqrt (x:ℝ) by linarith)]
  · by_contra! h
    nlinarith only [Real.sq_sqrt hx0,Real.sqrt_nonneg (x:ℝ),hs1,hu2,
      mul_pos (sub_pos.mpr h) (show 0<Real.sqrt (x:ℝ)+((s:ℝ)+1)/grid by linarith)]

/-- The directed first/second geometric payments are monotone in the
actual ratio. The proof explicitly pays both denominators. -/
lemma geo_mu_mono (p q : ℝ) (hp : 0≤p) (hpq : p≤q) (hq : q<1) :
    mu p≤mu q := by
  unfold mu
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith only [hpq]

lemma geo_var_mono (p q : ℝ) (hp : 0≤p) (hpq : p≤q) (hq : q<1) :
    variance p≤variance q := by
  unfold variance
  apply (div_le_div_iff₀ (by positivity : 0<(1-p)^2)
    (by positivity : 0<(1-q)^2)).2
  have hs : (1-q)^2≤(1-p)^2 := by
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc
    _ ≤ p*(1-p)^2 := mul_le_mul_of_nonneg_left hs hp
    _ ≤ _ := mul_le_mul_of_nonneg_right hpq (sq_nonneg _)

def PairEncl (q : Box×ℚ) (p : ℝ×ℝ) : Prop :=
  Encl q.1 p.1 ∧ q.1.hi<1 ∧ 0≤q.2 ∧ p.2=(q.2:ℝ)

def foldStep (a : ℚ×ℚ×ℚ) (pc : Box×ℚ) : ℚ×ℚ×ℚ :=
  let (ml,mh,V) := a
  let (p,c) := pc
  (ml+c*p.lo/(1-p.lo),mh+c*p.hi/(1-p.hi),V+c*c*p.hi/(1-p.hi)^2)

lemma pair_good (qs : List (Box×ℚ)) (rs : List (ℝ×ℝ))
    (h : List.Forall₂ PairEncl qs rs) : Good rs := by
  induction h with
  | nil => trivial
  | cons hq _ ih =>
    exact ⟨hq.1.nonneg,hq.1.2.2.trans_lt (by exact_mod_cast hq.2.1),
      by rw [hq.2.2.2]; exact_mod_cast hq.2.2.1,ih⟩

lemma pair_mean_var (q : Box×ℚ) (p : ℝ×ℝ) (h : PairEncl q p) :
    ((q.2*q.1.lo/(1-q.1.lo):ℚ):ℝ)≤p.2*mu p.1 ∧
    p.2*mu p.1≤((q.2*q.1.hi/(1-q.1.hi):ℚ):ℝ) ∧
    p.2^2*variance p.1≤((q.2*q.2*q.1.hi/(1-q.1.hi)^2:ℚ):ℝ) := by
  have hc : (0:ℝ)≤(q.2:ℝ) := by exact_mod_cast h.2.2.1
  have hl : (0:ℝ)≤(q.1.lo:ℝ) := by exact_mod_cast h.1.1
  have hh : (q.1.hi:ℝ)<1 := by exact_mod_cast h.2.1
  have hp : p.1<1 := h.1.2.2.trans_lt hh
  rw [h.2.2.2]
  constructor
  · push_cast
    simpa only [mu,mul_div_assoc] using
      mul_le_mul_of_nonneg_left (geo_mu_mono _ _ hl h.1.2.1 hp) hc
  constructor
  · push_cast
    simpa only [mu,mul_div_assoc] using
      mul_le_mul_of_nonneg_left (geo_mu_mono _ _ h.1.nonneg h.1.2.2 hh) hc
  · push_cast
    simpa only [variance,pow_two,mul_div_assoc] using
      mul_le_mul_of_nonneg_left (geo_var_mono _ _ h.1.nonneg h.1.2.2 hh)
        (sq_nonneg (q.2:ℝ))

def MVEncl (q : ℚ×ℚ×ℚ) (mu v : ℝ) : Prop :=
  (q.1:ℝ)≤mu ∧ mu≤(q.2.1:ℝ) ∧ v≤(q.2.2:ℝ)

theorem fold_moments (qs : List (Box×ℚ)) (rs : List (ℝ×ℝ))
    (hp : List.Forall₂ PairEncl qs rs) (q : ℚ×ℚ×ℚ) (m v : ℝ)
    (hq : MVEncl q m v) :
    MVEncl (qs.foldl foldStep q) (m+totalMean rs) (v+totalVariance rs) := by
  induction hp generalizing q m v with
  | nil => simpa [totalMean,totalVariance] using hq
  | @cons a b qs rs hab htail ih =>
    have hb := pair_mean_var a b hab
    have hn : MVEncl (foldStep q a) (m+b.2*mu b.1) (v+b.2^2*variance b.1) := by
      rcases q with ⟨ql,qh,qv⟩
      rcases a with ⟨p,c⟩
      refine ⟨?_,?_,?_⟩
      · simpa only [foldStep,Rat.cast_add] using add_le_add hq.1 hb.1
      · simpa only [foldStep,Rat.cast_add] using add_le_add hq.2.1 hb.2.1
      · simpa only [foldStep,Rat.cast_add] using add_le_add hq.2.2 hb.2.2
    simpa only [List.foldl_cons,totalMean,totalVariance,add_assoc] using
      ih _ _ _ hn

/-- Directed normalized classMoments is sound for its original triple,
provided the triple encloses the real raw moments. No assumption about
the normalized mean, variance, or output of the rational fold remains. -/
theorem classMoment_sound (ps : List Box) (cs : List ℚ) (t : Triple)
    (rs : List (ℝ×ℝ)) (x : RTriple) (out : ℚ×ℚ×ℚ)
    (ht : Encl3 t x) (hp : List.Forall₂ PairEncl (ps.zip cs) rs)
    (ha : TerminalResidueReplay.classMoment ps cs t=some out) :
    0<x.1 ∧ MVEncl out (x.2.1/x.1+totalMean rs)
      (x.2.2/x.1-(x.2.1/x.1)^2+totalVariance rs) := by
  have hpos : 0<t.mass.lo := by
    by_contra! hn
    simp [TerminalResidueReplay.classMoment,hn] at ha
  let mbox := bdiv t.first t.mass
  let sbox := bdiv t.second t.mass
  let v0 := sbox.hi-mbox.lo^2
  have hm := div_encl t.first t.mass x.2.1 x.1 ht.2.1 ht.1 hpos
  have hs := div_encl t.second t.mass x.2.2 x.1 ht.2.2 ht.1 hpos
  have hx : 0<x.1 := (by exact_mod_cast hpos : (0:ℝ)<(t.mass.lo:ℝ)).trans_le ht.1.2.1
  have hguard : ¬(v0<0 ∨ mbox.lo<0) := by
    intro hh
    simp [TerminalResidueReplay.classMoment,not_le.mpr hpos,mbox,sbox,v0] at ha
    -- The displayed if guard is the same expression by definitional equality.
    exact False.elim (by simpa [mbox,sbox,v0,hh] using ha)
  have hml0 : (0:ℝ)≤(mbox.lo:ℝ) := by exact_mod_cast hm.1
  have hvar : x.2.2/x.1-(x.2.1/x.1)^2≤(v0:ℝ) := by
    have hsq := pow_le_pow_left₀ hml0 hm.2.1 2
    change _≤((sbox.hi-mbox.lo^2:ℚ):ℝ)
    push_cast
    exact sub_le_sub hs.2.2 hsq
  have hi : MVEncl (mbox.lo,mbox.hi,v0) (x.2.1/x.1)
      (x.2.2/x.1-(x.2.1/x.1)^2) := ⟨hm.2.1,hm.2.2,hvar⟩
  let q := (ps.zip cs).foldl foldStep (mbox.lo,mbox.hi,v0)
  have hf := fold_moments _ _ hp _ _ _ hi
  have he : out=(down q.1,up q.2.1,up q.2.2) := by
    have hh : TerminalResidueReplay.classMoment ps cs t =
        some (down q.1,up q.2.1,up q.2.2) := by
      simp only [TerminalResidueReplay.classMoment,not_le.mpr hpos,if_false]
      change (if v0<0 ∨ mbox.lo<0 then none else
        some (down q.1,up q.2.1,up q.2.2))=_
      rw [ite_eq_right hguard]
    exact Option.some.inj (ha.symm.trans hh)
  refine ⟨hx,?_⟩
  rw [he]
  have hd : ((down q.1:ℚ):ℝ)≤(q.1:ℝ) := by
    exact_mod_cast downAt_le grid (by decide) q.1
  have hu : (q.2.1:ℝ)≤((up q.2.1:ℚ):ℝ) := by
    exact_mod_cast le_upAt grid (by decide) q.2.1
  have hv : (q.2.2:ℝ)≤((up q.2.2:ℚ):ℝ) := by
    exact_mod_cast le_upAt grid (by decide) q.2.2
  exact ⟨hd.trans hf.1,hf.2.1.trans hu,hf.2.2.trans hv⟩

end

#print axioms sqrt_bounds
#print axioms shift3
#print axioms fold_moments
#print axioms classMoment_sound
end Swarm.BBFM7.TerminalIntervalSoundness
