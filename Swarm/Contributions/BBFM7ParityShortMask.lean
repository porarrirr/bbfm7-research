import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Parity suppression for short dyadic masks

The cone of nonnegative combinations of subproducts of a list of
nonnegative linear factors is closed under shifts and forward differences.
This supplies a high-order parity-error bound from a first-order ratio bound
on the full product, without any assumed sign of a high-order difference.
-/

namespace Swarm.BBFM7.ParityShortMask

def base : List ℝ → ℝ → ℝ
  | [], _ => 1
  | a :: L, x => (x+a)*base L x

def Cone : List ℝ → (ℝ → ℝ) → Prop
  | [], f => ∃ c : ℝ, 0 ≤ c ∧ ∀ x, f x=c
  | a :: L, f => ∃ g h : ℝ → ℝ, Cone L g ∧ Cone L h ∧
      ∀ x, f x=g x+(x+a)*h x

def shift (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x+1)
def delta (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x+1)-f x
def plus (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x+1)+f x

lemma cone_const (L : List ℝ) (c : ℝ) (hc : 0 ≤ c) :
    Cone L (fun _ => c) := by
  induction L generalizing c with
  | nil => exact ⟨c,hc,fun _ => rfl⟩
  | cons a L ih =>
    refine ⟨fun _ => c,fun _ => 0,ih c hc,ih 0 le_rfl,?_⟩
    intro x
    ring

lemma cone_base (L : List ℝ) : Cone L (base L) := by
  induction L with
  | nil => exact ⟨1,by norm_num,fun _ => rfl⟩
  | cons a L ih =>
    refine ⟨fun _ => 0,base L,cone_const L 0 le_rfl,ih,?_⟩
    intro x
    simp [base]

lemma cone_add (L : List ℝ) (f g : ℝ → ℝ)
    (hf : Cone L f) (hg : Cone L g) : Cone L (fun x => f x+g x) := by
  induction L generalizing f g with
  | nil =>
    obtain ⟨c,hc,he⟩ := hf
    obtain ⟨d,hd,hf'⟩ := hg
    exact ⟨c+d,add_nonneg hc hd,fun x => by
      change f x+g x=c+d
      rw [he x,hf' x]⟩
  | cons a L ih =>
    obtain ⟨f₀,f₁,hf₀,hf₁,hfe⟩ := hf
    obtain ⟨g₀,g₁,hg₀,hg₁,hge⟩ := hg
    refine ⟨fun x => f₀ x+g₀ x,fun x => f₁ x+g₁ x,
      ih _ _ hf₀ hg₀,ih _ _ hf₁ hg₁,?_⟩
    intro x
    change f x+g x=(f₀ x+g₀ x)+(x+a)*(f₁ x+g₁ x)
    rw [hfe x,hge x]
    ring

lemma cone_shift_delta (L : List ℝ) (f : ℝ → ℝ) (hf : Cone L f) :
    Cone L (shift f) ∧ Cone L (delta f) := by
  induction L generalizing f with
  | nil =>
    obtain ⟨c,hc,he⟩ := hf
    constructor
    · exact ⟨c,hc,fun x => he (x+1)⟩
    · exact ⟨0,le_rfl,fun x => by simp [delta,he]⟩
  | cons a L ih =>
    obtain ⟨g,h,hg,hh,he⟩ := hf
    obtain ⟨hgs,hgd⟩ := ih g hg
    obtain ⟨hhs,hhd⟩ := ih h hh
    constructor
    · refine ⟨fun x => shift g x+shift h x,shift h,
        cone_add _ _ _ hgs hhs,hhs,?_⟩
      intro x
      unfold shift
      rw [he (x+1)]
      ring
    · refine ⟨fun x => delta g x+shift h x,delta h,
        cone_add _ _ _ hgd hhs,hhd,?_⟩
      intro x
      unfold delta shift
      rw [he (x+1),he x]
      ring

lemma cone_plus (L : List ℝ) (f : ℝ → ℝ) (hf : Cone L f) :
    Cone L (plus f) :=
  cone_add L (shift f) f (cone_shift_delta L f hf).1 hf

lemma base_pos (L : List ℝ) (hn : ∀ a ∈ L, 0 ≤ a)
    (x : ℝ) (hx : 0 < x) : 0 < base L x := by
  induction L with
  | nil => norm_num [base]
  | cons a L ih =>
    have ha := hn a (by simp)
    have htail : ∀ b ∈ L, 0 ≤ b := fun b hb => hn b (by simp [hb])
    exact mul_pos (by linarith) (ih htail)

lemma cone_nonneg (L : List ℝ) (f : ℝ → ℝ) (hf : Cone L f)
    (hn : ∀ a ∈ L, 0 ≤ a) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  induction L generalizing f with
  | nil =>
    obtain ⟨c,hc,he⟩ := hf
    rw [he x]
    exact hc
  | cons a L ih =>
    obtain ⟨g,h,hg,hh,he⟩ := hf
    have ha := hn a (by simp)
    have htail : ∀ b ∈ L, 0 ≤ b := fun b hb => hn b (by simp [hb])
    rw [he x]
    exact add_nonneg (ih g hg htail) (mul_nonneg (by linarith) (ih h hh htail))

/-- Every function in the cone has adjacent ratio at most that of the
full product. The cross-multiplied version also holds for zero functions. -/
theorem cone_ratio (L : List ℝ) (f : ℝ → ℝ) (hf : Cone L f)
    (hn : ∀ a ∈ L, 0 ≤ a) (x : ℝ) (hx : 0 < x) :
    f (x+1)*base L x ≤ f x*base L (x+1) := by
  induction L generalizing f with
  | nil =>
    obtain ⟨c,hc,he⟩ := hf
    simp [base,he]
  | cons a L ih =>
    obtain ⟨g,h,hg,hh,he⟩ := hf
    have ha := hn a (by simp)
    have ht : ∀ b ∈ L, 0 ≤ b := fun b hb => hn b (by simp [hb])
    have hg' := ih g hg ht
    have hh' := ih h hh ht
    have h1 : 0 ≤ x+a := by linarith
    have h2 : 0 ≤ x+a+1 := by linarith
    have h3 := add_le_add hg' (mul_le_mul_of_nonneg_left hh' h2)
    have h4 := mul_nonneg (cone_nonneg L g hg ht x hx.le)
      (base_pos L ht (x+1) (by linarith)).le
    calc
      _ = (x+a)*(g (x+1)*base L x+(x+a+1)*(h (x+1)*base L x)) := by
        rw [he (x+1)]
        simp only [base]
        ring
      _ ≤ (x+a)*(g x*base L (x+1)+(x+a+1)*(h x*base L (x+1))) :=
        mul_le_mul_of_nonneg_left h3 h1
      _ ≤ _ := by
        rw [he x]
        simp only [base]
        nlinarith only [h4]

/-- A uniform bound on the full product's adjacent ratio controls the
difference versus the Bernoulli sum on every member of the cone. -/
theorem delta_le_theta (L : List ℝ) (f : ℝ → ℝ) (hf : Cone L f)
    (hn : ∀ a ∈ L, 0 ≤ a) (x θ : ℝ) (hx : 0 < x) (ht : θ ≤ 1)
    (hb : (1-θ)*base L (x+1) ≤ (1+θ)*base L x) :
    delta f x ≤ θ*plus f x := by
  have hr := cone_ratio L f hf hn x hx
  have h1 := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1-θ by linarith)
  have h2 := mul_le_mul_of_nonneg_left hb (cone_nonneg L f hf hn x hx.le)
  have hm : ((1-θ)*f (x+1))*base L x ≤
      ((1+θ)*f x)*base L x := by nlinarith only [h1,h2]
  have hc := le_of_mul_le_mul_right hm (base_pos L hn x hx)
  unfold delta plus
  nlinarith only [hc]

def deltaN : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | n+1, f => delta (deltaN n f)

def plusN : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | n+1, f => plus (plusN n f)

lemma cone_deltaN (L : List ℝ) (f : ℝ → ℝ) (hf : Cone L f) (n : ℕ) :
    Cone L (deltaN n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact (cone_shift_delta L (deltaN n f) ih).2

lemma cone_plusN (L : List ℝ) (f : ℝ → ℝ) (hf : Cone L f) (n : ℕ) :
    Cone L (plusN n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact cone_plus L (plusN n f) ih

/-- High-order parity suppression. This applies to the full product and
to arbitrary nonnegative combinations of its subproducts. -/
theorem parity_suppression (L : List ℝ) (f : ℝ → ℝ) (hf : Cone L f)
    (hn : ∀ a ∈ L, 0 ≤ a) (x₀ θ : ℝ) (hx₀ : 0 < x₀)
    (ht₀ : 0 ≤ θ) (ht₁ : θ ≤ 1)
    (hb : ∀ x ≥ x₀, (1-θ)*base L (x+1) ≤ (1+θ)*base L x)
    (r : ℕ) (x : ℝ) (hx : x₀ ≤ x) :
    0 ≤ deltaN r f x ∧ deltaN r f x ≤ θ^r*plusN r f x := by
  constructor
  · exact cone_nonneg L _ (cone_deltaN L f hf r) hn x (by linarith)
  · induction r generalizing x with
    | zero => simp [deltaN,plusN]
    | succ r ih =>
      calc
        deltaN (r+1) f x = delta (deltaN r f) x := rfl
        _ ≤ θ*plus (deltaN r f) x :=
          delta_le_theta L _ (cone_deltaN L f hf r) hn x θ
            (by linarith) ht₁ (hb x hx)
        _ ≤ θ*(θ^r*plusN r f (x+1)+θ^r*plusN r f x) := by
          unfold plus
          exact mul_le_mul_of_nonneg_left
            (add_le_add (ih (x+1) (by linarith)) (ih x hx)) ht₀
        _ = θ^(r+1)*plusN (r+1) f x := by
          simp only [pow_succ,plusN,plus]
          ring

/-- Quantitative transfer from an ordinary (non-alternating) convolution
to the parity-restricted one. Relative errors may have either sign. -/
theorem lc_of_relative_parity_error (A B C a b c δ ε : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hC : 0 ≤ C)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd₀ : 0 ≤ δ) (hd₁ : δ ≤ 1) (he₀ : 0 ≤ ε) (hpay : 4*ε ≤ δ)
    (hcurv : A*C ≤ (1-δ)*B^2)
    (hleft : a ≤ (1+ε)*A) (hmid : (1-ε)*B ≤ b) (hright : c ≤ (1+ε)*C) :
    a*c ≤ b^2 := by
  have he₁ : ε ≤ 1 := by linarith
  have hp : 0 ≤ (1+ε)*A := mul_nonneg (by linarith) hA
  have hm : 0 ≤ (1-ε)*B := mul_nonneg (by linarith) hB
  have h1 := mul_le_mul hleft hright hc hp
  have h2 := mul_le_mul_of_nonneg_left hcurv (sq_nonneg (1+ε))
  have h3 : (1+ε)^2*(1-δ) ≤ (1-ε)^2 := by
    have h := mul_nonneg hd₀ (show 0 ≤ (1+ε)^2-1 by nlinarith [sq_nonneg ε])
    nlinarith only [h,hpay]
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg B)
  have h5 := mul_le_mul hmid hmid hm hb
  calc
    a*c ≤ ((1+ε)*A)*((1+ε)*C) := h1
    _ = (1+ε)^2*(A*C) := by ring
    _ ≤ (1+ε)^2*((1-δ)*B^2) := h2
    _ = ((1+ε)^2*(1-δ))*B^2 := by ring
    _ ≤ (1-ε)^2*B^2 := h4
    _ = ((1-ε)*B)*((1-ε)*B) := by ring
    _ ≤ b*b := h5
    _ = b^2 := by ring

#print axioms parity_suppression
#print axioms lc_of_relative_parity_error

end Swarm.BBFM7.ParityShortMask
