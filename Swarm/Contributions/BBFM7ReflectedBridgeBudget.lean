import Swarm.Contributions.BBFM7ReflectedWedgeMetric

/-! The geometric hypotheses for the reflected budget use only ordered
triangles, including for the two central bridges. -/

open Finset
open scoped BigOperators

namespace BBFM7.ReflectedWedgeMetric

def refl (a b i : ℤ) : ℤ := a + b - i

def sideWeight (W : ℤ → ℤ → ℝ) (a b i j : ℤ) : ℝ :=
  W i j + W (refl a b i) (refl a b j)

def crossWeight (W : ℤ → ℤ → ℝ) (a b i j : ℤ) : ℝ :=
  W i (refl a b j) + W j (refl a b i)

def bridgeA (W : ℤ → ℤ → ℝ) (a b i : ℤ) : ℝ :=
  W i a + W b (refl a b i)

def bridgeB (W : ℤ → ℤ → ℝ) (a b i : ℤ) : ℝ :=
  W i b + W a (refl a b i)

/-- All the actual bridge weights satisfy the abstract metric budget.
For a=b take q=0; the two equal bridge weights then represent the
single central signed difference. For a<b the result pays both bridges. -/
theorem reflected_bridge_budget (s : Finset ℤ) (a b : ℤ)
    (W : ℤ → ℤ → ℝ) (d l : ℤ → ℝ) (q : ℝ)
    (hab : a ≤ b) (hs : ∀ i ∈ s, i < a)
    (hsym : ∀ i j, W i j = W j i)
    (htri : ∀ i t j, i ≤ t → t ≤ j → W i j ≤ W i t + W t j)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hl : ∀ i ∈ s, 0 ≤ l i) (hq : 0 ≤ q)
    (hD : ∀ i ∈ s, ∀ j ∈ s, i < j →
      0 ≤ d i * l j - l i * d j) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, sideWeight W a b i j *
        |d i * l j - l i * d j|) / 2 +
      (∑ i ∈ s, d i) * (∑ i ∈ s, (bridgeA W a b i + bridgeB W a b i) * l i) -
      (∑ i ∈ s, ∑ j ∈ s, crossWeight W a b i j * d i * l j) +
      q * (∑ i ∈ s, (bridgeA W a b i - bridgeB W a b i) * d i) +
      2 * (∑ i ∈ s, d i) * q * W a b := by
  have hsideSym : ∀ i j, sideWeight W a b i j = sideWeight W a b j i := by
    intro i j
    unfold sideWeight
    rw [hsym i j, hsym (refl a b i) (refl a b j)]
  have hK : ∀ i ∈ s, ∀ j ∈ s, i < j →
      (bridgeA W a b i + bridgeB W a b i) / 2 -
        (bridgeA W a b j + bridgeB W a b j) / 2 ≤ sideWeight W a b i j := by
    intro i hi j hj hij
    have hia := hs i hi
    have hja := hs j hj
    have h1 := htri i j a (by omega) (by omega)
    have h2 := htri i j b (by omega) (by omega)
    have h3 := htri a (refl a b j) (refl a b i)
      (by unfold refl; omega) (by unfold refl; omega)
    have h4 := htri b (refl a b j) (refl a b i)
      (by unfold refl; omega) (by unfold refl; omega)
    rw [hsym (refl a b j) (refl a b i)] at h3 h4
    unfold bridgeA bridgeB sideWeight
    linarith only [h1,h2,h3,h4]
  have hpoint := ordered_pointwise s d l
    (fun i => (bridgeA W a b i + bridgeB W a b i) / 2)
    (sideWeight W a b) hsideSym hD hK
  have hcross : ∀ i ∈ s, ∀ j ∈ s,
      crossWeight W a b i j ≤
        (bridgeA W a b i + bridgeB W a b i) / 2 +
        (bridgeA W a b j + bridgeB W a b j) / 2 := by
    intro i hi j hj
    have hia := hs i hi
    have hja := hs j hj
    have h1 := htri i a (refl a b j)
      (by omega) (by unfold refl; omega)
    have h2 := htri i b (refl a b j)
      (by omega) (by unfold refl; omega)
    have h3 := htri j a (refl a b i)
      (by omega) (by unfold refl; omega)
    have h4 := htri j b (refl a b i)
      (by omega) (by unfold refl; omega)
    unfold crossWeight bridgeA bridgeB
    linarith only [h1,h2,h3,h4]
  have hAB : ∀ i ∈ s, bridgeB W a b i ≤ bridgeA W a b i + 2 * W a b := by
    intro i hi
    have hia := hs i hi
    have h1 := htri i a b (by omega) hab
    have h2 := htri a b (refl a b i) hab (by unfold refl; omega)
    unfold bridgeA bridgeB
    linarith only [h1,h2]
  exact metric_budget_two_bridges s d l (bridgeA W a b) (bridgeB W a b)
    (sideWeight W a b) (crossWeight W a b) q (W a b)
    hd hl hq hpoint hcross hAB

end BBFM7.ReflectedWedgeMetric
