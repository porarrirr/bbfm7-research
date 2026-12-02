import Swarm.Contributions.BBFM7CellMarginMoments
import Swarm.Contributions.BBFM7LiteralMarginLedger
import Swarm.Contributions.BBFM7SignedMarginAssembly

/-! Exact enumeration and summation of the low and middle arc slabs
in #422. The actual frequency interval moves continuously within the
cell; the outward integration bounds do not move with it. -/

open Finset Set MeasureTheory
open scoped BigOperators Interval

namespace Swarm.BBFM7.CellMarginFold

open ReferenceVariance OuterReferenceMoments OuterDependentMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.SignedError
open SlabSourceBounds SlabQuadrature SignedSlabPayments SignedGaussianClosure
open SignedMarginAssembly LiteralHighTail128
open ConcreteAngularTable ConcreteAngularWitness ConcreteAngularIntegral
open ConcreteLowArcIntegral LiteralTableMoments LiteralLowArcTable
open DirectedScalarReplay DirectedCoverageCross DirectedSlabGeometry
open LiteralMarginLedger CellMarginMoments

noncomputable section
set_option maxHeartbeats 8000000

abbrev L (c : Cell) (U : Option ℚ) := literalLedger c.a c.b c.N U

def vl (c : Cell) : ℚ := VlowerTable c.a c.b c.N
def aminQ (c : Cell) (U : Option ℚ) : ℚ := ConcreteAngularWitness.amin c U
def smin (c : Cell) : ℚ := sqrtDown (c.N*vl c)
def smax (c : Cell) (U : Option ℚ) : Option ℚ := U.map (fun u => sqrtUp (u*vu c))
def bcut : ℚ := 9/32
def lowAl (i : ℕ) : ℚ := bcut*(i:ℚ)/8
def lowBu (i : ℕ) : ℚ := min bcut (bcut*((i+1:ℕ):ℚ)/8)
def lowLower (c : Cell) (i : ℕ) : ℚ := lowAl i*smin c
def lowUpper (c : Cell) (U : Option ℚ) (i : ℕ) : Option ℚ :=
  if i<8 then some (lowBu i*smin c) else (smax c U).map (bcut*·)

def lowTriple (c : Cell) (U : Option ℚ) (i : ℕ) : ℚ×ℚ×ℚ :=
  let B := lowBu i
  let a := lowLower c i
  let b := lowUpper c U i
  let J := moment (lowD c B) a b 6
  let K := lowReward c B a b 3 2
  (lowReward c B a b 3 1,lowReward c B a b 4 1,
    up (min ((L c U).An*J) ((L c U).Ap*sqrtUp (J*K))))

def lowTotal (c : Cell) (U : Option ℚ) : ℚ×ℚ×ℚ :=
  (List.range 9).foldl (fun (x,y,z) i =>
    let t := lowTriple c U i
    (x+t.1,y+t.2.1,z+t.2.2)) (0,0,0)

def wholeUpper (c : Cell) (U : Option ℚ) := (smax c U).map (bcut*·)

def midBreak (i : ℕ) : ℚ := if i=0 then bcut else ((i+4:ℕ):ℚ)/16
def midEnd (i : ℕ) : ℚ := if i<28 then midBreak (i+1) else 2
def midLower (c : Cell) (i : ℕ) : ℚ := midBreak i*smin c
def midUpper (c : Cell) (U : Option ℚ) (i : ℕ) : Option ℚ :=
  if midBreak i<2 then some (midEnd i*smin c) else (smax c U).map (2*·)
def midPay (c : Cell) (U : Option ℚ) (i : ℕ) : ℚ :=
  let gs := groups (rows c) (some (midEnd i))
  DirectedScalarReplay.reward gs c.N (midLower c i) (midUpper c U i)
    (damp gs c.N 0 (vu c)) 2 (vu c) 1

def midTotal (c : Cell) (U : Option ℚ) := sumQ ((List.range 29).map (midPay c U))
def highPay (c : Cell) : ℚ :=
  tailExp2 (sqrtDown c.N/25) (2*smin c)+2*tailExp2 (sqrtDown c.N/80) (8*smin c)

lemma lowTotal_eq (c : Cell) (U : Option ℚ) :
    lowTotal c U = (∑ i∈range 9,(lowTriple c U i).1,
      ∑ i∈range 9,(lowTriple c U i).2.1,
      ∑ i∈range 9,(lowTriple c U i).2.2) := by
  have go (n : ℕ) :
      (List.range n).foldl (fun (x,y,z) i =>
        let t := lowTriple c U i
        (x+t.1,y+t.2.1,z+t.2.2)) (0,0,0) =
      (∑ i∈range n,(lowTriple c U i).1,
        ∑ i∈range n,(lowTriple c U i).2.1,
        ∑ i∈range n,(lowTriple c U i).2.2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,ih]
      simp [Finset.sum_range_succ]
  exact go 9

/-- The literal checker uses exactly these 29 middle slabs, including
the (2,2) pair for the moving last endpoint. Closed rational decision
is only an identity of short lists, not curvature acceptance. -/
lemma middlePairs :
    let xs := bcut::((List.range 33).map (fun i => (i:ℚ)/16)).filter (fun s => s>bcut)
    xs.zip (xs.drop 1++[2]) = (List.range 29).map (fun i => (midBreak i,midEnd i)) := by
  decide +kernel

lemma lowLedger_eq (c : Cell) (U : Option ℚ) :
    (L c U).e6=min (lowTotal c U).1 (lowReward c bcut 0 (wholeUpper c U) 3 1) ∧
    (L c U).e8=min (lowTotal c U).2.1 (lowReward c bcut 0 (wholeUpper c U) 4 1) ∧
    (L c U).ep=min (lowTotal c U).2.2
      (up ((L c U).An*moment (lowD c bcut) 0 (wholeUpper c U) 6)) := by
  unfold L literalLedger lowTotal lowTriple lowReward lowD
    wholeUpper lowLower lowUpper lowAl lowBu smin smax vl vu rows
    VlowerTable VupperTable VlowerTerm bcut
  exact ⟨rfl,rfl,rfl⟩

private lemma filter_rows (a b : ℚ) :
    (List.map (row a b) (List.range 19)).filter (fun r => decide (r.j ≥ 9)) =
      (List.range 10).map (fun j => row a b (9+j)) := by
  have hj : ∀ q, (row a b q).j = q := fun _ => rfl
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.filter_append, List.filter_cons, List.filter_nil, hj]
  norm_num

lemma middleLedger_eq (c : Cell) (U : Option ℚ) :
    (L c U).t2=midTotal c U+highPay c := by
  unfold L literalLedger midTotal highPay smin vl VlowerTable VlowerTerm
    midPay midLower midUpper smax vu VupperTable rows
  have hm := middlePairs
  dsimp only [bcut] at hm ⊢
  erw [hm]
  simp only [List.map_map,Function.comp_def,smin,vl,VlowerTable,VlowerTerm,filter_rows]
  ring

/-- Positivity of a rounded upper integral is not assumed for an
empty clamped slab. Extract its concrete physical witness and
bound the zero integral. -/
lemma actual_reward_nonneg (c : Cell) (hc : CellOK c) (B : ℚ) (q : ℕ)
    (hB : 0≤B) (hvu : 0<vu c)
    (hd : 0<damp (groups (rows c) (some B)) c.N q (vu c))
    (a : ℚ) (b : Option ℚ) (ha : 0≤a) (hab : ∀ v,b=some v→a≤v) (n : ℕ) :
    0≤(DirectedScalarReplay.reward (groups (rows c) (some B)) c.N a b
        (damp (groups (rows c) (some B)) c.N q (vu c)) (2*n) (vu c) 1:ℝ) := by
  obtain ⟨w,hw,_,_,hpay⟩ := directed_reward_witness c hc (some B) hB q hvu hd
    a b ha hab n 1 (by decide)
  have h := rewardPayment_sound w (a:ℝ) (a:ℝ) (a:ℝ)
    (b.map (fun y => (y:ℝ))) n hw.dampPos hw.extraNonneg hw.fracNonneg hw.fracLe
    (by exact_mod_cast ha) le_rfl le_rfl
    (map_upper b (a:ℝ) (fun v hv => by exact_mod_cast hab v hv))
  rw [intervalIntegral.integral_same] at h
  exact h.trans (by simpa only [onePayment] using hpay)

lemma up_mono (x y : ℚ) (h : x≤y) : up x≤up y := by
  unfold DirectedScalarReplay.up down
  have hg : (0:ℚ)≤grid := by norm_num [grid]
  have hfloor : ⌊-y*(grid:ℚ)⌋≤⌊-x*(grid:ℚ)⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (neg_le_neg h) hg)
  have hdiv : ((⌊-y*(grid:ℚ)⌋:ℤ):ℚ)/(grid:ℚ)≤
      ((⌊-x*(grid:ℚ)⌋:ℤ):ℚ)/(grid:ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hfloor) hg
  exact neg_le_neg hdiv

/-- The three separate low-arc minima are legitimate: each global
bound and each summed slab bound refers to the very same integral.
In particular, a minimizing layer for one term is never reused
for another term or for the power-two mixed reward. -/
theorem combine_low_minima (c : Cell) (U : Option ℚ)
    (b4 b3 bx : ℝ) (hb4 : 0≤b4) (hbx : 0≤bx)
    (h4s : (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorFourth c.m c.lam s)≤
      b4*(lowTotal c U).1)
    (h6s : (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorPair c.m c.lam s)≤
      (b3^2/2)*(lowTotal c U).2.1)
    (hxs : (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorCross c.m c.lam s)≤
      bx*(lowTotal c U).2.2)
    (h4g : (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorFourth c.m c.lam s)≤
      b4*(lowReward c bcut 0 (wholeUpper c U) 3 1:ℝ))
    (h6g : (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorPair c.m c.lam s)≤
      (b3^2/2)*(lowReward c bcut 0 (wholeUpper c U) 4 1:ℝ))
    (hxg : (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorCross c.m c.lam s)≤
      bx*(up ((L c U).An*moment (lowD c bcut) 0 (wholeUpper c U) 6):ℝ)) :
    (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorFourth c.m c.lam s)+
    (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorPair c.m c.lam s)+
    (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorCross c.m c.lam s)≤
      b4*((L c U).e6:ℝ)+(b3^2/2)*((L c U).e8:ℝ)+bx*((L c U).ep:ℝ) := by
  obtain ⟨e6,e8,ep⟩ := lowLedger_eq c U
  rw [e6,e8,ep]
  push_cast [Rat.cast_min]
  have h4 := le_min h4s h4g
  have h6 := le_min h6s h6g
  have hx := le_min hxs hxg
  rw [←mul_min_of_nonneg _ _ hb4] at h4
  rw [←mul_min_of_nonneg _ _ (by positivity : 0≤b3^2/2)] at h6
  rw [←mul_min_of_nonneg _ _ hbx] at hx
  linarith only [h4,h6,hx]

end
#print axioms lowTotal_eq
#print axioms lowLedger_eq
#print axioms middleLedger_eq
#print axioms combine_low_minima

end Swarm.BBFM7.CellMarginFold
