# Stronger conditional lag tails by simultaneous dyadic suffix translation

Status: mathematical lemma with a new Lean candidate; no proof of the original conjecture, and no local Lean verification. Refs #1, #152, #105, #160, #162.

For a suffix beginning at scale i, write n=floor(m/2^i), n_j=floor(n/2^j), b_j=n_j mod 2, and l_j=n_j-j_j (the second j in j_j denotes the actual block index). The original path restriction j_(t+1)<=floor(j_t/2) is exactly l_t<=2*l_(t+1)+b_t. The conditional prefix restriction is a<=l_0<=u, where u=n or n-1 for the positive-core cap at the root. All later lag coordinates obey 0<=l_t<=n_t. A suffix law with nonnegative factors r_t has weight W(l)=product r_t^l_t; this includes the real tilt and the modulus-reweighted factors in #160.

For arbitrary h>=0 put d_t=floor(h/2^t). On the event l_0>=a+h, induction using b_t<=1 gives l_t>=d_t. Define l'_t=l_t-d_t simultaneously, rather than translating only the first lag. Because d_t>=2*d_(t+1),

    l'_t - 2*l'_(t+1)
      = l_t - 2*l_(t+1) - (d_t-2*d_(t+1))
      <= b_t.

All capacities remain valid and a<=l'_0<=u. The map is injective (the displacement vector is fixed, and no coordinate is truncated). Also W(l)=(product r_t^d_t) W(l'). Summing over the image, using nonnegative weights, gives

    Z(a+h,u) <= Z(a,u) * product_t r_t^floor(h/2^t).

If Z(a,u)>0 this is the conditional survival bound for the actual suffix excess e=l_0-a. No coordinate independence, PC/LC of a preceding row, or monotonicity hypothesis on the conditional suffix partition function is used. Conditioning on a fixed preceding prefix supplies a and preserves the bound.

The Lean module Swarm/Contributions/BBFM7DownstreamLagShift.lean uses actual finite dyadic lag constraints (including their parity slack), proves their preservation and injectivity, and gives suffix_tail_payment for unnormalized finite weights. The path-expansion link to the protected numerator still needs source-level formalization via #105.

## Quantitative effect

If the current and next ratios are both <=q<1 and the remaining factors are <=1, this improves q^h to q^(h+floor(h/2)). It also applies with arbitrary scale-dependent nonnegative factors, although the product may then exceed the older estimate if some factors exceed 1.

For two fine scales with q=51/100, write s=q^3. The exact survival sums give

    E[e] <= (q+s)/(1-s) = 642651/867349 < 0.741
    E[e^2] <= (q*(1+3*s)+s*(3+s))/(1-s)^2
            = 1128505317801/752294287801 < 1.501.

These replace the one-coordinate geometric budgets q/(1-q) ~=1.041 and q*(1+q)/(1-q)^2 ~=3.207. They follow by separating even and odd h in the identities E[e]=sum_(h>=1) Pr(e>=h), E[e^2]=sum_(h>=1)(2h-1)Pr(e>=h). A next fine level exists in the interior of the fine block; the final fine level must use its actual next ratio, or retain the old bound.

At h=16 the two-scale bound is 9.5870330898e-8, versus 2.0947047502e-5 for one coordinate. With enough fine scales (all 5 ratios <=q) it is q^31 = 8.6035058637e-10. For h=64 and seven such scales it is q^127 ~=7.2679572551e-38. These are conditional excess tails, NOT unconditional absolute-lag tails. Reuse in #160/#162 must respect that distinction, including the prefix-dependent minimum.

This can reduce the failure-mass and moment budgets in the positive-core/three-uniform and modulus phase arguments. It does not claim a new all-row coverage theorem: the concurrent #160 and #162 already report a proposed complete domain partition and the exact external finite bridge, but their source-level proofs are still absent. The present lemma is a potentially simpler replacement for the stochastic tail estimates during formalization.

## Exact rational independent check

The following independently checks the bound by enumerating the conditional suffix weights with dynamic programming, including varying r, parity, prefix thresholds, and the positive-core cap. It is supporting evidence, not the proof.

```python
from fractions import Fraction as F
from functools import lru_cache
checked = strict = 0
for m in range(1, 65):
    d = m.bit_length()
    for kind in range(3):
        r = tuple([F(51,100)]*d if kind==0 else
                  ([F(1,2)+F(i,2*d) for i in range(d)] if kind==1
                   else [F(3,4) if i%2 else F(1,3) for i in range(d)]))
        @lru_cache(None)
        def Z(i,a,u):
            if i==d:
                return F(1)
            n=m>>i
            return sum((r[i]**l*Z(i+1,max(0,(l-(n%2)+1)//2),m>>(i+1))
                        for l in range(a,min(n,u)+1)),F(0))
        for i in range(d):
            n=m>>i
            for u in {n,max(0,n-1)}:
                for a in range(u+1):
                    den=Z(i,a,u)
                    for h in range(u-a+2):
                        p=F(1)
                        for j in range(i,d):
                            p*=r[j]**(h>>(j-i))
                        num=Z(i,a+h,u)
                        assert num<=p*den
                        if h>=2 and p<r[i]**h and num>0:
                            strict+=1
                        checked+=1
print(checked, strict)
```

Output: 403491 comparisons; 331101 nonzero-tail cases in which the proposed upper bound is strictly smaller than the one-coordinate bound.

The environment has no lean/lake/elan/gh and direct git failed DNS. The local required check cannot be run. Branch and board actions use connector equivalents. Run `python3 scripts/check_research.py --base origin/main` in a pinned checkout and independently review the Lean candidate. No protected source or existing Lean module changed. No new axiom or placeholder. Keep root #1 open.

## Kernel verification update

Local pinned verification now passes: ℹ [3048/3112] Replayed BBFM.Binary.Parity
info: BBFM/Binary/Parity.lean:119:0: 'BinaryResearch.isBinary_iff_source' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Parity.lean:120:0: 'BinaryResearch.numerator_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Parity.lean:121:0: 'BinaryResearch.numB_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3049/3112] Replayed BBFM.Binary.EvenSplit
info: BBFM/Binary/EvenSplit.lean:129:0: 'BinaryResearch.noOneEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/EvenSplit.lean:130:0: 'BinaryResearch.sum_even_split' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3050/3112] Replayed BBFM.Binary.Recurrence
warning: BBFM/Binary/Recurrence.lean:96:57: Unused tactic linter: `omega` does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
warning: BBFM/Binary/Recurrence.lean:96:57: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
info: BBFM/Binary/Recurrence.lean:101:0: 'BinaryResearch.summand_doublePart' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Recurrence.lean:102:0: 'BinaryResearch.summand_appendTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Recurrence.lean:103:0: 'BinaryResearch.numB_even_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3051/3112] Replayed BBFM.Binary.Jump
info: BBFM/Binary/Jump.lean:103:0: 'BinaryResearch.jump_carry_product' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Jump.lean:104:0: 'BinaryResearch.jump_geometric' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Jump.lean:105:0: 'BinaryResearch.jumpLength_le' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3052/3112] Replayed BBFM.Binary.LowCoefficients
info: BBFM/Binary/LowCoefficients.lean:135:0: 'BinaryResearch.b_even' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LowCoefficients.lean:136:0: 'BinaryResearch.coeff_one_even' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LowCoefficients.lean:137:0: 'BinaryResearch.coeff_two_even' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3053/3112] Replayed BBFM.Binary.Symmetry
info: BBFM/Binary/Symmetry.lean:131:0: 'BinaryResearch.numB_symmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Symmetry.lean:132:0: 'BinaryResearch.numB_support' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Symmetry.lean:133:0: 'BinaryResearch.numB_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3054/3112] Replayed BBFM.Binary.Residual
info: BBFM/Binary/Residual.lean:82:0: 'BinaryResearch.amplitude_even_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Residual.lean:83:0: 'BinaryResearch.amplitude_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Residual.lean:84:0: 'BinaryResearch.residual_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3055/3112] Replayed BBFM.Binary.Center
info: BBFM/Binary/Center.lean:86:0: 'BinaryResearch.center_double' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Center.lean:87:0: 'BinaryResearch.center_step' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Center.lean:88:0: 'BinaryResearch.center_window' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3056/3112] Replayed BBFM.Binary.ResidualShape
info: BBFM/Binary/ResidualShape.lean:74:0: 'BinaryResearch.residual_degree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/ResidualShape.lean:75:0: 'BinaryResearch.residual_symmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/ResidualShape.lean:76:0: 'BinaryResearch.residual_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/ResidualShape.lean:77:0: 'BinaryResearch.center_sign_step' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3057/3112] Replayed BBFM.Binary.ResidualRecurrence
info: BBFM/Binary/ResidualRecurrence.lean:58:0: 'BinaryResearch.correction_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/ResidualRecurrence.lean:59:0: 'BinaryResearch.residual_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3058/3112] Replayed BBFM.Binary.CorrectionBounds
info: BBFM/Binary/CorrectionBounds.lean:134:0: 'BinaryResearch.correction_degree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/CorrectionBounds.lean:135:0: 'BinaryResearch.correction_coeff_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/CorrectionBounds.lean:136:0: 'BinaryResearch.correction_difference_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3059/3112] Replayed BBFM.Binary.Growth
info: BBFM/Binary/Growth.lean:67:0: 'BinaryResearch.central_binomial_average' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Growth.lean:68:0: 'BinaryResearch.growth_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Growth.lean:69:0: 'BinaryResearch.central_smoothing_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3060/3112] Replayed BBFM.Binary.GrowthFour
info: BBFM/Binary/GrowthFour.lean:52:0: 'BinaryResearch.central_smoothing_budget_four' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3061/3112] Replayed BBFM.Binary.Unimodality.OddGeometric
info: BBFM/Binary/Unimodality/OddGeometric.lean:75:0: 'BinaryShape.odd_geometric_lower_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3062/3112] Replayed BBFM.Binary.Unimodality.PolynomialClosure
warning: BBFM/Binary/Unimodality/PolynomialClosure.lean:21:28: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/PolynomialClosure.lean:21:39: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/PolynomialClosure.lean:23:27: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/PolynomialClosure.lean:23:38: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/PolynomialClosure.lean:25:25: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/PolynomialClosure.lean:25:36: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/PolynomialClosure.lean:37:27: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/PolynomialClosure.lean:37:39: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/PolynomialClosure.lean:47:25: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/PolynomialClosure.lean:54:17: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/PolynomialClosure.lean:54:29: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/PolynomialClosure.lean:56:17: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/PolynomialClosure.lean:56:29: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/PolynomialClosure.lean:57:25: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/PolynomialClosure.lean:62:15: `if_neg` has been deprecated: Use `ite_eq_right` instead
info: BBFM/Binary/Unimodality/PolynomialClosure.lean:88:0: 'BinaryShape.polynomial_odd_geometric_lower_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3063/3112] Replayed BBFM.Binary.Unimodality.TriangleBinomial
warning: BBFM/Binary/Unimodality/TriangleBinomial.lean:24:17: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/TriangleBinomial.lean:28:10: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/TriangleBinomial.lean:40:10: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/TriangleBinomial.lean:58:23: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/TriangleBinomial.lean:109:8: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/TriangleBinomial.lean:115:8: `if_pos` has been deprecated: Use `ite_eq_left` instead
info: BBFM/Binary/Unimodality/TriangleBinomial.lean:143:0: 'BinaryShape.triangle_binomial_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3064/3112] Replayed BBFM.Binary.Unimodality.TriangleSubtraction
warning: BBFM/Binary/Unimodality/TriangleSubtraction.lean:14:23: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/TriangleSubtraction.lean:42:15: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/TriangleSubtraction.lean:42:48: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/TriangleSubtraction.lean:43:8: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/TriangleSubtraction.lean:43:39: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/TriangleSubtraction.lean:45:10: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/TriangleSubtraction.lean:48:10: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/TriangleSubtraction.lean:54:39: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/TriangleSubtraction.lean:55:4: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/TriangleSubtraction.lean:102:10: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/TriangleSubtraction.lean:106:10: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/TriangleSubtraction.lean:110:48: `if_pos` has been deprecated: Use `ite_eq_left` instead
info: BBFM/Binary/Unimodality/TriangleSubtraction.lean:128:0: 'BinaryShape.centeredTriangle_subtract' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3065/3112] Replayed BBFM.Binary.Unimodality.BinomialSmoothing
warning: BBFM/Binary/Unimodality/BinomialSmoothing.lean:26:26: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/BinomialSmoothing.lean:26:38: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/BinomialSmoothing.lean:27:25: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/BinomialSmoothing.lean:33:25: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/BinomialSmoothing.lean:41:17: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/BinomialSmoothing.lean:41:28: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/BinomialSmoothing.lean:44:17: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/BinomialSmoothing.lean:44:28: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/BinomialSmoothing.lean:46:25: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/BinomialSmoothing.lean:46:37: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/BinomialSmoothing.lean:57:18: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/BinomialSmoothing.lean:105:10: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/Unimodality/BinomialSmoothing.lean:105:21: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/BinomialSmoothing.lean:109:10: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/BinomialSmoothing.lean:109:21: `if_pos` has been deprecated: Use `ite_eq_left` instead
info: BBFM/Binary/Unimodality/BinomialSmoothing.lean:142:0: 'BinaryShape.binomial_comp_square_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3066/3112] Replayed BBFM.Binary.CentralSlope
warning: BBFM/Binary/CentralSlope.lean:13:8: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/CentralSlope.lean:13:19: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/CentralSlope.lean:14:8: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/CentralSlope.lean:14:19: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/CentralSlope.lean:58:59: `if_pos` has been deprecated: Use `ite_eq_left` instead
info: BBFM/Binary/CentralSlope.lean:112:0: 'BinaryResearch.source_central_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3067/3112] Replayed BBFM.Binary.UnimodalStep
warning: BBFM/Binary/UnimodalStep.lean:37:4: `if_neg` has been deprecated: Use `ite_eq_right` instead
info: BBFM/Binary/UnimodalStep.lean:131:0: 'BinaryResearch.residual_step_differences' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3068/3112] Replayed BBFM.Binary.ShapeAssembly
warning: BBFM/Binary/ShapeAssembly.lean:38:64: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/ShapeAssembly.lean:64:17: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/ShapeAssembly.lean:67:64: `if_pos` has been deprecated: Use `ite_eq_left` instead
info: BBFM/Binary/ShapeAssembly.lean:131:0: 'BinaryResearch.strong_step' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3069/3112] Replayed BBFM.Binary.Unimodality.PackedPolynomial
warning: BBFM/Binary/Unimodality/PackedPolynomial.lean:36:46: `dif_pos` has been deprecated: Use `dite_eq_left` instead
warning: BBFM/Binary/Unimodality/PackedPolynomial.lean:38:46: `dif_neg` has been deprecated: Use `dite_eq_right` instead
info: BBFM/Binary/Unimodality/PackedPolynomial.lean:95:0: 'BinaryCertificate.polynomial_eq_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3070/3112] Replayed BBFM.Binary.Unimodality.PackedBinary
info: BBFM/Binary/Unimodality/PackedBinary.lean:59:0: 'BinaryCertificate.numB_eval_packed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/PackedBinary.lean:60:0: 'BinaryCertificate.numB_eq_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3071/3112] Replayed BBFM.Binary.Unimodality.ListShapeChecks
warning: BBFM/Binary/Unimodality/ListShapeChecks.lean:109:17: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/Unimodality/ListShapeChecks.lean:110:17: `if_neg` has been deprecated: Use `ite_eq_right` instead
info: BBFM/Binary/Unimodality/ListShapeChecks.lean:138:0: 'BinaryCertificate.listPoly_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/ListShapeChecks.lean:139:0: 'BinaryCertificate.listPoly_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/ListShapeChecks.lean:140:0: 'BinaryCertificate.residual_eq_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3072/3112] Replayed BBFM.Binary.Unimodality.Bases.N002
info: BBFM/Binary/Unimodality/Bases/N002.lean:21:0: 'BinaryCertificate.Bases.shape002' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3073/3112] Replayed BBFM.Binary.Unimodality.Bases.N004
info: BBFM/Binary/Unimodality/Bases/N004.lean:21:0: 'BinaryCertificate.Bases.shape004' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3074/3112] Replayed BBFM.Binary.Unimodality.Bases.N006
info: BBFM/Binary/Unimodality/Bases/N006.lean:21:0: 'BinaryCertificate.Bases.shape006' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3075/3112] Replayed BBFM.Binary.Unimodality.Bases.N008
info: BBFM/Binary/Unimodality/Bases/N008.lean:21:0: 'BinaryCertificate.Bases.shape008' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3076/3112] Replayed BBFM.Binary.Unimodality.Bases.N010
info: BBFM/Binary/Unimodality/Bases/N010.lean:31:0: 'BinaryCertificate.Bases.shape010' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N010.lean:32:0: 'BinaryCertificate.Bases.residualShape010' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3077/3112] Replayed BBFM.Binary.Unimodality.Bases.N012
info: BBFM/Binary/Unimodality/Bases/N012.lean:31:0: 'BinaryCertificate.Bases.shape012' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N012.lean:32:0: 'BinaryCertificate.Bases.residualShape012' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3078/3112] Replayed BBFM.Binary.Unimodality.Bases.N014
info: BBFM/Binary/Unimodality/Bases/N014.lean:31:0: 'BinaryCertificate.Bases.shape014' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N014.lean:32:0: 'BinaryCertificate.Bases.residualShape014' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3079/3112] Replayed BBFM.Binary.Unimodality.Bases.N016
info: BBFM/Binary/Unimodality/Bases/N016.lean:31:0: 'BinaryCertificate.Bases.shape016' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N016.lean:32:0: 'BinaryCertificate.Bases.residualShape016' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3080/3112] Replayed BBFM.Binary.Unimodality.Bases.N018
info: BBFM/Binary/Unimodality/Bases/N018.lean:31:0: 'BinaryCertificate.Bases.shape018' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N018.lean:32:0: 'BinaryCertificate.Bases.residualShape018' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3081/3112] Replayed BBFM.Binary.Unimodality.Bases.N020
info: BBFM/Binary/Unimodality/Bases/N020.lean:31:0: 'BinaryCertificate.Bases.shape020' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N020.lean:32:0: 'BinaryCertificate.Bases.residualShape020' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3082/3112] Replayed BBFM.Binary.Unimodality.Bases.N022
info: BBFM/Binary/Unimodality/Bases/N022.lean:31:0: 'BinaryCertificate.Bases.shape022' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N022.lean:32:0: 'BinaryCertificate.Bases.residualShape022' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3083/3112] Replayed BBFM.Binary.Unimodality.Bases.N024
info: BBFM/Binary/Unimodality/Bases/N024.lean:31:0: 'BinaryCertificate.Bases.shape024' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N024.lean:32:0: 'BinaryCertificate.Bases.residualShape024' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3084/3112] Replayed BBFM.Binary.Unimodality.Bases.N026
info: BBFM/Binary/Unimodality/Bases/N026.lean:31:0: 'BinaryCertificate.Bases.shape026' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N026.lean:32:0: 'BinaryCertificate.Bases.residualShape026' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3085/3112] Replayed BBFM.Binary.Unimodality.Bases.N028
info: BBFM/Binary/Unimodality/Bases/N028.lean:31:0: 'BinaryCertificate.Bases.shape028' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N028.lean:32:0: 'BinaryCertificate.Bases.residualShape028' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3086/3112] Replayed BBFM.Binary.Unimodality.Bases.N030
info: BBFM/Binary/Unimodality/Bases/N030.lean:31:0: 'BinaryCertificate.Bases.shape030' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N030.lean:32:0: 'BinaryCertificate.Bases.residualShape030' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3087/3112] Replayed BBFM.Binary.Unimodality.Bases.N032
info: BBFM/Binary/Unimodality/Bases/N032.lean:31:0: 'BinaryCertificate.Bases.shape032' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N032.lean:32:0: 'BinaryCertificate.Bases.residualShape032' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3088/3112] Replayed BBFM.Binary.Unimodality.Bases.N034
info: BBFM/Binary/Unimodality/Bases/N034.lean:31:0: 'BinaryCertificate.Bases.shape034' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N034.lean:32:0: 'BinaryCertificate.Bases.residualShape034' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3089/3112] Replayed BBFM.Binary.Unimodality.Bases.N036
info: BBFM/Binary/Unimodality/Bases/N036.lean:31:0: 'BinaryCertificate.Bases.shape036' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N036.lean:32:0: 'BinaryCertificate.Bases.residualShape036' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3090/3112] Replayed BBFM.Binary.Unimodality.Bases.N038
info: BBFM/Binary/Unimodality/Bases/N038.lean:31:0: 'BinaryCertificate.Bases.shape038' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N038.lean:32:0: 'BinaryCertificate.Bases.residualShape038' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3091/3112] Replayed BBFM.Binary.Unimodality.Bases.N040
info: BBFM/Binary/Unimodality/Bases/N040.lean:31:0: 'BinaryCertificate.Bases.shape040' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N040.lean:32:0: 'BinaryCertificate.Bases.residualShape040' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3092/3112] Replayed BBFM.Binary.Unimodality.Bases.N042
info: BBFM/Binary/Unimodality/Bases/N042.lean:31:0: 'BinaryCertificate.Bases.shape042' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N042.lean:32:0: 'BinaryCertificate.Bases.residualShape042' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3093/3112] Replayed BBFM.Binary.Unimodality.Bases.N044
info: BBFM/Binary/Unimodality/Bases/N044.lean:31:0: 'BinaryCertificate.Bases.shape044' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N044.lean:32:0: 'BinaryCertificate.Bases.residualShape044' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3094/3112] Replayed BBFM.Binary.Unimodality.Bases.N046
info: BBFM/Binary/Unimodality/Bases/N046.lean:31:0: 'BinaryCertificate.Bases.shape046' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N046.lean:32:0: 'BinaryCertificate.Bases.residualShape046' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3095/3112] Replayed BBFM.Binary.Unimodality.Bases.N048
info: BBFM/Binary/Unimodality/Bases/N048.lean:38:0: 'BinaryCertificate.Bases.shape048' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N048.lean:39:0: 'BinaryCertificate.Bases.residualShape048' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N048.lean:40:0: 'BinaryCertificate.Bases.slopes048' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3096/3112] Replayed BBFM.Binary.Unimodality.Bases.N050
info: BBFM/Binary/Unimodality/Bases/N050.lean:38:0: 'BinaryCertificate.Bases.shape050' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N050.lean:39:0: 'BinaryCertificate.Bases.residualShape050' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N050.lean:40:0: 'BinaryCertificate.Bases.slopes050' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3097/3112] Replayed BBFM.Binary.Unimodality.Bases.N052
info: BBFM/Binary/Unimodality/Bases/N052.lean:38:0: 'BinaryCertificate.Bases.shape052' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N052.lean:39:0: 'BinaryCertificate.Bases.residualShape052' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N052.lean:40:0: 'BinaryCertificate.Bases.slopes052' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3098/3112] Replayed BBFM.Binary.Unimodality.Bases.N054
info: BBFM/Binary/Unimodality/Bases/N054.lean:38:0: 'BinaryCertificate.Bases.shape054' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N054.lean:39:0: 'BinaryCertificate.Bases.residualShape054' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N054.lean:40:0: 'BinaryCertificate.Bases.slopes054' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3099/3112] Replayed BBFM.Binary.Unimodality.Bases.N056
info: BBFM/Binary/Unimodality/Bases/N056.lean:38:0: 'BinaryCertificate.Bases.shape056' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N056.lean:39:0: 'BinaryCertificate.Bases.residualShape056' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N056.lean:40:0: 'BinaryCertificate.Bases.slopes056' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3100/3112] Replayed BBFM.Binary.Unimodality.Bases.N058
info: BBFM/Binary/Unimodality/Bases/N058.lean:38:0: 'BinaryCertificate.Bases.shape058' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N058.lean:39:0: 'BinaryCertificate.Bases.residualShape058' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N058.lean:40:0: 'BinaryCertificate.Bases.slopes058' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3101/3112] Replayed BBFM.Binary.Unimodality.Bases.N060
info: BBFM/Binary/Unimodality/Bases/N060.lean:38:0: 'BinaryCertificate.Bases.shape060' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N060.lean:39:0: 'BinaryCertificate.Bases.residualShape060' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N060.lean:40:0: 'BinaryCertificate.Bases.slopes060' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3102/3112] Replayed BBFM.Binary.Unimodality.Bases.N062
info: BBFM/Binary/Unimodality/Bases/N062.lean:38:0: 'BinaryCertificate.Bases.shape062' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N062.lean:39:0: 'BinaryCertificate.Bases.residualShape062' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N062.lean:40:0: 'BinaryCertificate.Bases.slopes062' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3103/3112] Replayed BBFM.Binary.Unimodality.Bases.N064
info: BBFM/Binary/Unimodality/Bases/N064.lean:38:0: 'BinaryCertificate.Bases.shape064' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N064.lean:39:0: 'BinaryCertificate.Bases.residualShape064' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N064.lean:40:0: 'BinaryCertificate.Bases.slopes064' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3104/3112] Replayed BBFM.Binary.Unimodality.Bases.N066
info: BBFM/Binary/Unimodality/Bases/N066.lean:38:0: 'BinaryCertificate.Bases.shape066' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N066.lean:39:0: 'BinaryCertificate.Bases.residualShape066' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N066.lean:40:0: 'BinaryCertificate.Bases.slopes066' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3105/3112] Replayed BBFM.Binary.Unimodality.Bases.N068
info: BBFM/Binary/Unimodality/Bases/N068.lean:38:0: 'BinaryCertificate.Bases.shape068' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N068.lean:39:0: 'BinaryCertificate.Bases.residualShape068' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N068.lean:40:0: 'BinaryCertificate.Bases.slopes068' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3106/3112] Replayed BBFM.Binary.Unimodality.Bases.N070
info: BBFM/Binary/Unimodality/Bases/N070.lean:38:0: 'BinaryCertificate.Bases.shape070' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N070.lean:39:0: 'BinaryCertificate.Bases.residualShape070' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N070.lean:40:0: 'BinaryCertificate.Bases.slopes070' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3107/3112] Replayed BBFM.Binary.Unimodality.Bases.N072
info: BBFM/Binary/Unimodality/Bases/N072.lean:38:0: 'BinaryCertificate.Bases.shape072' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N072.lean:39:0: 'BinaryCertificate.Bases.residualShape072' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N072.lean:40:0: 'BinaryCertificate.Bases.slopes072' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3108/3112] Replayed BBFM.Binary.Unimodality.Bases.N074
info: BBFM/Binary/Unimodality/Bases/N074.lean:38:0: 'BinaryCertificate.Bases.shape074' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N074.lean:39:0: 'BinaryCertificate.Bases.residualShape074' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N074.lean:40:0: 'BinaryCertificate.Bases.slopes074' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3109/3112] Replayed BBFM.Binary.Unimodality.Bases.N076
info: BBFM/Binary/Unimodality/Bases/N076.lean:38:0: 'BinaryCertificate.Bases.shape076' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N076.lean:39:0: 'BinaryCertificate.Bases.residualShape076' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N076.lean:40:0: 'BinaryCertificate.Bases.slopes076' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3110/3112] Replayed BBFM.Binary.Unimodality.Bases.N078
info: BBFM/Binary/Unimodality/Bases/N078.lean:38:0: 'BinaryCertificate.Bases.shape078' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N078.lean:39:0: 'BinaryCertificate.Bases.residualShape078' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N078.lean:40:0: 'BinaryCertificate.Bases.slopes078' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3111/3112] Replayed BBFM.Binary.Unimodality.Bases.N080
info: BBFM/Binary/Unimodality/Bases/N080.lean:38:0: 'BinaryCertificate.Bases.shape080' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N080.lean:39:0: 'BinaryCertificate.Bases.residualShape080' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N080.lean:40:0: 'BinaryCertificate.Bases.slopes080' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3113/3243] Replayed BBFM.Binary.Unimodality.Bases.N082
info: BBFM/Binary/Unimodality/Bases/N082.lean:38:0: 'BinaryCertificate.Bases.shape082' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N082.lean:39:0: 'BinaryCertificate.Bases.residualShape082' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N082.lean:40:0: 'BinaryCertificate.Bases.slopes082' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3114/3243] Replayed BBFM.Binary.Unimodality.Bases.N084
info: BBFM/Binary/Unimodality/Bases/N084.lean:38:0: 'BinaryCertificate.Bases.shape084' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N084.lean:39:0: 'BinaryCertificate.Bases.residualShape084' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N084.lean:40:0: 'BinaryCertificate.Bases.slopes084' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3115/3243] Replayed BBFM.Binary.Unimodality.Bases.N086
info: BBFM/Binary/Unimodality/Bases/N086.lean:38:0: 'BinaryCertificate.Bases.shape086' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N086.lean:39:0: 'BinaryCertificate.Bases.residualShape086' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N086.lean:40:0: 'BinaryCertificate.Bases.slopes086' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3116/3243] Replayed BBFM.Binary.Unimodality.Bases.N088
info: BBFM/Binary/Unimodality/Bases/N088.lean:38:0: 'BinaryCertificate.Bases.shape088' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N088.lean:39:0: 'BinaryCertificate.Bases.residualShape088' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N088.lean:40:0: 'BinaryCertificate.Bases.slopes088' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3117/3243] Replayed BBFM.Binary.Unimodality.Bases.N090
info: BBFM/Binary/Unimodality/Bases/N090.lean:38:0: 'BinaryCertificate.Bases.shape090' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N090.lean:39:0: 'BinaryCertificate.Bases.residualShape090' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N090.lean:40:0: 'BinaryCertificate.Bases.slopes090' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3118/3243] Replayed BBFM.Binary.Unimodality.Bases.N092
info: BBFM/Binary/Unimodality/Bases/N092.lean:38:0: 'BinaryCertificate.Bases.shape092' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N092.lean:39:0: 'BinaryCertificate.Bases.residualShape092' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N092.lean:40:0: 'BinaryCertificate.Bases.slopes092' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3119/3243] Replayed BBFM.Binary.Unimodality.Bases.N094
info: BBFM/Binary/Unimodality/Bases/N094.lean:38:0: 'BinaryCertificate.Bases.shape094' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N094.lean:39:0: 'BinaryCertificate.Bases.residualShape094' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N094.lean:40:0: 'BinaryCertificate.Bases.slopes094' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3120/3243] Replayed BBFM.Binary.Unimodality.Bases.N096
info: BBFM/Binary/Unimodality/Bases/N096.lean:38:0: 'BinaryCertificate.Bases.shape096' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N096.lean:39:0: 'BinaryCertificate.Bases.residualShape096' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/Bases/N096.lean:40:0: 'BinaryCertificate.Bases.slopes096' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3121/3243] Replayed BBFM.Binary.Unimodality.FiniteBases
info: BBFM/Binary/Unimodality/FiniteBases.lean:185:0: 'BinaryCertificate.numB_shape_even_le96' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/FiniteBases.lean:186:0: 'BinaryCertificate.residual_shape_even_le96' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Unimodality/FiniteBases.lean:187:0: 'BinaryCertificate.numB_slope_even_le96' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3122/3243] Replayed BBFM.Binary.AllUnimodal
info: BBFM/Binary/AllUnimodal.lean:64:0: 'BinaryResearch.strong_even' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/AllUnimodal.lean:65:0: 'BinaryResearch.numB_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/AllUnimodal.lean:66:0: 'BinaryResearch.revised_BBFM_C6' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/AllUnimodal.lean:67:0: def BinaryResearch.CorrectedBinaryLogConcavity : Prop :=
∀ (n : ℕ), 6 ≤ n → ∀ (k : ℕ), 1 ≤ k → (numB n).coeff (k - 1) * (numB n).coeff (k + 1) ≤ (numB n).coeff k ^ 2
⚠ [3123/3243] Replayed BBFM.Binary.LCLocalization
warning: BBFM/Binary/LCLocalization.lean:9:18: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LCLocalization.lean:11:10: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LCLocalization.lean:11:53: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LCLocalization.lean:14:10: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LCLocalization.lean:14:55: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LCLocalization.lean:15:18: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LCLocalization.lean:15:39: `if_neg` has been deprecated: Use `ite_eq_right` instead
info: BBFM/Binary/LCLocalization.lean:102:0: 'BinaryResearch.uniform_central_logconcavity' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LCLocalization.lean:103:0: 'BinaryResearch.geometric_source_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3124/3243] Replayed BBFM.Binary.GeometricCentral
info: BBFM/Binary/GeometricCentral.lean:81:0: 'BinaryResearch.source_geometric_core_curvature' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3125/3243] Replayed BBFM.Binary.GeometricCurvature
info: BBFM/Binary/GeometricCurvature.lean:93:0: 'BinaryResearch.source_geometric_central_logconcavity' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3126/3243] Replayed BBFM.Binary.Positivity
info: BBFM/Binary/Positivity.lean:36:0: 'BinaryResearch.numB_coeff_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Positivity.lean:37:0: 'BinaryResearch.residual_coeff_pos_even' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3129/3243] Replayed BBFM.Binary.LogConcavity.HistoricalTP2
warning: BBFM/Binary/LogConcavity/HistoricalTP2.lean:207:17: This simp argument is unused:
  h

Hint: Omit it from the simp argument list.
  [apply] simp [hkm]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
ℹ [3130/3243] Replayed BBFM.Binary.LogConcavity.LocalToTP2
info: BBFM/Binary/LogConcavity/LocalToTP2.lean:93:0: 'BinaryLC.TP2_of_positive_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3131/3243] Replayed BBFM.Binary.LogConcavity.UniformClosure
warning: BBFM/Binary/LogConcavity/UniformClosure.lean:27:18: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LogConcavity/UniformClosure.lean:36:18: `if_pos` has been deprecated: Use `ite_eq_left` instead
info: BBFM/Binary/LogConcavity/UniformClosure.lean:90:0: 'BinaryLC.logconcave_mul_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3132/3243] Replayed BBFM.Binary.GeometricBoundary
warning: BBFM/Binary/GeometricBoundary.lean:17:4: `if_neg` has been deprecated: Use `ite_eq_right` instead
info: BBFM/Binary/GeometricBoundary.lean:112:0: 'BinaryResearch.geometric_source_lower_boundary_lc' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3133/3243] Replayed BBFM.Binary.GeometricLC
info: BBFM/Binary/GeometricLC.lean:86:0: 'BinaryResearch.geometric_source_logconcave' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3134/3243] Replayed BBFM.Binary.Blocks
info: BBFM/Binary/Blocks.lean:70:0: 'BinaryResearch.sourceBlock_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/Blocks.lean:71:0: 'BinaryResearch.numB_unrolled' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3135/3243] Replayed BBFM.Binary.BlockMonotonicity
info: BBFM/Binary/BlockMonotonicity.lean:97:0: 'BinaryResearch.sourceBlock_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3136/3243] Replayed BBFM.Binary.PrefixBudget
info: BBFM/Binary/PrefixBudget.lean:99:0: 'BinaryResearch.prefixNumerator_low_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/PrefixBudget.lean:100:0: 'BinaryResearch.prefix_first_turan_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/PrefixBudget.lean:101:0: 'BinaryResearch.prefix_logconcave_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/PrefixBudget.lean:102:0: 'BinaryResearch.prefix_eval_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/PrefixBudget.lean:103:0: 'BinaryResearch.prefix_total_mass_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3137/3243] Replayed BBFM.Binary.SourceEdge
info: BBFM/Binary/SourceEdge.lean:79:0: 'BinaryMoments.first_turan' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/SourceEdge.lean:173:0: 'BinaryResearch.coeff_one_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/SourceEdge.lean:174:0: 'BinaryResearch.coeff_two_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/SourceEdge.lean:175:0: 'BinaryResearch.numB_first_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3138/3243] Replayed BBFM.Binary.PowerConcavity
info: BBFM/Binary/PowerConcavity.lean:80:0: 'BinaryResearch.powerConcaveAt_logconcave' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/PowerConcavity.lean:81:0: 'BinaryResearch.numB_first_ratio_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/PowerConcavity.lean:82:0: 'BinaryResearch.numB_power_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3139/3243] Replayed BBFM.Binary.RefinementExtremal
info: BBFM/Binary/RefinementExtremal.lean:76:0: 'BinaryResearch.even_refinement_defect_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/RefinementExtremal.lean:77:0: 'BinaryResearch.odd_refinement_defect_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/RefinementExtremal.lean:78:0: 'BinaryResearch.lower_refinement_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3140/3243] Replayed BBFM.Binary.SignInterval
info: BBFM/Binary/SignInterval.lean:90:0: 'BinaryResearch.positiveInterval_refinedSequence' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/SignInterval.lean:91:0: 'BinaryResearch.positiveInterval_binomial_refinement' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3141/3243] Replayed BBFM.Binary.PowerComparison
info: BBFM/Binary/PowerComparison.lean:65:0: 'BinaryResearch.power_ratio_comparison_step' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/PowerComparison.lean:66:0: 'BinaryResearch.power_ratio_comparison_propagates' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3183/3243] Replayed BBFM.Binary.NegativeBinomial
warning: BBFM/Binary/NegativeBinomial.lean:32:18: Unused tactic linter: `omega` does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
warning: BBFM/Binary/NegativeBinomial.lean:32:18: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
info: BBFM/Binary/NegativeBinomial.lean:69:0: 'BinaryResearch.negativeBinomial_power_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/NegativeBinomial.lean:70:0: 'BinaryResearch.negativeBinomial_series_refinement' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3196/3243] Replayed BBFM.Binary.ShiftedProfile
info: BBFM/Binary/ShiftedProfile.lean:108:0: 'BinaryResearch.shiftedProfile_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/ShiftedProfile.lean:109:0: 'BinaryResearch.refinedShiftedSeries_ode' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/ShiftedProfile.lean:110:0: 'BinaryResearch.refinedShiftedSeries_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3197/3243] Replayed BBFM.Binary.SeriesMask
info: BBFM/Binary/SeriesMask.lean:65:0: 'BinaryResearch.series_binomial_mask_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/SeriesMask.lean:66:0: 'BinaryResearch.refinedShiftedSeries_mask_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3198/3243] Replayed BBFM.Binary.LogConcavity.PowerConcavity
info: BBFM/Binary/LogConcavity/PowerConcavity.lean:59:0: 'BinaryPowerConcavity.bernoulli_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/PowerConcavity.lean:60:0: 'BinaryPowerConcavity.bernoulli_left_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/PowerConcavity.lean:61:0: 'BinaryPowerConcavity.bernoulli_right_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3199/3243] Replayed BBFM.Binary.LogConcavity.ShiftedProfileBoundary
info: BBFM/Binary/LogConcavity/ShiftedProfileBoundary.lean:46:0: 'BinaryPowerConcavity.shifted_profile_defect_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/ShiftedProfileBoundary.lean:47:0: 'BinaryPowerConcavity.shifted_profile_boundary_pc' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/ShiftedProfileBoundary.lean:48:0: 'BinaryPowerConcavity.shifted_profile_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3200/3243] Replayed BBFM.Binary.ShiftedProfilePC
warning: BBFM/Binary/ShiftedProfilePC.lean:49:28: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: BBFM/Binary/ShiftedProfilePC.lean:66:32: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
info: BBFM/Binary/ShiftedProfilePC.lean:86:0: 'BinaryResearch.refinedShiftedSeries_pc' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/ShiftedProfilePC.lean:87:0: 'BinaryResearch.refinedShiftedSeries_first_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3201/3243] Replayed BBFM.Binary.LogConcavity.RealSignInterval
warning: BBFM/Binary/LogConcavity/RealSignInterval.lean:19:25: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LogConcavity/RealSignInterval.lean:27:17: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LogConcavity/RealSignInterval.lean:27:28: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LogConcavity/RealSignInterval.lean:30:17: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LogConcavity/RealSignInterval.lean:30:28: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LogConcavity/RealSignInterval.lean:32:25: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LogConcavity/RealSignInterval.lean:32:37: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LogConcavity/RealSignInterval.lean:46:10: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LogConcavity/RealSignInterval.lean:46:21: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LogConcavity/RealSignInterval.lean:50:10: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LogConcavity/RealSignInterval.lean:50:21: `if_pos` has been deprecated: Use `ite_eq_left` instead
info: BBFM/Binary/LogConcavity/RealSignInterval.lean:137:0: 'BinaryRealSign.positiveInterval_refinedSequence' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/RealSignInterval.lean:138:0: 'BinaryRealSign.positiveInterval_binomial_refinement' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3202/3243] Replayed BBFM.Binary.RealSeriesRefinement
warning: BBFM/Binary/RealSeriesRefinement.lean:17:31: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/RealSeriesRefinement.lean:25:17: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/RealSeriesRefinement.lean:25:28: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/RealSeriesRefinement.lean:28:17: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/RealSeriesRefinement.lean:28:28: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/RealSeriesRefinement.lean:30:31: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/RealSeriesRefinement.lean:30:43: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/RealSeriesRefinement.lean:45:10: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/RealSeriesRefinement.lean:45:21: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/RealSeriesRefinement.lean:49:10: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/RealSeriesRefinement.lean:49:21: `if_pos` has been deprecated: Use `ite_eq_left` instead
info: BBFM/Binary/RealSeriesRefinement.lean:94:0: 'BinaryRealSeries.positiveInterval_series_refinement' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3203/3243] Replayed BBFM.Binary.RealPowerComparison
warning: BBFM/Binary/RealPowerComparison.lean:92:4: Try `simp at hji` instead of `simpa using hji`

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
warning: BBFM/Binary/RealPowerComparison.lean:127:52: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: BBFM/Binary/RealPowerComparison.lean:141:13: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/RealPowerComparison.lean:142:13: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/RealPowerComparison.lean:143:13: `if_pos` has been deprecated: Use `ite_eq_left` instead
info: BBFM/Binary/RealPowerComparison.lean:156:0: 'BinaryResearch.real_power_ratio_comparison_step' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/RealPowerComparison.lean:157:0: 'BinaryResearch.pc_shiftedProfile_positiveInterval' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3204/3243] Replayed BBFM.Binary.LogConcavity.ShiftedProfileMixtures
warning: BBFM/Binary/LogConcavity/ShiftedProfileMixtures.lean:41:4: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
info: BBFM/Binary/LogConcavity/ShiftedProfileMixtures.lean:89:0: 'BinaryProfileMixtures.mix_normalized_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/ShiftedProfileMixtures.lean:90:0: 'BinaryProfileMixtures.exists_positive_shift_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3205/3243] Replayed BBFM.Binary.RefinementCoefficients
info: BBFM/Binary/RefinementCoefficients.lean:63:0: 'BinaryResearch.series_refinement_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/RefinementCoefficients.lean:64:0: 'BinaryResearch.refinedShiftedSeries_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3206/3243] Replayed BBFM.Binary.RefinementComparison
info: BBFM/Binary/RefinementComparison.lean:88:0: 'BinaryResearch.refined_pc_profile_positiveInterval' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/RefinementComparison.lean:89:0: 'BinaryResearch.refined_profile_ratio_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3207/3243] Replayed BBFM.Binary.LogConcavity.BinomialRefinementMLR
warning: BBFM/Binary/LogConcavity/BinomialRefinementMLR.lean:93:27: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LogConcavity/BinomialRefinementMLR.lean:93:37: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LogConcavity/BinomialRefinementMLR.lean:93:47: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LogConcavity/BinomialRefinementMLR.lean:93:58: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LogConcavity/BinomialRefinementMLR.lean:96:20: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LogConcavity/BinomialRefinementMLR.lean:103:22: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LogConcavity/BinomialRefinementMLR.lean:103:43: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LogConcavity/BinomialRefinementMLR.lean:107:22: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LogConcavity/BinomialRefinementMLR.lean:107:43: `if_neg` has been deprecated: Use `ite_eq_right` instead
info: BBFM/Binary/LogConcavity/BinomialRefinementMLR.lean:122:0: 'BinaryRefinementMLR.finite_mlr_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/BinomialRefinementMLR.lean:123:0: 'BinaryRefinementMLR.kernel_adjacent_minor' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/BinomialRefinementMLR.lean:124:0: 'BinaryRefinementMLR.binomial_refinement_mlr' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3208/3243] Replayed BBFM.Binary.RefinementMLRBridge
warning: BBFM/Binary/RefinementMLRBridge.lean:16:38: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/RefinementMLRBridge.lean:23:38: `if_neg` has been deprecated: Use `ite_eq_right` instead
info: BBFM/Binary/RefinementMLRBridge.lean:74:0: 'BinaryResearch.series_refinement_mlr' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/RefinementMLRBridge.lean:75:0: 'BinaryResearch.refined_zero_profile_mlr' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3209/3243] Replayed BBFM.Binary.FlatProfile
info: BBFM/Binary/FlatProfile.lean:58:0: 'BinaryResearch.flatRefinementCoeff_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/FlatProfile.lean:59:0: 'BinaryResearch.flatRefinementCoeff_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3210/3243] Replayed BBFM.Binary.LogConcavity.ProfileAffineTransfer
warning: BBFM/Binary/LogConcavity/ProfileAffineTransfer.lean:14:4: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
info: BBFM/Binary/LogConcavity/ProfileAffineTransfer.lean:67:0: 'BinaryPowerConcavity.profile_affine_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/ProfileAffineTransfer.lean:68:0: 'BinaryPowerConcavity.pc_of_exact_profile_match' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/ProfileAffineTransfer.lean:69:0: 'BinaryPowerConcavity.pc_of_affine_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3211/3243] Replayed BBFM.Binary.EnvelopeRefinement
info: BBFM/Binary/EnvelopeRefinement.lean:77:0: 'BinaryResearch.refined_pc_of_flat_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3212/3243] Replayed BBFM.Binary.FlatLowerBound
info: BBFM/Binary/FlatLowerBound.lean:39:0: 'BinaryResearch.refined_flat_bound_of_input_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/FlatLowerBound.lean:40:0: 'BinaryResearch.refined_flat_bound_of_output_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3213/3243] Replayed BBFM.Binary.LogConcavity.RealificationBridge
info: BBFM/Binary/LogConcavity/RealificationBridge.lean:48:0: 'BinaryRealification.refineSeries_toRealSeries' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/RealificationBridge.lean:49:0: 'BinaryRealification.powerConcaveAt_iff_real' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3214/3243] Replayed BBFM.Binary.LogConcavity.PowerConcavityReflection
warning: BBFM/Binary/LogConcavity/PowerConcavityReflection.lean:24:12: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LogConcavity/PowerConcavityReflection.lean:26:12: `if_neg` has been deprecated: Use `ite_eq_right` instead
info: BBFM/Binary/LogConcavity/PowerConcavityReflection.lean:51:0: 'BinaryResearch.powerConcave_of_lower_half' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3215/3243] Replayed BBFM.Binary.MinimalRefinement
info: BBFM/Binary/MinimalRefinement.lean:129:0: 'BinaryResearch.minimal_refinement_powerConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/MinimalRefinement.lean:130:0: 'BinaryResearch.minimal_refinement_pc_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/MinimalRefinement.lean:131:0: 'BinaryResearch.minimal_refinement_pc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3216/3243] Replayed BBFM.Binary.LogConcavity.PowerConcavitySequence
info: BBFM/Binary/LogConcavity/PowerConcavitySequence.lean:95:0: 'BinaryPowerClosure.bernoulli_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/PowerConcavitySequence.lean:96:0: 'BinaryPowerClosure.bernoulli_pc' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3217/3243] Replayed BBFM.Binary.LogConcavity.PowerConcavityPolynomial
warning: BBFM/Binary/LogConcavity/PowerConcavityPolynomial.lean:18:36: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LogConcavity/PowerConcavityPolynomial.lean:18:47: `if_neg` has been deprecated: Use `ite_eq_right` instead
info: BBFM/Binary/LogConcavity/PowerConcavityPolynomial.lean:52:0: 'BinaryPowerClosure.bernoulli_polynomial_pc' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/PowerConcavityPolynomial.lean:53:0: 'BinaryPowerClosure.binomial_preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3218/3243] Replayed BBFM.Binary.RefinementSmoothing
warning: BBFM/Binary/RefinementSmoothing.lean:14:18: `if_pos` has been deprecated: Use `ite_eq_left` instead
info: BBFM/Binary/RefinementSmoothing.lean:82:0: 'BinaryResearch.extended_refinement_powerConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/RefinementSmoothing.lean:83:0: 'BinaryResearch.source_smoothing_powerConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/RefinementSmoothing.lean:84:0: 'BinaryResearch.shape_interval_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/RefinementSmoothing.lean:85:0: 'BinaryResearch.center_degree_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/RefinementSmoothing.lean:86:0: 'BinaryResearch.extended_refinement_of_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3219/3243] Replayed BBFM.Binary.LogConcavity.UniformPowerPotential
warning: BBFM/Binary/LogConcavity/UniformPowerPotential.lean:17:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: BBFM/Binary/LogConcavity/UniformPowerPotential.lean:62:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
info: BBFM/Binary/LogConcavity/UniformPowerPotential.lean:91:0: 'BinaryUniformPower.potential_step' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/UniformPowerPotential.lean:92:0: 'BinaryUniformPower.window_sum_le_potential' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/UniformPowerPotential.lean:93:0: 'BinaryUniformPower.potential_window_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/UniformPowerPotential.lean:94:0: 'BinaryUniformPower.pc_moving_sum_of_potential_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3220/3243] Replayed BBFM.Binary.LogConcavity.UniformPowerWindow
info: BBFM/Binary/LogConcavity/UniformPowerWindow.lean:85:0: 'BinaryUniformPower.increasing_prefix_of_final_increase' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/UniformPowerWindow.lean:86:0: 'BinaryUniformPower.increasing_window_powerConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/UniformPowerWindow.lean:87:0: 'BinaryUniformPower.increasing_prefix_powerConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3221/3243] Replayed BBFM.Binary.LogConcavity.UniformPowerShape
warning: BBFM/Binary/LogConcavity/UniformPowerShape.lean:19:40: Variable name `j` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _j

Note: This linter can be disabled with `set_option linter.unusedVariables false`
info: BBFM/Binary/LogConcavity/UniformPowerShape.lean:121:0: 'BinaryUniformPower.window_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/UniformPowerShape.lean:122:0: 'BinaryUniformPower.window_reflection' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/UniformPowerShape.lean:123:0: 'BinaryUniformPower.window_lower_increasing' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3222/3243] Replayed BBFM.Binary.LogConcavity.UniformPowerClosure
warning: BBFM/Binary/LogConcavity/UniformPowerClosure.lean:91:76: Unused tactic linter: `omega` does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
warning: BBFM/Binary/LogConcavity/UniformPowerClosure.lean:91:76: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
warning: BBFM/Binary/LogConcavity/UniformPowerClosure.lean:91:60: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
info: BBFM/Binary/LogConcavity/UniformPowerClosure.lean:140:0: 'BinaryUniformPower.window_lower_powerConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/LogConcavity/UniformPowerClosure.lean:141:0: 'BinaryUniformPower.window_powerConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3223/3243] Replayed BBFM.Binary.LogConcavity.UniformPowerPolynomial
warning: BBFM/Binary/LogConcavity/UniformPowerPolynomial.lean:11:25: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LogConcavity/UniformPowerPolynomial.lean:18:17: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LogConcavity/UniformPowerPolynomial.lean:18:29: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LogConcavity/UniformPowerPolynomial.lean:20:17: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LogConcavity/UniformPowerPolynomial.lean:20:29: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LogConcavity/UniformPowerPolynomial.lean:21:18: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LogConcavity/UniformPowerPolynomial.lean:25:10: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LogConcavity/UniformPowerPolynomial.lean:34:18: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/LogConcavity/UniformPowerPolynomial.lean:37:25: `if_neg` has been deprecated: Use `ite_eq_right` instead
warning: BBFM/Binary/LogConcavity/UniformPowerPolynomial.lean:40:18: `if_pos` has been deprecated: Use `ite_eq_left` instead
info: BBFM/Binary/LogConcavity/UniformPowerPolynomial.lean:70:0: 'BinaryUniformPower.uniform_preserves_powerConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3224/3243] Replayed BBFM.Binary.UniformProducts
warning: BBFM/Binary/UniformProducts.lean:55:43: `if_pos` has been deprecated: Use `ite_eq_left` instead
info: BBFM/Binary/UniformProducts.lean:67:0: 'BinaryResearch.uniform_product_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/UniformProducts.lean:68:0: 'BinaryResearch.uniform_factors_powerConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3225/3243] Replayed BBFM.Binary.GeometricShape
info: BBFM/Binary/GeometricShape.lean:76:0: 'BinaryResearch.geometric_source_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/GeometricShape.lean:77:0: 'BinaryResearch.source_recurrence_summands_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [3226/3243] Replayed BBFM.Binary.SourceCentralLC
warning: BBFM/Binary/SourceCentralLC.lean:17:4: `if_pos` has been deprecated: Use `ite_eq_left` instead
warning: BBFM/Binary/SourceCentralLC.lean:17:31: `if_pos` has been deprecated: Use `ite_eq_left` instead
info: BBFM/Binary/SourceCentralLC.lean:113:0: 'BinaryResearch.binomial_sq_lower_central_concavity' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/SourceCentralLC.lean:114:0: 'BinaryResearch.source_lower_central_concavity' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/SourceCentralLC.lean:115:0: 'BinaryResearch.source_lower_central_logconcavity' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/SourceCentralLC.lean:116:0: 'BinaryResearch.source_adjacent_to_center_logconcavity' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3227/3243] Replayed BBFM.Binary.SourceCentralLCFinite
info: BBFM/Binary/SourceCentralLCFinite.lean:99:0: 'BinaryResearch.centralBase098_source' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/SourceCentralLCFinite.lean:100:0: 'BinaryResearch.adjacentCenterLC_even_le98' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BBFM/Binary/SourceCentralLCFinite.lean:101:0: 'BinaryResearch.source_adjacent_to_center_logconcavity_all' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3230/3243] Replayed Swarm.Contributions.BBFM7SlopePC
info: Swarm/Contributions/BBFM7SlopePC.lean:193:0: 'Swarm.BBFM7.SlopePC.prefix_pc_step' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Swarm/Contributions/BBFM7SlopePC.lean:194:0: 'Swarm.BBFM7.SlopePC.prefix_pc_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Swarm/Contributions/BBFM7SlopePC.lean:195:0: 'Swarm.BBFM7.SlopePC.revised_of_slope_pc' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3231/3243] Replayed Swarm.Contributions.BBFM7StrictSlope
info: Swarm/Contributions/BBFM7StrictSlope.lean:219:0: 'Swarm.BBFM7.SlopePC.strict_even' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Swarm/Contributions/BBFM7StrictSlope.lean:220:0: 'Swarm.BBFM7.SlopePC.revised_of_slope_inequalities' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3236/3243] Replayed Swarm.Contributions.BBFM7ResidualSlopeReduction
info: Swarm/Contributions/BBFM7ResidualSlopeReduction.lean:27:0: 'Swarm.BBFM7.ResidualSlopeReduction.revisedConjecture7_of_residualPC_and_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [3238/3243] Replayed Swarm.Contributions.BBFM7VariationSlopeReduction
info: Swarm/Contributions/BBFM7VariationSlopeReduction.lean:67:0: 'Swarm.BBFM7.VariationSlopeReduction.residual_pc_of_corrected_variation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Swarm/Contributions/BBFM7VariationSlopeReduction.lean:68:0: 'Swarm.BBFM7.VariationSlopeReduction.revisedConjecture7_of_variation_and_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [3239/3243] Replayed Swarm.Contributions.BBFM7DownstreamLagShift
info: Swarm/Contributions/BBFM7DownstreamLagShift.lean:154:0: 'Swarm.BBFM7.DownstreamLagShift.shift_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Swarm/Contributions/BBFM7DownstreamLagShift.lean:155:0: 'Swarm.BBFM7.DownstreamLagShift.suffix_tail_payment' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (3243 jobs).
BBFM7: open completed successfully (3243 jobs; 
replayed every contribution and endpoints audit to only ,
, and ). The Lean theorems above are
kernel-verified components, not merely candidates.
