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

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
