# A uniform cubic edge region for BBFM7

Root #1, task #22; continuation of PR #25. Candidate terminal for this
subregion only: `Swarm.BBFM7.UniformEdge.cubic_edge`.

## Statement

Write a_r(n)=coeff_r(numB n). For every k>=1 and n>=16(k+2)^3,

    a_{k-1}(n) a_{k+1}(n) < a_k(n)^2.

This covers indices growing as the cube root of n, not merely fixed k.
It does not address the full conjecture, where k may be on the order of
n log n. All source coefficients below refer to the original numerator.

## 1. Geometric majorants for partition and source blocks

Write P ≼ t if 0 <= coeff_i(P) <= t^i for all i. Nonnegative t,u suffice
for the product rule P ≼ t, Q ≼ u => PQ ≼ t+u, since

    coeff_i(PQ) <= sum_{a=0}^i t^a u^(i-a) <= (t+u)^i.

Each factor 1+X^d (d>=1) is ≼ 1. The dyadic exponent sum is bounded by
sum_{d>=0} floor(n/2^d) <= 2n, by splitting off the first term and
inducting on the finite sum length. Hence each partition summand is
≼ 2n and

    0 <= a_i(n) <= b(n)(2n)^i.

The exact unrolled identity (BinaryResearch.numB_unrolled) gives

    numB(2m) = sum_{j=0}^m sourceBlock(m,j)
    sourceBlock(m,j) = (1+X)^(2j) * H(m,j)(X^2),
    H(m,j) = numB(j) * prod_{i=j}^{m-1} uniform(jumpLength(i)).

Each uniform factor is ≼ 1, with constant coefficient one. Thus
coeff_0(H)=b(j) and 0<=coeff_l(H)<=b(j)(m+j)^l<=b(j)(2m)^l.
Consequently, with A_r=a_r(2m) and

    L_r = sum_{j=0}^m b(j) choose(2j,r),
    B_r = sum_{j=0}^m b(j) choose(j,r),
    S_r = 2^r B_r,

we have the exact inequalities

    L_r <= A_r <= sum_{l=0}^{floor(r/2)} (2m)^l L_{r-2l}.

## 2. Uniform binomial moment ratio and strict margin

The normalized binomial moment B_r / choose(m+1,r+1) is nondecreasing
and arithmetically concave for every nonnegative nondecreasing weight.
The previous note proves the concavity via the positive mixture of
1-choose(i,r+1)/choose(m+1,r+1). Each complement is nondecreasing by
the adjacent binomial ratio formula. Therefore, for 0<=a<m,

    (m-a) B_a <= (a+2) B_{a+1}.

For m>0, 2r<=m, K>=r+1 and d<=r, put R=2K/m. Each preceding step
has (m-a)>=m/2 and a+2<=K, so iteration gives

    B_{r-d} <= R^d B_r.

The arithmetic concavity also gives the normalized LC inequality.
Restoring the binomial factors yields, for 1<=k and k+1<=m,

    S_{k-1} S_{k+1} <= [(k+1)/(k+2)] S_k^2.

The additional ratio (m-k)/(m+1-k) from the exact binomial factors
has simply been bounded by one.

## 3. Explicit envelope, without asymptotic notation

Grouping the 2j objects into j pairs gives

    choose(2j,r)
      = sum_{d=0}^{floor(r/2)} choose(j,r-d) choose(r-d,d) 2^(r-2d).

One selects r-d occupied pairs, d of which are doubly occupied, then
chooses a member of each singly occupied pair. The same identity
follows by expanding (1+X)^(2j)=(1+X(2+X))^j. Hence

    L_r = sum_d choose(r-d,d) 2^(r-2d) B_{r-d} >= S_r.

Under 2r<=m and K>=r+1, choose(r-d,d)<=K^d and the moment ratio
from section 2 give, for x=KR/4=K^2/(2m),

    L_r <= S_r sum_d x^d,
    (1-x)L_r <= S_r                         [0<=x<=1].

For every l<=r/2 the same bound applies to L_{r-2l} with the same K.
Multiplying the source upper bound of section 1 by (1-x), and using
S_{r-2l} <= S_r R^(2l)/4^l, gives

    (1-x) A_r <= S_r sum_l y^l,
    y = 2m R^2/4 = 2K^2/m.

With t=K^2/m and 3t<=1, both x=t/2 and y=2t lie in [0,1].
The finite geometric sum identity yields

    (1-x)(1-y) A_r <= S_r.

Since (1-x)(1-y)=1-(5/2)t+t^2 >=1-3t and A_r>=0,

    S_r <= A_r,
    (1-3t) A_r <= S_r.

## 4. Strict source LC on the cubic range

Fix k>=1, m>=8(k+2)^3, set K=k+2 and t=K^2/m. All r<=k+1
satisfy 2r<=m and K>=r+1. Also 8Kt<=1, so q=1-3t>0 and

    q^2 >= 1-6t > 1-1/K.

By the envelope and strict moment margin, using S_k>0,

    q^2 A_{k-1} A_{k+1}
        <= S_{k-1} S_{k+1}
        <= (1-1/K) S_k^2
        < q^2 S_k^2
        <= q^2 A_k^2.

Cancel q^2. Odd n uses numB_odd and m=floor(n/2); n>=16(k+2)^3
implies m>=8(k+2)^3.

## 5. Evidence and validation status

Candidate Lean modules implement the product majorants, exact unrolled
block comparisons, moment margins, paired coefficient identity,
geometric moment estimates, source envelope and source-level endpoint
`Swarm.BBFM7.UniformEdge.cubic_edge`. No terminal BBFM7 theorem is asserted.
These modules have not been elaborated or kernel checked. No local Lean,
lake or gh executable is available, and the existing protected baseline
CI failure (#17) remains a blocker. Review and repair any compilation
errors without weakening the endpoint or audit.

Independent exact-arithmetic sanity check (not a proof) checked 5,355
nontrivial envelope instances for m<=600, r<=24, using a truncated
recurrence. Reproduction:

```python
from math import comb
M, R = 600, 24
rows = [[1]+[0]*R]
mom = [1]+[0]*R
cases = 0
for m in range(1,M+1):
    p,h = rows[-1],rows[m//2]
    q = 2*(m&-m)
    row = [sum(p[k-2*l] for l in range(min(q,k//2+1)))
           +sum(comb(2*m,k-2*l)*h[l] for l in range(k//2+1))
           for k in range(R+1)]
    rows.append(row)
    for k in range(R+1):
        mom[k] += comb(m,k)*h[0]
    for r in range(min(R,m//2)+1):
        base = (1<<r)*mom[r]
        assert base <= row[r]
        K = r+1
        if 3*K*K < m:
            assert row[r]*(m-3*K*K) <= base*m
            cases += 1
    for k in range(1,R):
        if 8*(k+2)**3 <= m:
            assert row[k]**2 > row[k-1]*row[k+1]
print(cases)
# 5355
```

`Swarm.BBFM7.UniformEdge.cubic_edge` now compiles locally under the research
settings. It proves strict source LC whenever `1 ≤ k` and
`16*(k+2)^3 ≤ n`:

```lean
(numB n).coeff (k-1) * (numB n).coeff (k+1) < ((numB n).coeff k)^2
```

Full verification command: `python3 scripts/check_research.py --base origin/main`.
The next mathematical challenge is the middle region, with k growing faster
than the cubic edge range; this result does not imply BBFM7.

## Terminal-obstruction reduction

`Swarm.BBFM7.CubicMiddleReduction.revisedConjecture7_of_cubicMiddleInteriorLC`
proves the registered conjecture from ordinary LC only in the complementary
strict-interior middle region `2 ≤ k`, `k + 1 < center(2m)`, and
`2m < 16*(k+2)^3`. Every strict-interior index satisfying
`16*(k+2)^3 ≤ 2m` is unconditionally discharged. This is not a terminal proof.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3277 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
