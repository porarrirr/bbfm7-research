# Equal-degree marked-pair kernels and exact source slices

## Status

Candidate all-index mathematical development, not a terminal proof or
refutation. Lean compilation is pending; no Lean/lake/gh executable is
available locally, and direct git access fails. Only new research modules
and this note are added. Related: #1, #65, #71, #73. The first-fill
factorization overlaps the concurrent multiscale result #73; the distinct
contribution here is the synchronized kernel family and its actual
coefficient-weighted slices.

## Exact decomposition (not an approximation)

Write P_m = numB(2m), Z = (1+X)^2, Y = 1+X^2, J_i = jump(i), and
T(m,j) = tailFactor(m,j). The identities J_(2r)=Y and
J_(2r+1)=Y J_r(X^2) give by induction

    T(m,j) = Y^(m-j) T(floor(m/2),floor(j/2))(X^2).

Let h=floor(m/2), D_r=sourceBlock(h,r)(X^2), and

    H_s = sum_(v=0)^s Z^v Y^(s-v)
    K_(a,s) = Z^a H_s.

The original block at j is Z^j Y^(m-j) times the lifted lower prefix
through floor(j/2). Exchange the two finite sums:

    P_m = sum_(r=0)^h K_(2r,m-2r) D_r.
    S_m = Z^m numB(m)(X^2) = sum_(r=0)^h Z^m D_r.

All K in the first sum have degree 2m. The recurrence
K_(a,s+1)=Y K_(a,s)+Z^(a+s+1) shows that the original geometric
summand J_(m-1)P_(m-1) is Y G_m, where

    G_m = sum_(0<=r<=h,2r<m) K_(2r,m-1-2r) D_r.

The other recurrence K_(a,s+1)=Z K_(a,s)+Z^a Y^(s+1) gives

    R_m = P_m-Z G_m = sum_(r=0)^h Z^(2r)Y^(m-2r)D_r >=_coeff 0,
    R_m = Y^m sum_(r=0)^h Z^(2r)T(h,r)(X^2)numB(r)(X^4).

In particular, the exact original source/smoothing/remainder relation is

    2X P_m = Z S_m - Y R_m.

These identities retain the dependence of both recurrence summands on
the same lower blocks, rather than treating them as independent
arbitrary LC sequences.

## A uniform all-index kernel inequality

For fixed a,s put d=2(a+s), B=Z^a Y^s, and
Q=Z^(a+s+1)-Z^a Y^(s+1). The telescoping identity is Q=2X K_(a,s).
One interpretation of Q is the subset enumerator of a set partitioned
into a+s+1 pairs, with at least one of s+1 designated pairs singly
occupied. The exact differential identity is

    (1+X)Q' = (d+2)Q + 2(s+1)(1-X)B.

Indeed, subtract the derivative of Z^a Y^(s+1) from the binomial term;
the only defect is (d+2)(Z^aY^(s+1))-(1+X)(Z^aY^(s+1))'.
Comparing coefficients and using Q=2XK gives, for every k>=0,

    (k+2) K[k+1] - (d+1-k) K[k] = (s+1)(B[k+1]-B[k]).

Since Z=Y+2X, H_s coefficientwise dominates (s+1)Y^s.
Consequently K[k]>=(s+1)B[k]>=0. Substitution into the exact
recurrence proves the simultaneous inequalities (including zero tails)

    (d-k)K[k] <= (k+2)K[k+1],
    (k+1)K[k+1] <= (d+1-k)K[k].

For any two kernels K,L with the same d and 1<=i<=j, multiply the
lower inequality at i-1 by L[j], the upper inequality at j by K[i-1],
and use i<=j:

    (j+1)K[i-1]L[j+1]
      <= (d+1-j)K[i-1]L[j]
      <= (d+1-i)K[i-1]L[j]
      <= (i+1)K[i]L[j]
      <= (j+1)K[i]L[j].

Cancel the positive integer j+1. Thus

    K[i-1]L[j+1] <= K[i]L[j].

No restriction on the parameter, edge region, or central region is
needed. The proof is a polynomial/counting identity and positivity,
not an asymptotic or numerical inequality.

## Actual source slices and remaining coupling

Define the polynomials

    W_(m,u) = sum_(r=0)^h coeff(sourceBlock(h,r),u) K_(2r,m-2r).

The exact decomposition above, expanded by lower coefficient index,
gives

    coeff(P_m,k) = sum_(u=0)^floor(k/2) coeff(W_(m,u),k-2u).

The weights are the original nonnegative lower coefficients, not
independently selected numbers. Summing the ordered kernel inequality
with products of these weights proves for every m,u,v,1<=i<=j

    W_(m,u)[i-1] W_(m,v)[j+1] <= W_(m,u)[i] W_(m,v)[j].

In particular every unshifted slice is LC and the whole slice family
is strongly synchronized. In the shifted source, whenever u<=v and
2v<k this controls the orientation

    W_(m,v)[k-2v-1] W_(m,u)[k-2u+1]
       <= W_(m,v)[k-2v] W_(m,u)[k-2u].

It does not prove the opposite orientation, which involves reversed
effective indices. Nor does it prove that convolution by an arbitrary
dyadically lifted LC input preserves LC. For example K_(0,s)(-1)=2^s
while all kernels of positive a vanish at -1. Convolution of K_(0,s)
with a sufficiently long flat sequence supported on even indices has
alternating unequal plateau values; it cannot be LC in that plateau.

The remaining task is to exploit the genuine dependence of the
weights across u, rather than attempt a source-independent closure.
A proof must aggregate the reverse cross terms against positive
within-slice and ordered cross defects, including support boundaries.

## Exact obstruction to naive full-block LC

Although the outer kernels are synchronized, the full blocks
C_r=K_(2r,m-2r) D_r need not be LC. At m=11, r=0, k=37,
their exact coefficients at k-1,k,k+1 are

    66909440, 66907632, 66909440.

The Turan determinant is -241941266176. Thus even the diagonal
term fails; this is NOT a counterexample to RevisedConjecture7.

Reproducible independent exact integer witness:

```python
from math import comb
def conv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c
def geom(L,s):
    return [int(i%s==0) for i in range(s*(L-1)+1)]
m=11; h=m//2; Z=[1,2,1]; H=[1]
for s in range(1,m+1):
    H=[a+b for a,b in zip(conv(Z,H),
       [comb(s,i//2) if i%2==0 else 0 for i in range(2*s+1)])]
tail=[1]
for i in range(1,h+1):
    tail=conv(tail,geom(2*(i&-i),4))
C=conv(H,tail); k=37
assert C[k-1:k+2]==[66909440,66907632,66909440]
assert C[k]**2-C[k-1]*C[k+1]==-241941266176
```

An independent exact integer carry-free packing scan verified the
two-level sum equals the source in every m=10..64. Among 3,222,805
unordered (r,t,k) comparisons including diagonal terms in the lower
half, 204,347 ordinary mixed LC inequalities failed, 279,701 mixed
PC(n-1) inequalities failed, and 2,424,393 strong synchronization
tests failed. These counts are computational diagnostics, not a
general theorem. The explicit n=22 example suffices to exclude this
particular blockwise approach.

## Lean candidates

- BBFM7MarkedPairKernels.lean: exact telescoping and differential
  identities, domination, ratio sandwich, ordered-pair inequality.
- BBFM7MarkedPairSource.lean: literal two-level source and both
  recurrence summands, positive first-fill remainder and factorization.
- BBFM7MarkedPairSlices.lean: source-weighted slices, all-index ordered
  cross inequality, one orientation after lower shifts, marked identity.

These are proposed proofs; kernel elaboration and the repository
audit must succeed before any Lean theorem is treated as verified.
Root issue #1 stays open.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3277 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
