# Continuous count soundness for the exact polar evaluator

Refs #1, #228, #462. Claim comment 7307457519. This is a partial
formalization candidate, not a terminal theorem.

## Obstruction and resolution

The 32-cell large-tilt computation in #462 uses a rational value D. Its
count-dependent component is

    F(N) = (C + sum_t a_t min(b_t, N c_t))^2 / N,  N >= N0 > 0.

The source defines normMax by a fold over the actual terms, starting at
F(N0), and adding F(b_t/c_t) exactly when b_t/c_t >= N0. Evaluating these
finitely many points by itself does not justify the continuous half-line.

The proof uses a finite set of rational breakpoints containing N0.
For an arbitrary real N >= N0, choose L as the greatest retained point
at or below N and, if it exists, U as the least point at or above N.
Every term is either saturated at L or unsaturated throughout [L,U].
Consequently the numerator before squaring is A+B*N on the interval.
For L<U and L<=N<=U, the exact chord gap is

    ((U-N)/(U-L)) F(L) + ((N-L)/(U-L)) F(U) - F(N)
      = A^2 (N-L)(U-N)/(L U N) >= 0.

For L=U use the endpoint directly. If U does not exist all terms are
saturated, so F(N)=A^2/N <= A^2/L. This proves a bound on every real
N, without sampling, a finite upper count cutoff, differentiability,
or sign assumptions on A, B or the coefficients a_t,b_t. The only
denominator conditions are N0>0 and c_t>0. Empty lists, duplicate cuts,
negative cuts and cuts below N0 are covered.

## Lean candidates

- Swarm.BBFM7.ClippedNormMax.normMax_sound proves the exact rational
  fold bounds the real expression. Endpoint membership, the fold's
  retention predicate, rational/real casts, adjacent intervals and
  the terminal tail are explicit.
- Swarm.BBFM7.ClippedPolarCount.sqrt_bounds derives the lower and upper
  directed sqrt bounds from Nat.sqrt and Euclidean division. le_up
  supplies upward rounding.
- Swarm.BBFM7.ClippedPolarCount.physical_cell_D_sound specializes the
  continuous count bound to the five strides [2,4,8,16,32] of #462.
  The base is max(49,2048*l). The actual domain m>=2048, z>0, l<=z
  and mz>=49 implies this base bound. Positivity of each c_t follows
  from Z=(j+1)/96>0. No accept=true hypothesis is needed for this
  count/sqrt soundness theorem.

## Integration boundary

Independent main-based branch, because the checked #462 head
e373e942a71bffeca8f4473d61c535be0d1d96e4 failed Research verification
(run 46618385666, factor elaboration errors and replay exit 134).
The generic fold is the exact same arithmetic as #462's normSq and
normMax, with projections Term.a/b/c as parameters. The specialized
cell reproduces Croot, Cprev, n, terms and D from the pinned source,
discarding only Row fields not read by terms (which reads only w).
When the parent modules compile, instantiate normMax_sound with
the original Term projections and unfold normSq, normMax, sumQ and
step; the original count expression uses the same operations.
The adapter into the original marginData is not compiled or included
in this independent branch. No claim is made that the original
weighted moment envelope itself, the 32-cell margin acceptance,
Gaussian/Fourier integration, or log-concavity endpoint is proved.

A separate active claim (comment 7307412404) addresses the weighted
first/second moment recursion. This contribution does not duplicate
that work.

## Independent diagnostics (not kernel verification)

Exact Python Fraction arithmetic, integer isqrt, grid 10^16 and
the actual five-stride formulas. All 32 cells were checked at every
retained breakpoint (148 distinct points counted per cell), at 16
equally spaced rational points strictly within every adjacent
interval, and at the last point multiplied by 2^k for k=1..20:
2644 exact test points total, all passed. Two synthetic empty-list
and coincident/negative-breakpoint signed-coefficient tests added
42 points, all passed. Directed sqrt square inequalities also passed.

Reproduction:

```python
from fractions import Fraction as F
from math import isqrt
Q = 10**16
def up(x): return F(-((-x*Q).__floor__()),Q)
def sl(x): return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x): return sl(x)+F(1,Q)
def cell(j):
    l,z=F(j,96),F(j+1,96)
    pL,pU=l/(1+l),z/(1+z)
    cutoff=F(1,4)
    S=up(2/(2-cutoff**2))
    Croot=su(1+max(0,4/(2-cutoff**2)-2)*(1-2*pL)*S)
    Cprev=su(F(2))/((1-pU)*(2-cutoff**2))
    ts=[]
    for w in (2,4,8,16,32):
        y,x=z**w,z**(w//2)
        C=up((1+y)*F(71,100)+y/(2*(1+y))+x*(1+x)/(2*(1+x*x))*Cprev)
        rat=l**w*(1+l**w)/(1+l**(2*w))
        ts.append((2*(1-rat),w*C,z**(w-1)))
        Cprev=C
    return Croot,max(F(49),2048*l),ts
def test(C,N0,ts):
    def f(N): return (C+sum(a*min(b,N*c) for a,b,c in ts))**2/N
    cuts=sorted({N0,*[b/c for a,b,c in ts if b/c>=N0]})
    M=f(N0)
    for a,b,c in ts:
        if b/c>=N0: M=max(M,f(b/c))
    assert M==max(map(f,cuts))
    pts=set(cuts)
    for L,U in zip(cuts,cuts[1:]):
        pts.update(L+(U-L)*F(k,17) for k in range(1,17))
    pts.update(cuts[-1]*2**k for k in range(1,21))
    D=up(su(M)+F(1,10**12))
    assert sl(M)**2<=M<=su(M)**2<=D**2
    assert all(f(N)<=M and f(N)<=D**2 for N in pts)
    return len(pts),len(cuts)
out=[test(*cell(j)) for j in range(32)]
edge=[test(F(3),F(2),[]),test(F(-5),F(2),
      [(F(-3),F(4),F(2)),(F(2),F(6),F(3)),(F(4),F(-1),F(1))])]
assert sum(x[0] for x in out)==2644
assert sum(x[1] for x in out)==148
assert sum(x[0] for x in edge)==42
```

## Verification limits

Main checked at 076a1cd75734ec8b7b2f9411fd373035d2ce6d27,
Research verification run 46404904383 successful. Local Lean, Lake,
gh are unavailable and direct GitHub DNS resolution failed.
GitHub connector used instead of the board CLI for claim, branch,
draft PR and release. The mandatory local check_research.py was not
run. New modules must pass pinned Lean 4 compilation and the
research axiom audit before any proof status is upgraded. No protected
source or previously existing contribution changed.
