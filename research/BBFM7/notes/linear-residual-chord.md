# Linear-width residual concavity via a four-point layer

Scope: the actual corrected residual of the binary numerator, not the whole BBFM7 conjecture. New argument: replace the square-root-width central region by a linear-width band, without a source-PC or residual-PC premise.

## Statement

For m >= 96, let q = floor(m/3), let W = 2^r <= q with r >= 5, and write c = center(2m). Then

    2 R(c-1-u) - R(c-2-u) - R(c-u) >= 0
    (1 <= u < W),

where R = residual(2m). Consequently every PowerConcaveAt parameter p >= 1 works there. The center pair u=0 is already handled by residual symmetry and monotonicity. Taking the largest allowed W gives W > q/2, so this is a linear-width band, not a finite extension of the earlier square-root-width estimate.

## Dependencies and proof

Use the strict central midpoint-chord theorem in BBFM7CentralChordInduction (PR #103) and the existing mass-normalization theorem from commit 317983991c64fac896d50ab99e5255560e30a062, whose dependency is copied unchanged.

1. Set j=q+1. By the exact block expansion write the residual R=E+U, with U the sum of the residual blocks i=j+1,...,m, obtained by removing one factor 1+X from each source block. The identity

       (1+X) E = prefixNumerator(m,j) - (-1)^c amplitude(2m) X^c

   is exact. Below c, the absolute value of each E coefficient is bounded by the partial coefficient mass of the nonnegative prefix, hence by M=4^m 5^j. In particular the curvature of E at c-1-u is >= -4M. No monotonicity or PC of E is used.

2. Each high block has 2i-1 binomial factors available. Use one to fill each of its m-i even-geometric tail factors and reserve two for dyadic smoothing. This is possible since 3i >= m+3. The strict midpoint-chord estimate for numB(i) restricts to width W because i >= W. Dyadic smoothing doubles the midpoint width, and the remaining ordinary binomial and filled-uniform convolutions preserve it. Thus every high residual block has nonnegative curvature at c-1-u for 1<=u<W.

3. For the top block use Q=(1+X)^2 numB(m)(X^2), and H=(1+X)^d where d=2m-3. A symmetric unimodal polynomial of degree d has the exact centered-uniform decomposition

       H = sum_{a=0}^{floor(d/2)} (H_a-H_{a-1}) X^a (1+...+X^{d-2a}).

   Every layer has nonnegative curvature after convolution with Q on this band: curvature of a layer is a difference of first differences of Q at two indices with the same fixed midpoint. The important layer is a=m-3, of length four. Its curvature at z=c-1-u is its weight w times

       Delta Q(z+a-d) - Delta Q(z-a+1)
       = Delta numB(m)(floor((2 center(m)-1-u)/2))
         - Delta numB(m)(floor((2 center(m)+3-u)/2)).

   The two indices differ by two. For u>=2 their upper index is <=center(m), and their sum satisfies the strict width-W midpoint-chord premise. Thus the difference is >=K=2^(2 floor(m/2)). For u=1, use the known central-slope estimate at center(m)-1 and the nonpositive first difference at center(m)+1; the same bound follows. All other layers are nonnegative, so the top block curvature is >=wK.

4. Here

       w = choose(2m-3,m-3)-choose(2m-3,m-4)
         = 4/(m+1) choose(2m-3,m-3)
         >= 4^m/(8m^2).

   The last inequality follows by comparing to the middle binomial coefficient, which is >=2^(2m-3)/(2m-2); the adjacent coefficient is at least half the middle for m>=4.

   For q>=32,

       8^q >= 320 (3q+2)^2 5^q,

   proved by checking q=32 and multiplying the induction hypothesis by 8, since 5(3q+5)^2 <= 8(3q+2)^2. Hence 2^m >= 320 m^2 5^q and K>=2^(m-1)>=160 m^2 5^q. It follows that wK >= 4*4^m*5^(q+1)=4M. This pays the entire possibly negative low-prefix curvature. All inequalities are integral after clearing the positive denominators.

5. Summing yields the claimed residual curvature. Nonnegative coefficients and ordinary concavity imply the local Turan inequality and PC(p) for all p>=1, by

       p(b^2-ac)-(b-a)(c-b)
       =(p-1)(b^2-ac)+b(2b-a-c).

## Lean candidates

- BBFM7LinearResidualChord.lean: centered layer, high residual chord, and top layer bound.
- BBFM7LinearResidualAssembly.lean: explicit exponential budget, exact prefix error assembly, and PC transfer.
- BBFM7LinearResidualResult.lean: unconditional region endpoints residual_linear_curvature and residual_linear_pc, using the unchanged mass-normalization dependency.

These are new candidates, not claimed kernel-checked in this session. No existing protected file was edited; no placeholder axiom or native shortcut is intended. The toolchain is not installed in the local environment; GitHub CI must be checked before treating the Lean endpoint as verified. The argument still leaves the intermediate coefficient range and mixed-slope part of the terminal theorem unresolved.

## Exact independent checks

Python integers, using the exact recurrence and carry-free packed polynomial multiplication:

- For all m=96,...,4096 (4001 values), checked the four-point weight estimate, the scalar absorption inequality and the mass-normalization bound. Minimum bit-length difference between the exact lower bound wK and the actual amplitude-based prefix budget was 8 (m=96).
- For all m=96,...,128 and every u=0,...,W-1 (1056 positions), independently constructed numB(2m) and the corrected residual, checked symmetry and nonnegativity, and checked curvature >=0. For u>=1 checked the stronger inequality curvature >=wK-4 amplitude(2m) 5^j. All passed.

Finite checks are a diagnostic, not the proof of the infinite region.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3252 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
