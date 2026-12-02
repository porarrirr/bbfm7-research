# Exact physical-cell signed moments, with no upper row cutoff

Refs #1, #454, #446, #478, #493. Claim 7308948498. Base #493 repaired
head `d6ce44a55b7490fd2f01314fa932084a5bf133b6`, on audited #410
`ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6`.
This is a mathematical proof and a Lean proof-candidate chain for the
**literal stochastic moment obligations**, not yet a curvature theorem.

## 1. Uniform cap variance without a limit

Let T be the exact finite-scale survival from #493, b=2^k with k at
least the last retained scale, and a=T(b)<1. Set

    A = S_b/(1-a)
    H = H_b/(1-a) + b S_b a/(1-a)^2

where S_b=sum_(j<b) T(j), H_b=sum_(j<b) j T(j). The aligned finite sums
satisfy, for every natural n,

    S_(bn) = A - a^n A
    H_(bn) = H - a^n (H + bn A).

Induction uses T(bn+j)=a^n T(j) and the two identities
S_b=A-aA, H_b=H-a(H+bA). No infinite differentiation, convergence
theorem or infinite probability space is required.

For the cap K=bn-1 the mean is S_(bn)-1 and the second raw moment is
2H_(bn)-S_(bn)+1. The difference between the completed variance and
this capped variance is exactly

    a^n [2H + A(2bn-1-2(A-1)) + a^n A^2].

For any original finite K, choose n with bn>=K+1 and 2bn-1>=2(A-1).
Then every term in brackets is nonnegative. The cap mean and cap
variance are monotone in the cap for the same law (the latter
increment is T(K+1)(2K+1-2 mu_K-T(K+1))>=0). Thus the completed mean
A-1 and variance 2H-A+1-(A-1)^2 dominate *every* original finite cap,
even when the row m is unbounded. This resolves the missing
paper-level geometric completion in #493. The proof-candidate theorem
is cap_le_completed.

## 2. Literal dependent source, one signed square

Write the original centered source loss as D=sum_i B_i L_i, with
B_i=2*2^i[p_i-p_(i+1)], p_i=z^(2^i)/(1+z^(2^i)).
For the fine prefix D_f, use #493's actual conditional survival law
and affine comparison. Prefix marginal consistency means that the
prefix payoff in jointExpect at depth h+t equals the actual depth-h
payoff, without assuming independence. The deterministic fine
bound is F=Var Z+(E Z-S0)_+^2 with S0=4/(1-lo).

For the actual suffix D_c, each layer has three simultaneous L2 bounds:

    B_i/p_i sqrt(3)
    B_i/p_i sqrt((3/2) p_i m / 2^i)
    B_i m / 2^i.

The first follows from the audited scaled-lag second moment. The
second uses the actual pathwise capacity L_i<=m/2^i, hence the square
is at most (p_i m/2^i)*(p_i L_i), and the audited first moment
E(p_i L_i)<=3/2. The third is the deterministic capacity itself.
Sum the minimum bounds by Minkowski, under the actual joint law.

Since D_c>=0, (D-S)_+ <= (D_f-S0)_+ + D_c whenever S>=S0.
A single normalized norm A0 therefore pays both physical moments:

    E[(D-S)_+] <= sqrt(m) A0,
    E[(D(D-2S))_+] <= m A0^2.

The first uses Cauchy-Schwarz under jointExpect, the second the
pointwise inequality (D(D-2S))_+ <= (D-S)_+^2 (D,S>=0).
No separate adverse first moment replay or signed mean enclosure
is necessary.

For i>=9, the coarse normalized bound is at most
sqrt(6*2^i*z^(2^i)). It decreases by at least a factor of two
when z^(2^i)<=1/8. A finite geometric potential pays every remaining
layer by 2 sqrt(6*512*(8/9)^512) < 10^-9, independent of m/depth.
Thus the original 10^-9 padding has a paper proof.

For a physical cell 0<lo<=z<=hi<=8/9, choose the **exact**
comparison ratio r_i=rho(lo^(2^i)), and use the exact positive
score upper bound

    C_i=2*2^i*min(p(hi^(2^i))-p(lo^(2^(i+1))),
      hi^(2^i)*(1-lo^(2^i))/((1+lo^(2^i))*(1+lo^(2^(i+1)))).

These follow from monotonicity of rho and p and
p(x)-p(x^2)=x(1-x)/((1+x)(1+x^2)).
For the retained coarse rows use C_i, p(lo^(2^i)), p(hi^(2^i)).
The final exact_cell_unbounded and exact_cell_capped statements
have *only physical domain assumptions*, no supplied probability,
moment, variance, ratio, coefficient, guard-Boolean or first-moment
premise. They bound the actual jointExpect quantities by explicit
real scalar expressions; they do not assert that the scalar
Fourier curvature ledger is positive.

## 3. Executed exact diagnostics

All comparisons below are rational; displayed decimals are not used
in acceptance. The original 345 #493 margins were independently
reproduced. Replacing the first moment replay by p=su(q), where q
bounds E[(D-S)_+^2]/m, gives:

| M | U | positive cells | exact minimum q-only scalar margin |
|---:|---:|---:|---:|
| 2048 | 2560 | 115/115 | 20520784992570036647/50000000000000000000 |
| 2560 | 4096 | 115/115 | 10392403271716230281/20000000000000000000 |
| 4096 | none | 115/115 | 54373059393573020459/100000000000000000000 |

For direct compatibility with exact_cell_capped/unbounded, use
intervals enclosing the **exact endpoint survival ratios**, not
rounded upper survival ratios interpreted as another distribution.
Variance of unrelated ordered distributions is not monotone.
Enclose the exact same-law survival sums on both sides, use its
mean lower bound in variance subtraction, and bound the affine
weights and tail by the original outward C_i and p endpoints.
This second independent replay passes all 345 cells, with minima:

| M | U | exact minimum q-only scalar margin (exact endpoint law) |
|---:|---:|---:|
| 2048 | 2560 | 20520784992570036669/50000000000000000000 |
| 2560 | 4096 | 6495252044822643929/12500000000000000000 |
| 4096 | none | 10874611878714604241/20000000000000000000 |

The minimum is >41/100. The failed single unbounded M=2048 experiment
has 51/115 positive q-only margins, so it is not claimed.
Both replays used precisely the original 115 closed z cells, not a
new region or sampled z points. These are external arithmetic
diagnostics for the #478 paper scalar ledger; the directed real
scalar evaluator and the full signed Fourier integral adapters
are still missing in Lean.

Reproduce: copy the Python code in the parent
`multiscale-binary-survival-moments.md` to a file, then change the
one line in cell from

    q,p,qp,pp=moments(lo,hi,M,U)

to

    q,p,qp,pp=moments(lo,hi,M,U)
    p=su(q)

and run it. For the exact-endpoint law replay additionally make
these replacements:

    # rows: enclose the exact rho(x) rather than choosing a rounded law
    B,up(1-2*v),y/(1+y)))  ->  B,(dn((1+x*x)/(1+x)**2),up((1+x*x)/(1+x)**2)),y/(1+y)))
    # blockmom:
    all(0<=x<=1 for x in r) -> all(0<=a<=b<=1 for a,b in r)
    r[0]>=1 -> r[0][1]>=1
    t=[point(r[0])] -> t=[r[0]]
    point(r[k+1] if k+1<len(r) else 1) -> (r[k+1] if k+1<len(r) else point(1))

For this second replay omit the parent's standalone 260 tests, which
expect point ratios rather than intervals. The four row-band
diagnostics are otherwise unchanged.

Independent finite exact test (executed):

```python
from fractions import Fraction as F
from math import prod
cases=[(F(1,2),),(F(3,4),F(2,3)),(F(99,100),F(1),F(5,6)),
       (F(9,10),F(99,100),F(1),F(1)),(F(0),F(1)),(F(1),F(2,3),F(1))]
checks=caps=0
for r in cases:
    def T(n):return prod(x**(n//2**j) for j,x in enumerate(r))
    b=2**(len(r)-1);a=T(b);assert 0<=a<1
    S=sum((T(j) for j in range(b)),F(0));H=sum((j*T(j) for j in range(b)),F(0))
    A=S/(1-a);J=H/(1-a)+b*S*a/(1-a)**2
    mean=A-1;var=2*J-A+1-mean**2
    for n in range(17):
        N=b*n
        assert sum((T(j) for j in range(N)),F(0))==A-a**n*A
        assert sum((j*T(j) for j in range(N)),F(0))==J-a**n*(J+N*A)
        checks+=2
    mu=raw=prev=F(0)
    for K in range(81):
        if K:
            mu+=T(K);raw+=(2*K-1)*T(K)
        v=raw-mu**2
        assert prev<=v<=var and mu<=mean
        prev=v;caps+=1
print(checks,caps)
assert 4*6*512*F(8,9)**512<F(1,10**18)
```

Output: 204 exact aligned identities; 486 cap mean/variance tests;
the last tail square inequality also passed.

## 4. Lean modules and verification boundary

New modules: BBFM7MultiBitCompletion, BBFM7MultiBitSourcePayment,
BBFM7MultiBitTail, BBFM7MultiBitCellTransport, BBFM7MultiBitExactCell.
They contain the finite completion, actual prefix marginal,
actual all-depth layer norms and normalized signed endpoint
proof scripts. The repaired branch compiles locally.

Original #493 Research run 46631125882, job 142585628887, compiled
MultiBitLaw with actual_excess_le_cap and actual_root_payoff_le_dom
printing only propext, Classical.choice, Quot.sound. Three binary
block identities and capVar_step also elaborated with these axioms.
The overall run failed on the two cap sum lemmas in MultiBitBlocks
before the full replay/audit. Repaired these two diagnostic locations
in the #493 branch at d6ce44a55b7490fd2f01314fa932084a5bf133b6;
repair CI not yet verified. Rebased this independent child branch
on that repair. No existing files changed relative to its new base.

The repaired branch was compiled locally with `lake build Swarm` and
replayed with `python3 scripts/.check_research_isolated.py --base
origin/main`; all 54 contribution modules were replayed in fresh kernel
processes and the endpoint/axiom audit reported `BBFM7: open`. The
isolated replay script is a local memory-bounding harness only and is
intentionally untracked; it does not skip any contribution module.
No terminal theorem, protected source edit or issue closure.
Remaining: exact-head Research CI of both parent and child; prove
directed scalar evaluation bounds for the
exact normalized budgets; instantiate the signed reference-polar
integral (#478) with the paid moments, deterministic damping,
reference error and exterior arc, then detilt. The 345 external
positive margins alone do not prove LC. Do not merge until verified.
