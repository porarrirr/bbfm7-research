# Reflected dyadic refinement via a metric bridge budget

**Status:** analytic proof of a generic signed-refinement closure under a
long-support hypothesis; Lean lemmas for the central finite-sum budget and
moving-center comparison are submitted for checking. The full analytic proof
has not yet been assembled into a Lean theorem. This is not a terminal
BBFM7 proof. See #69, #71, #84 and root #1.

## Statement

Let p >= 1 be an integer, L=p+1, N >= p+1, and let f be positive on
[0,N] and zero outside this interval. Assume the zero-extended local
power-concavity inequalities

    PC_p(a,b,c) = L*b^2 - b*(a+c) - (p-1)*a*c >= 0

at every index. Let D=2N+1 or 2N+2 and extend f antisymmetrically:

    g_i = f_i - f_(D-i).

Refine by the binomial mask of degree L and dyadic insertion,

    G_k = sum_i choose(L,k-2i)*g_i,

with zero-extended binomial coefficients. Then the clipped output

    F_k = G_k if 2k < 2D+L, and 0 otherwise

satisfies PC_p everywhere. It is positive precisely on the integer
interval from 0 to floor((2D+L-1)/2).

The support-length hypothesis is used only to separate the exceptional
left-edge difference from the cross-center contacts in the decreasing
reference profiles. There is no anti-diagonal monotonicity hypothesis
or finite bound on p.

## 1. The binomial wedge has an ordered triangle inequality

Use h=k-1, u_i=choose(p,h-2i), v_i=choose(p,h-2i-1),
b_i=choose(L,h-2i). Pascal and the adjacent binomial identity give

    L*(v_i*u_j-u_i*v_j) = 2*(j-i)*b_i*b_j.

For i<=j put W(i,j)=(j-i)*b_i*b_j; extend it symmetrically.
The exact identity of #71 reads

    L*PC_p(G_(k-1),G_k,G_(k+1))
      = 4*sum_(i<j) W(i,j)*D_p(i,j),

where

    d_i = g_(i+1)-g_i,
    D_p(i,j) = p*(g_(i+1)*g_j-g_i*g_(j+1))-(j-i)*d_i*d_j.

All sums are finite by the mask support; outside the joint coefficient support both consecutive coefficients vanish. This identity
can also be obtained by expanding both sides using the two Pascal
summands and the binomial adjacent identity.

**New key property:** W(i,j) <= W(i,t)+W(t,j) for i<=t<=j.
If either endpoint b vanishes this is immediate. Otherwise all
intermediate b are positive. Binomial coefficients at stride two are
log-concave, hence their reciprocals are discretely convex: if ac<=b^2
and a,b,c>0, then 2/b<=1/a+1/c (AM-GM). Increasing first differences
of the reciprocal sequence imply the secant inequality

    (j-i)/b_t <= (j-t)/b_i + (t-i)/b_j.

Multiply by b_i*b_t*b_j to obtain the claimed triangle inequality.
Only the ordered triangle is asserted: a full metric triangle
inequality can fail when the third point is outside the interval.
Every triangle used in the bridge argument has its intermediate point
between the two endpoints, including those used to compare distances
to either bridge.

## 2. A finite-sum budget

On a finite set I, let d_i,l_i>=0, put delta_ij=d_i*l_j-l_i*d_j,
and suppose

    H_ij*|delta_ij|+(K_j-K_i)*delta_ij >= 0,
    C_ij <= K_i+K_j.

The stronger sufficient condition H_ij>=|K_j-K_i| is not required.

Then

    (1/2) sum_(i,j) H_ij*|d_i*l_j-l_i*d_j|
       + 2*(sum_i d_i)*(sum_i K_i*l_i)
       - sum_(i,j) C_ij*d_i*l_j >= 0.                 (M)

Indeed the cross term is bounded by
(sum Kd)(sum l)+(sum d)(sum Kl), and the antisymmetric identity

    sum_(i,j) (K_j-K_i)*(d_i*l_j-l_i*d_j)
      = 2*((sum d)(sum Kl)-(sum Kd)(sum l))

pays the remaining difference by the absolute-value term. For two
bridges write K=(A+B)/2 and add

    q*sum_i (A_i-B_i)*d_i + 2*q*w*sum_i d_i

to (M); this addition is nonnegative if q>=0 and B_i<=A_i+2w.

The Lean file BBFM7ReflectedWedgeMetric.lean gives separate theorems
for both budgets, the antisymmetric identity, the local reciprocal
convexity, the wedge Pascal algebra and the clipping margin below.

## 3. Increasing reference profiles: both center parities

Suppose for this section that f is increasing (weakly). Include the
left edge i=-1 in I={-1,...,N-1}. Put z=(D-1)/2 and

    d_i = f_(i+1)-f_i >= 0,
    l_i = p*(f_i+f_(i+1))/2 + (z-i)*d_i >= 0,
    r(i) = D-1-i.

The reflection preserves d and negates l. For any full signed
difference indices,

    D_p(i,j) = d_i*l_j-l_i*d_j.

In particular, on the left I, D_p(i,j)>=0 for i<j by the usual nonlocal
PC implication (#71); right-side defects are the reflected copies.
A cross pair (i,r(j)) instead has defect -d_i*l_j-l_i*d_j.
Put

    H_ij = W(i,j)+W(r(i),r(j)),
    C_ij = W(i,r(j))+W(j,r(i)).

The exact same-side contribution is half the double sum of
H_ij*|d_i*l_j-l_i*d_j|, and the exact cross contribution is
-minus the double sum C_ij*d_i*l_j.

### Odd reflection D=2N+1

The single bridge difference at N is (-2*f_N,0) in (d,l)
coordinates. Set K_i=W(i,N)+W(N,r(i)).
Ordered triangles through N give C_ij<=K_i+K_j. For i<j, ordered
triangles i<j<N and N<r(j)<r(i) give K_i-K_j<=H_ij.
No reverse triangle is needed, because the defect
d_i*l_j-l_i*d_j is nonnegative for i<j. In particular the
pointwise hypothesis of (M)

    H_ij*|d_i*l_j-l_i*d_j|
       +(K_j-K_i)*(d_i*l_j-l_i*d_j) >= 0.

follows for i<j from the ordered triangle just proved; for
i>j it follows by symmetry; for i=j it is zero. This distinction is essential.

Since sum d=f_N, the bridge contribution equals
2*(sum d)*(sum Kl). Apply (M) with its weaker pointwise hypothesis.
Thus the full signed defect sum is nonnegative.

### Even reflection D=2N+2

The two central differences at N,N+1 have coordinates
(-f_N,q) and (-f_N,-q), q=(p-1)*f_N/2>=0. Let

    A_i=W(i,N)+W(N+1,r(i)),
    B_i=W(i,N+1)+W(N,r(i)),
    K_i=(A_i+B_i)/2, w=W(N,N+1).

The cross triangles through N and N+1, averaged, give
C_ij<=K_i+K_j. For i<j, K_i-K_j<=H_ij follows from the same
ordered triangles on the two sides. Ordered triangles across the
central edge give B_i<=A_i+2w.

The center-to-side contributions are exactly
f_N*sum (A_i+B_i)*l_i + q*sum (A_i-B_i)*d_i.
The remaining center-center contribution is 2*f_N*q*w.
Apply the two-bridge form of (M), again with the weaker pointwise
hypothesis. This proves nonnegativity of the full signed defect sum
for the even reflection as well.

No estimate of the individual negative cross defects is needed:
the two bridge configurations cancel them collectively.

## 4. Decreasing reference profiles

Now suppose f is decreasing on [0,N]. The leftmost difference
at -1 is positive, but cannot contact either bridge or the right
side: W(i,j)>0 requires 2*(j-i)<=L, whereas N>=p+1.
Same-side nonlocal defects are nonnegative by #71. For all other
cross pairs write a>=b>=0 and u>=v>=0 for the two left-side
decreasing adjacent pairs. Their signed cross defect is

    p*(a*u-b*v) - (j-i)*(a-b)*(u-v) >= 0,

because au-bv >= (a-b)(u-v) and j-i<=L/2<=p.
For the even reflection this includes the two central differences
as a cross pair. For the odd reflection the bridge contact has
defect

    f_N*[p*(a+b)+2*(N-i)*(b-a)].

Whenever W(i,N)>0, 2*(N-i)<=p+1, so the bracket is at least
(2p+1)*b-a>=0: the local PC inequality at b, with nonnegative
successor, gives a<=(p+1)*b. The reflected contact is the same.
This proves full signed PC for decreasing profiles at every
output index.

## 5. Clipping the central boundary

If 2D+L is even, the signed coefficient at its center is zero.
Thus clipping preserves every PC inequality whose middle
coefficient is on the positive half. Outside the clipped support
the inequalities hold trivially. If 2D+L is odd then L is odd
and L>=3, and only the last positive index k=(2D+L-1)/2
requires a new argument: the desired condition is G_(k-1)<=L*G_k.

For input index i set x=k-2i, t=L-x and q=x+1-t.
The folded contributions to G_k and G_(k-1) have weights

    B_x=choose(L,x)-choose(L,x+1),
    A_x=choose(L,x-1)-choose(L,x+2).

For ceil(L/2)<=x<=L, q>=2. Dividing by choose(L,x), the margin
L*B_x-A_x has the exact factorization

    L*q/(x+1) - x/(t+1) + t*(t-1)/((x+1)*(x+2))
       = t*q*(L+1)/((x+2)*(t+1)) >= 0.

There can be one extra column x=L+1 with A_x=1, B_x=0.
Its next input column exists (D-2i=(L+3)/2>=3) and has x=L-1,
where the margin is L*(L-1)/2>=L. The input PC inequality gives
f_i<=L*f_(i+1), so the next column pays the extra column.
Other columns x>L+1 contribute zero. This proves clipping
for either monotonicity and in fact any positive PC input
with the specified support.

The left boundary is equality G_1=L*G_0, since the reflection
is too far away to contribute there.

## 6. Moving-center comparison removes monotonicity

For an antisymmetric sequence with reflection index E, duplicate
by f(i)=g(floor(i/2)); the new reflection index is 2E+1.
One adjacent Bernoulli step increases the reflection index by
one. At every step, the positive-half clipping can be performed
before or after the step: a lower output index samples only
lower input indices or the old center (whose signed value is zero).
Thus the final clipped transform is the composition of ordinary
duplication, p Bernoulli steps, and clipping after each step.

This folded transform T is linear. It preserves both:

* a single interval of strictly positive values of a signed
  sequence (the ordinary duplication/Bernoulli results in
  BinaryRealSign, and cutting off a right tail);
* likelihood-ratio order, in cross-product form
  f_j*h_i <= f_i*h_j for i<=j (duplication and clipping are
  immediate; the adjacent Bernoulli step sums four such
  inequalities for i<j).

The new Lean module BBFM7FoldedComparison.lean gives these
properties, the exact antisymmetric clipping bridge, and a
strict-descent comparison lemma.

Use the positive reference profiles on [0,N], zero outside,

    U_s(i)=product_(j=1,...,p) (1+s*(i+j-1)), 0<=s<=1,
    V_s(i)=U_s(N-i).

U_s is increasing and V_s decreasing. The ratio of U_s is
(1+s*(i+p))/(1+s*i); it is continuous in s, and its interior
PC inequalities are equalities. The endpoint inequalities hold
because the ratios and their reflected counterparts are bounded
by L. At s=0 both families equal the flat profile.

For an arbitrary positive PC input f let r_i=f_(i+1)/f_i.
The local inequality is equivalent to

    r_i <= R(r_(i-1)),
    R(r)=((p+1)*r-1)/(r+p-1),

with R strictly increasing on the positive domain. Thus if the
ratio of f falls below or equals the ratio of any reference
profile, it remains below or equal thereafter. Equivalently the
ratio f_i/profile_i is unimodal, so every scalar comparison
f-alpha*profile has a single positive interval.
The boundary PC conditions and the same recurrence also show
that f is ratio-ordered between V_1 and U_1 (the binomial growth
bounds in both directions). These orders survive T.

By Sections 3--5 all transformed reference profiles are PC.
For an interior output index k put rho=T(f)_k/T(f)_(k-1).
The transformed reference ratios form a continuous family on
the concatenated parameter interval [-1,1], bounded by the
ratios of T(V_1),T(U_1); these bound rho. Positivity on the
entire clipped support follows directly from the step-by-step
positive-half transformation. When D is even the duplication
stage has one extra zero at its last lower index; the first
Bernoulli step fills it, and p>=1. If rho is less than the upper
endpoint, take transformed profiles with ratios strictly greater
than rho, converging to rho, using the intermediate value theorem.
For every such profile H, the output comparison T(f)/H strictly
drops at k. If it rose at k+1, a scalar threshold between the
middle ratio and the two neighboring ratios would give a positive
set with a hole, contrary to the preserved positive-interval
property. Therefore

    T(f)_(k+1)/T(f)_k <= H_(k+1)/H_k <= R(H_k/H_(k-1)).

Pass to the limit. At the upper endpoint use the preserved
ratio order with T(U_1) directly. This proves all interior PC
inequalities of T(f). At the last positive coefficient the
preserved lower ratio bound from T(V_1), which satisfies the
clipped PC inequality by Section 5 (or signed zero center),
gives the required ratio >=1/L. The first coefficient is as
in Section 5. This proves the stated generic closure.

## 7. Exact computational checks

The following independently checks the complete clipped PC statement
over small inputs. Integers are arbitrary precision; it is a finite
test, not a kernel proof.

```python
from math import comb
from itertools import product
def B(n,k): return comb(n,k) if 0<=k<=n else 0
def pc(p,a,b,c): return (p+1)*b*b-b*(a+c)-(p-1)*a*c>=0
count=0
for p in range(1,9):
    for f in product(range(1,7),repeat=4):
        z=(0,)+f+(0,)
        if not all(pc(p,*z[i:i+3]) for i in range(len(f))): continue
        for D in (2*len(f)-1,2*len(f)):
            L=p+1
            F=[sum(f[i]*(B(L,k-2*i)-B(L,k-2*(D-i)))
                   for i in range(len(f)))
               for k in range((2*D+L-1)//2+1)]
            assert min(F)>0
            z=[0]+F+[0]
            assert all(pc(p,*z[i:i+3]) for i in range(len(F)))
            count+=1
print(count)
# 3388
```

Also independently checked the signed nonlocal identity on 576 cases
(p=1..12, 12 shifted-binomial profiles each, both directions and both
center parities, N=p+2, every clipped index), and the exact metric
grouping for the increasing cases in this set, using rational
arithmetic. No counterexample in those tests.

A second exact rational stress test generated 450 arbitrary PC input
sequences by choosing each adjacent ratio between the backward endpoint
bound (N-i)/(p+N-i) and the forward extremal recurrence bound, for
p=1..30 and N>=p+1. Both reflection parities gave 900 cases and
44,904 output PC triples, all nonnegative. Reproducer:

```python
from fractions import Fraction as Q
from random import Random
from math import comb
rng=Random(20261130)
def pc(p,a,b,c): return (p+1)*b*b-b*(a+c)-(p-1)*a*c>=0
def B(n,k): return comb(n,k) if 0<=k<=n else 0
count=triples=0
for p in range(1,31):
    for trial in range(15):
        N=p+1+rng.randrange(8)
        r=Q(p+1); f=[Q(1)]
        for i in range(N):
            hi=r if i==0 else ((p+1)*r-1)/(r+p-1)
            lo=Q(N-i,p+N-i)
            assert hi>=lo
            a=Q(rng.randrange(0,17),16)
            r=lo+a*(hi-lo)
            f.append(f[-1]*r)
        z=[0]+f+[0]
        assert all(pc(p,*z[k:k+3]) for k in range(N+1))
        for D in (2*N+1,2*N+2):
            L=p+1
            G=[sum(f[i]*(B(L,k-2*i)-B(L,k-2*(D-i)))
                   for i in range(N+1))
               for k in range((2*D+L-1)//2+1)]
            assert min(G)>0
            z=[0]+G+[0]
            assert all(pc(p,*z[k:k+3]) for k in range(len(G)))
            count+=1; triples+=len(G)
print(count,triples)
# 900 44904
```

## Additional Lean candidates

* BBFM7ReflectedBridgeBudget: derives the one/two-center budget from
  the ordered triangle alone, with a unified reflected index.
* BBFM7WedgeSecant: local LC and interval positivity imply the ordered
  wedge triangle via discrete reciprocal convexity and telescoping.
* BBFM7FoldedPCComparison: the scalar approximate-profile comparison
  step, with an explicit quantitative ratio-recurrence bound. This
  avoids needing to select a convergent subsequence of profile parameters.

## Remaining Lean integration

The proof of the generic signed-closure statement above is at the
analytic level. The submitted modules isolate the exact finite-sum
and comparison mechanisms. The metric lemma already uses the ordered/pointwise hypothesis
in Sections 3--5; the stronger absolute-value distance hypothesis
is not automatic from the ordered binomial triangle. Remaining work is formal
assembly with the nonlocal defect identity from #71, instantiation
of the stride-two binomial LC row, finite-support reference-profile
construction and parameter interpolation, and the clipping inequality. Then specialize the resulting closure
to the slope recurrence and address the BBFM7 mixed-slope budget.
Neither the mixed-slope inequality nor the registered conjecture
is claimed here.

The local execution environment lacks Lean, Lake, elan and gh,
and direct git network access fails. No local kernel check is
claimed. Run `python3 scripts/check_research.py --base origin/main`
on the branch with the pinned toolchain before treating its Lean
lemmas as verified.
