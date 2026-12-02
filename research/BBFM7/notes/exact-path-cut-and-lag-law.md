# Arbitrary-depth source path cuts and normalized conditional lag law

Root #1; task #174. Base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Related #105, #86, #158, #160, #162, #165, #168, #170, #173.
New source-level Lean candidates, not a terminal proof. The one-level
tail/block identity is the existing #105 proof (included locally to
avoid a dependency on its unmerged branch); novelty is the arbitrary
depth expansion, actual finite tilted path normalizer, and connection
to the exact two-deleted-bit recurrence.

## 1. The exact common dependency of the analytic candidates

Use P_m = numB(2m), Q(m,a) = prefixNumerator m a for 0<=a<=m,
U=1+X, Y=1+X^2. The protected source recurrence and the two-level
factorization from #105 give the identity

    Q(m,a) = sum_(j=0..a) U^(2j) Y^(m-j) Q(floor(m/2),floor(j/2))(X^2).

Define E_d recursively by this identity, leaving Q at the leaf.
An induction on d proves E_d=Q for every d,m,a. More generally use
the leaf 1 and the same recurrence: for m<2^d the result equals
Q(m,a), since after d halvings the ambient parameter vanishes.
This gives exactly the nested path choices and the suffix polynomial
used in #160 and #162. At a particular cut depth s, the remaining
polynomial is Q(floor(m/2^s),floor(j_last/2))(X^(2^s)).
The nested representation requires no enumeration of the unbounded
original rows and no earlier-row LC or PC.

In the top-level sum for P_m, the j=0 term is Q(m,0).
For j>=1 remove exactly two U factors, giving the explicit positive sum

    C_m = sum_(j=1..m) U^(2j-2) Y^(m-j)
                           Q(floor(m/2),floor(j/2))(X^2).

The same arbitrary-depth expansion applies to every Q inside this sum.
The identities source_core_cut and full_core_cut give
P_m=Q(m,0)+U^2 C_m. Moreover core_cut_zero and core_cut_step show
that C_m obeys precisely the recursion of PositiveCore.core in #86.
Thus no identification of a signed quotient with a positive mixture
needs to be postulated. After #86 integration, equality with its core
is an induction using the identical zero and successor equations.

## 2. Actual tilted weights and conditional tails

For real z>=0 set rho(z)=(1+z^2)/(1+z)^2. With d levels and leaf 1,
define

    R_0(m,z)=1, R_(d+1)(m,z)=(1+z)^(2m) R_d(floor(m/2),z^2),
    Z_0(m,a,z)=1,
    Z_(d+1)(m,a,z)=sum_(j=0..a) rho(z)^(m-j) Z_d(floor(m/2),floor(j/2),z^2).

The identity U(z)^(2j)Y(z)^(m-j)=U(z)^(2m)rho(z)^(m-j)
is exact. Consequently the full prefix evaluated at z equals
R_d(m,z) Z_d(m,a,z), for m<2^d and a<=m. This connects the
real-tilted lag law to the literal protected polynomial rather than
an assumed surrogate distribution. With q=1,2 at the top level,
the removed unit factors multiply every retained path weight by
the common factor (1+z)^(-q), which cancels in normalization.

For any a+h<=m the shift j -> j+h maps the terms of Z_(d+1)(m,a,z)
injectively into Z_(d+1)(m,a+h,z). The exponent decreases by h and
the remaining prefix weight increases by monotonicity. Therefore

    Z_(d+1)(m,a,z) <= rho(z)^h Z_(d+1)(m,a+h,z).

Strict positivity of the normalizer gives the normalized tail
bound; cancel R_(d+1) to obtain the actual protected prefix
evaluation ratio in actual_prefix_tail. This is precisely the
conditional geometric excess comparison needed by #162's moment
bounds under the real tilt; it is not yet the corresponding
complex-modulus-reweighted tail bound of #160.

## 3. Independent exact diagnostics

Executed an independent Python implementation of the protected
shift-only recurrence, nested cuts, core recurrence, exact rational
evaluation and lag weights. Output:

    PASS cut identities, core identities, mass identities, tail inequalities: [1893, 136, 1386, 10626]

These are diagnostics, not the proof of the unbounded statements.
Reproduce using:

```python
from functools import lru_cache
from fractions import Fraction as F
from math import comb

def add(a,b):
    return tuple((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b))))
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): c[i+j]+=x*y
    return tuple(c)
def dilate(a):
    return tuple(a[i//2] if i%2==0 else 0 for i in range(2*len(a)-1))
@lru_cache(None)
def binom(n): return tuple(comb(n,i) for i in range(n+1))
@lru_cache(None)
def jump(m): return dilate((1,)*(2*(m&-m)))
@lru_cache(None)
def source(m):
    if m==0:return (1,)
    return add(mul(jump(m),source(m-1)),
               mul(binom(2*m),dilate(source(m//2))))
@lru_cache(None)
def prefix(m,a):
    if m==a:return source(a)
    return mul(jump(m),prefix(m-1,a))
@lru_cache(None)
def cut(d,m,a,full=False):
    if d==0:return (1,) if full else prefix(m,a)
    p=(0,)
    for j in range(a+1):
        p=add(p,mul(mul(binom(2*j),dilate(binom(m-j))),
                    dilate(cut(d-1,m//2,j//2,full))))
    return p
@lru_cache(None)
def core(m):
    if m==0:return (0,)
    if m==1:return (1,)
    return add(mul(jump(m),core(m-1)),
               mul(binom(2*m-2),dilate(source(m//2))))
def ccut(d,m,full):
    p=(0,)
    for j in range(m):
        p=add(p,mul(mul(binom(2*j),dilate(binom(m-j-1))),
                    dilate(cut(d,m//2,(j+1)//2,full))))
    return p
@lru_cache(None)
def rho(z): return (1+z*z)/(1+z)**2
@lru_cache(None)
def lag(d,m,a,z):
    if not d:return F(1)
    return sum(rho(z)**(m-j)*lag(d-1,m//2,j//2,z*z)
               for j in range(a+1))
@lru_cache(None)
def ref(d,m,z):
    if not d:return F(1)
    return (1+z)**(2*m)*ref(d-1,m//2,z*z)
def ev(p,z):
    y=F(0)
    for x in p[::-1]:y=y*z+x
    return y
counts=[0]*4
for m in range(21):
    depth=m.bit_length()
    for a in range(m+1):
        for d in range(depth+2):
            assert cut(d,m,a)==prefix(m,a)
            counts[0]+=1
            if m<2**d:
                assert cut(d,m,a,True)==prefix(m,a)
                counts[0]+=1
        for z in [F(0),F(1,4),F(1,2),F(3,4),F(1),F(2)]:
            assert ev(prefix(m,a),z)==ref(depth,m,z)*lag(depth,m,a,z)
            counts[2]+=1
            for h in range(m-a+1):
                assert lag(depth+1,m,a,z)<=rho(z)**h*lag(depth+1,m,a+h,z)
                counts[3]+=1
    for d in range(depth+1):
        assert ccut(d,m,False)==core(m)
        counts[1]+=1
        if m<2**(d+1):
            assert ccut(d,m,True)==core(m)
            counts[1]+=1
print('PASS cut identities, core identities, mass identities, tail inequalities:',counts)
```

## 4. Independent audit and remaining obligations

Reviewed #162 head c7a346bbd7b284d83f864ba81e6546bd1a46ab24:
the index identity j=floor((k+1-r)/W)-1 has exact offset
1/2-(u+1/2)/W, u=(k+1-r) mod W, from the centered argument;
the absolute error is <=1/2. The three-mask identity is exact.
The lag weights and coarse suffix are now given an independent
source-level proof candidate. The geometric conditional domination
does not assert independence of the actual lags. The moment
transport still requires a Lean finite-law construction, exact
mask-label decomposition and bad-event budget; the envelope
certificate needs a kernel-checked checker and actual accepted
certificate data. The four sections of #160/#158/#162 cannot be
called a complete checked proof. I did not independently rerun
the billions of #162 envelope constructions or the large original-row scan.

Latest parallel work includes #170/#173 for count absorption,
#168 and #171 for the finite bridge, and #165 for stronger suffix
translations. Do not duplicate those deliverables. Next priority
for this branch: check these source-path modules with the pinned
toolchain, connect the actual core by its recurrence, and formalize
the finite-law moment and mask extraction used by #162.

Local lean/lake/elan/gh are absent and git ls-remote failed DNS;
board operations used connector equivalents. Local
python3 scripts/check_research.py --base origin/main cannot be
executed. The Lean files are candidates until CI confirms them.
Only new contribution and research note files were added; no
protected source, existing module, verification code or endpoint
changed. Keep #174 and #1 open.


## Concurrent work and the coefficient transport step

PR #176 appeared during this work and independently handles the complete
leaf-1 path expansion, core, real tilted tails, and goes further into the
conditional moments and multiscale comparison. Prefer its audited results
for overlapping obligations; this branch is not a claim of additional
coverage from repeating them. The arbitrary-depth cut with a nonconstant
literal prefix leaf and explicit reference-mass factorization provide
direct interfaces to #162's coarse/fine conditional construction.

The additional file `BBFM7ExactUniformCoefficient.lean` implements the
residue-selection step of #162. For every positive width W, integer
polynomial P and nonnegative n, the coefficient of
P(X^W) U_W(X) at n is exactly P[floor(n/W)], where U_W has coefficients
one at 0,...,W-1. In the convolution sum only j=n mod W can contribute:
if j<=n and W divides n-j, the unique representative in [0,W) is
j=n mod W. This proves the exact coefficient equality even outside
the support. Applying it to (1-X)^2 P and the three-mask polynomial
identity gives the exact shifted second-difference formula, with
zero extension when n<r. This is the coefficient-level identity used
in the central argument, not a new analytic route.

An independent integer-arithmetic diagnostic enumerated W=1,...,16,
all length-four coefficient vectors in {0,1,2}^4, n=0,...,6W+3,
and shifts r in {0,1,W,2W}: 427680 exact equality checks passed.
The diagnostic tests the quotient formula, second difference, and
shifted zero extension. It is not a substitute for the Lean check.

No end-to-end moment bound, rational central envelope, outer Fourier
interval certificate, finite scan proof, or terminal theorem is claimed.

At the final recheck PR #180 also appeared with literal dyadic paths and arbitrary-factor complex-modulus normalization, and PR #179 with source-linked finite replay soundness (the actual Boolean certificate evaluation remains unproved). The unique focus of this draft is the exact quotient and shifted coefficient transport for #162; review the path files only as an independent cross-check or a source of the nonconstant leaf cut and reference-mass interfaces. Do not count or merge overlapping modules just to increase the theorem count.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3245 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
