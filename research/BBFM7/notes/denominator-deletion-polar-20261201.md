# Denominator deletion removes the stochastic polar merge-loss payment

Root #1, task #446. Claim 7309008649. Base: exact Research-successful
#410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 (46587606637, 46608039804).
This is a new proof-obligation elimination, not a threshold adjustment or
a new interval checker. It is independent of the unverified #478 Lean
modules. The latter are used only to compare the mathematical ledger.

## Exact mathematics

Write M_i=floor(m/2^i), L_i=actual lag, J_i=M_i-L_i and
e_i=M_i-2M_(i+1) in {0,1}. The literal conditional recursion enforces
J_(i+1)<=floor(J_i/2). Hence L_i<=2 L_(i+1)+e_i. At the last stride,
M_(d-1)<=1 since m<2^d, so L_(d-1)<=e_(d-1).
For t=z exp(i theta), set

    A_i=|(1+t^(2^i))/(1+z^(2^i))| in [0,1],
    R=prod_(i<d) A_i^(2 M_i),
    P_L=prod_(i<d) A_i^(2(M_i-L_i)) A_(i+1)^L_i.

These are exactly the unmerged reference modulus and actual normalized
complex path modulus of the verified charProduct, not auxiliary
independent probability laws. Regrouping the factors at stride i>=1
gives actual exponent 2(M_i-L_i)+L_(i-1)<=2 M_i+e_(i-1).
At stride zero it is <=2m, and the terminal exponent is <=e_(d-1).
Thus the FULL denominator (including the original integer binary digits)
is a subproduct lower bound:

    R prod_(i=1)^d A_i^e_(i-1) <= P_L.

Every A_i<=1, so R prod_(i=1)^d A_i<=P_L. Crucially the extra product
starts at stride 2, not stride 1. Using the finite binary product identity,

    prod_(i=1)^d A_i
      = (1-z^2)/(1-z^(2^(d+1))) *
        |1-t^(2^(d+1))|/|1-t^2|
      >= (1-z^2)/|1-t^2|.

Equivalently the exact finite inductive potential is
|1-t^2| prod_(i=1)^d A_i >= 1-z^2, with a direct reverse-triangle base.
No tail or omitted-level argument, no independent-lag approximation,
no first or second lag moment, no parameter cell, and no upper m cutoff.

Since |1-t^2|^2=(1-z^2)^2+2 z^2(1-cos(2 theta)), we obtain

    P_L >= R (1-C(z) theta^2),
    C(z)=2 z^2/(1-z^2)^2,

using 1-cos(2 theta)<=2 theta^2 and the reciprocal-square-root tangent.
The statement holds for every real theta and 0<=z<1, every exhausting
depth, every m, and every supported literal path. When the RHS is
negative the inequality remains valid. This is substantially simpler
than #478's pathwise exp(-mergePathLoss) and average merge-cost transport.

## Signed source payoff

For k, S and theta with cos(S theta)>=0, write Z_L for the exact rotated
path complex product, and define the exact adverse real-part loss

    F_L = max(0, P_L cos(S theta) - Re Z_L).

Then directly under the original jointExpect and exact source identity,

    phase(numB(2m),z,k,theta)
      >= R (1-C(z) theta^2) cos(S theta) - E F_L.

There is no stochastic modulus-loss expectation. The existing signed
polar cosine bound of #478 implies F_L <= P_L min(2,pathPayment);
its phase and damping estimates are unchanged. Combining the reference
Gaussian lower bound and cos(S theta)>=0 with the new tangent is
valid even if 1-C theta^2 is negative: if the tangent is negative,
use positivity of P_L cos(S theta); otherwise multiply nonnegative
lower bounds. More generally if R>=G*(1-Q) with Q>=0 and cos>=0,
then P_L cos >= G*(1-Q-C theta^2-(S theta)^2/2) by splitting
on signs or by the product of three nonnegative clipped deficits.
This replaces precisely E[mergePathLoss] in #478's reference main term
by C(z)*theta^2. No analytic change is required to the adverse phase term.

## Exact scalar comparison on the complete #478 moderate domain

The original 115-cell ledger is in signed-reference-polar-replay.md at
087e74dd050ef3f9f7e23ef6df5245fff3d44b61. Its published minimum
external exact scalar margin is 1263150111535398489/10^20.
It is not kernel verified. Replace ONLY the original E (normalized
merge cost per m) by

    Enew = up(2*hi^2 / (2048*(1-hi^2)^2)).

This is uniform for all m>=2048 and every z in the cell, since C(z)
increases on [0,1). The reference normalized payment increases by
at most (Enew-Eold)_+ I(1/2,4)/vl. Use I(1/2,4)=3 sqrt(pi/2)<4.
Exact independent rational comparison of all 115 original cells:
all 115 give a larger Enew than Eold (a deliberate trade of margin
for a complete stochastic-premise elimination). Maximum possible
margin decrease is

    2819410087371135432/1022987878458359221337 < 7/2500

(about 0.002756054; worst cell endpoints 3992,3996 in the original
4096-grid coordinate). With the published original minimum and
the original directed rounding, this leaves >9/1000 in every
cell. The full original carry/moment and curvature ledger was NOT
independently rerun here; the comparison is conditional on its
published exact margin. It is not a proved Lean integral positivity
statement. On #493's stronger ledger the same replacement has
still more room, but that alternate replay was not checked here.

Reproduce using the original #478 script definitions rows, dn, up, I,
CELLS and F. The following checks use only exact Fraction comparisons,
not any trigonometric sample, and do not execute the expensive carry DP.

~~~python
from fractions import Fraction as F
M=2048
worst=F(0);larger=0
for l,u,h,ai,b in CELLS:
    lo=F(1,3)+F(5*l,9*4096)
    hi=F(1,3)+F(5*u,9*4096)
    a=F(ai,256);rs=rows(lo,hi)
    vl=dn(sum(2*w*v*(1-F(w,M))
        for w,p,P,q,R,v,V,u,U,B,rl,rh,pu in rs))
    E=F(1,10**12)
    for w,p,P,q,R,v,V,u,U,B,rl,rh,pu in rs:
        D2=1-U*min(4,(2*w*a)**2)
        assert D2>0
        E+=up(w*w*max(0,2*U-v)*
            (F(1,w) if p==0 else min(F(1,w),F(3,2)/(p*M)))/D2)
    En=up(2*hi**2/(M*(1-hi**2)**2))
    larger+=En>E
    worst=max(worst,4*max(F(0),En-E)/vl)
assert len(CELLS)==115 and larger==115
assert worst==F(2819410087371135432,1022987878458359221337)
assert worst<F(7,2500)
assert F(1263150111535398489,10**20)-worst-F(2,10**20)>F(9,1000)
print(len(CELLS),worst)
~~~

## Verification and remaining work

BBFM7DenominatorDeletion.lean implements the actual conditional support
predicate, exact stronger joint monotonicity, the incoming-factor
induction, and the exact digit-product lower bound.
BBFM7DenominatorPolar.lean implements the complex norm transport,
finite geometric-pole telescope, global pole tangent and literal
source endpoint actual_source_no_merge_loss with the exact signed
phase payoff. All new Lean declarations are proof candidates.
Local Lean/Lake/gh absent and direct git DNS failed; mandatory
scripts/check_research.py --base origin/main and new kernel/axiom
audit were not run. Require successful exact-head Research CI and
review. No prior or protected source is edited. Next: connect
phaseLoss to the existing signed phase-cost proof, replace the E term
in the original moderate directed scalar semantics, then prove the
integrated literal LC endpoint. Do not close #446 or #1.
