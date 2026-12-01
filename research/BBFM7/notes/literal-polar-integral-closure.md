# Literal polar integral closure and sharp root MGF

Refs #1, #228, #410, #462, #467, #469, #471, #473, #476.
Claim 7307694249. Base pinned to #410 head
ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6, exact successful Research runs
46587606637 and 46608039804. The Gaussian cutoff module is byte-identical
to audited #303 head a24bdd1ad650c7ec213d134c508593c6e30f6522
(run 46559525894, blob 648f89703264634fef3ea6f6faf8c5fe4049cd7e).
No existing/protected source changed relative to that base. Do not
integrate the shared #303 module twice.

## New actual-source analytic inequality

Let v=z/(1+z)^2, b=1-vM, 0<=M<2, and M<=2(1-cos(theta)).
On the literal path, the root contributes 2(m-l_0) original unit
Bernoulli bits. Their modulus squared is at most b, and every remaining
merged/coarse factor has modulus at most one. Thus

    |charProduct| <= b^(m-l_0) = b^m (1/b)^l_0.

The verified finite excess-weight shift inequality has ratio
r=rho(z)=1-2v. Its exact finite MGF gives

    (1-r/b) E[(1/b)^l_0] <= 1-r,
    E[(1/b)^l_0] <= 2b/(2-M).

The expectation is the original jointExpect; joint_marginal identifies
its root, and joint_mono_cap applies the pointwise inequality only to
supported paths. This is not an independent geometric path model.
No exhausting depth is required until jointPhase_eq identifies the
source polynomial. Therefore

    |phase(numB(2m),z,k,theta)| <= b^m * 2b/(2-M).

For 0<=M<=1, 2b/(2-M)<=1+M<=exp(M), since
(1+M)(2-M)>=2. Also b^m<=exp(-mvM). Consequently

    |phase| <= exp(-(mv-1)M).

Use M=(9/10)theta^2 on [0,1] (verified cosine_low), and M=9/10 on
[1,pi]. This improves the earlier middle exponent mv-2 and eliminates
the separate #308/#443 dependency. For the high arc retain the exact
prefactor <=2. With z<=1/3, v>=(9/16)z and
(9/10)*(9/16)>1/2, hence |phase|<=2 exp(-N/2) where N=mz.

If N>=49 and 0<=V<=5N, sqrt(V)<=N. The absolute lattice integral
on [1,pi] is at most 24 exp(-N/2) using 2(1-cos)<=4 and pi-1<3.
Thus its V sqrt(V)-scaled value is at most 120 N^2 exp(-N/2).
The exact tangent inequality exp((N-49)/49)>=N/49 proves
N^2 exp(-N/2)<=49^2 exp(-49/2). Finally

    120*49^2*(3/8)^24 < 1/50000

and the previously proved exp(-1)<=3/8 imply the literal high payment.
This is stronger than the original 1/1000 payment, with no extra
count or phase restriction.

## Remove the integral assumptions

For the actual middle arc [1/4,1], put s=sqrt(V)*theta.
Given d*V<=(9/10)(mv-1) and 0<s0<=sqrt(V)/4, its normalized
absolute integral is <= tailMoment d s0 2. This uses exact
interval substitution and extension of a nonnegative integrand to
Ioi s0. The physical cell rate d <= (9/10)(root-1/N0)/vu
and 16*s0^2<=vl*N0 are sufficient whenever
root*z<=v, vl*N<=V<=vu*N, and N>=N0.

For the actual low comparison in normalized s, write

    phase >= exp(-s^2/2-q*s^4)
             - exp(-d*s^2)*(c2*s^2+c4*s^4+c6*s^6).

Here q=Q/V^2, c2=A/(2V), c4=JB/(6V^2),
c6=SJ^2/(72V^3) in the #462 pointwise statement. Since
theta^2-theta^4/12<=2(1-cos theta)<=theta^2 and
exp(-q*s^4)>=1-q*s^4, the normalized signed low integral is
bounded below by

    5/4 - closedTail(1/2,s0)
        - I(1/2,4)/(12V) - q I(1/2,6)
        - c2 I(d,4) - c4 I(d,6) - c6 I(d,8).

The exact main moment I(1/2,2)=sqrt(pi/2)>5/4 follows from the
verified moment recurrence and pi>3.14. Negative moments may be
extended to the positive half-line; the positive main moment loses
only its tail above s0. Each I(d,2n) is closedEven d n, recursively
computed from sqrt(pi/d)/2 and (2n+1)/(2d). The proved #303
tail_two_bound gives the sharper closedTail

    exp(-d*s0^2) * (s0/(2*d)+1/(4*d^2*s0))

rather than the previous tangent TG with two extra positive terms.

The new source_lc_of_polar_scalar combines this signed low bound
with the actual middle/high arc and invokes the verified literal
source_lc_of_joint_integral. Its guard is a scalar inequality between
closed exponential/square-root formulas, not a hypothesized Fourier
integral. The original lowComparison must still be proved on the
actual source and the scalar guard must still be transported from
the directed checker. No terminal LC claim follows until both
are discharged.

## Exact independent diagnostic

Reimplemented the Python Fraction evaluator from the pinned #462
note (e373e942a71bffeca8f4473d61c535be0d1d96e4). The original
32-cell replay returns exactly the original minimum
12598204239977/625000000000000, 32/32 margins >1/100.

The new exact replay keeps all original variance/cubic/quartic
and weighted-loss inputs unchanged and makes only these replacements:

    dh = lo((9/10)*(root.Vlo-1/n)/vu)
    TG(d,b) = hi(ex(d*b*b)*(b/(2*d)+1/(4*d*d*b)))
    tail = TG(dh,s0) + 1/50000

The same sharper TG is used in ref. All arithmetic is Fraction or
integers with the same outward rounding, grid 10^16, 32 directed
exp squares and integer sqrt as the original note. To reproduce the
following cell-count experiment, change the cell endpoint denominator
from 96 to 3*cell_count and evaluate every cell at its original
count threshold max(49,2048*l).

    cells sharp minimum margin (decimal) accepted >1/100
    8     true  -0.7912331848705171         3
    12    true  -0.3801765131629664         7
    16    true  -0.2062531253376174        10
    20    true  -0.1107515994848072        16
    24    true  -0.0505117101462166        21
    32    true   0.0211371309841047        32

Exact new 32-cell minimum 211371309841047/10000000000000000,
in cell 31. The coarser meshes fail; no coarser mesh or new
parameter coverage is claimed. This computation supports the new
scalar constants, not Lean acceptance.

## Verification boundary

Local command -v lean lake elan gh returned no tools, and
git ls-remote https://github.com/porarrirr/bbfm7-research HEAD
failed DNS resolution. The mandatory local check_research.py and
kernel/axiom audit cannot be run in this environment. The three new
Lean modules are uncompiled candidates; the imported #303 and #410
results are verified at the pinned commits. Require exact-head CI
and review before merging. Remaining: actual source pointwise
comparison (#462 factor errors), root-weighted centered square/adverse
transport (#467/#471/#473/#474), deterministic row and reserve
transport (#476 and active reserve claim), and directed scalar
soundness plus closed acceptance on the original cell data. Once
those pass, source_lc_of_polar_scalar supplies the signed integral
endpoint without an independent low-margin premise. Keep #228 and
root #1 open; other regions and finite replay remain separate.
