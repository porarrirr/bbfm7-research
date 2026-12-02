# Tunable signed-phase moment majorants

Refs #1, #202, #211, #160, #273/#277, #280/#286.
Status: mathematical inequality, new Lean candidate, and independent exact
integer interval diagnostics. Not a terminal proof or kernel-verified
certificate. Parent #211 ab84dd3e1e67ee3ac11c6a7521c11f0ae167926c
passed Research run 46549077306.

## 1. Replace the midpoint/radius payment

The literal phase in the direct Fourier proof is h-Y, with h in [l,u]
(possibly dependent on the actual path), Y>=0 and an adaptive upper
reference for Y. Set A=max(l^2,u^2). For 0<=y<=z, l<=h<=u,

    (h-y)^2 <= E(z) = max(A,(z-l)^2).

Indeed h-y belongs to [l-z,u]; if nonnegative its square is at most u^2,
and if negative its absolute value is at most z-l. The function E is
nondecreasing on z>=0 (the constant A dominates the decreasing part),
and its extension E(max(0,z)) is globally nondecreasing. This is
exactly max(u^2,signedPay l z) in the verified #211 framework. It
does not assume that h is constant across paths or independent of Y.

If l<=0, E(z)<=A-l^2+(z-l)^2. If l>=0, E(z)<=A+z^2.
When l>0, every 0<t<2l admits the following tunable majorant:

    D=t(2l-t)>0,
    C D >= l^2  =>  E(z)<= A+C(z-t)^2.

Proof by completing the square:

    l^2(z-t)^2 - D*z(z-2l) = ((l-t)z+l*t)^2 >= 0.

Multiplication of C D>=l^2 by the nonnegative square, followed by
division by D>0, proves z(z-2l)<=C(z-t)^2, and hence the stated
envelope. The condition on C is a single rational comparison. The
choice t=l and C=1 gives the previous endpoint-square bound; therefore
taking a minimum of valid candidates cannot make it worse.

Use t=i*l/8 and C=64/(i*(16-i)) for i=1,...,15, plus the
zero-shift bound. Each t is an exact rational multiple, with no
transcendental operation or optimization premise. Selecting among
these gives the reference phase-square upper bound

    A + min_i C_i (variance+(mean-t_i)^2)

(with the zero and nonpositive branches above). The exact mean and
variance of the independent dominating reference, not of the
actual dependent lags, are those in #211. The new Lean module
BBFM7SharpSignedMoment uses the literal actual_lag_compare,
actualLagPay_weights_le, refLagPay_payoff_le and refLagPay_square,
with a proved scale identity. The endpoints intervalPay_dominates,
grid_majorant, actual_interval_quad, modulus_interval_grid are the
new proof candidates. The pointwise lemma applies to varying h;
the path expectation still needs to be connected to the full
signed Fourier expression. If the retained lag is dominated by
Z+R with omitted contribution R>=0, clip Y at Z and add only
||R||_2 by Minkowski. There is no separate interval radius cost
for this majorant. Minimize also with the old certificates.

## 2. Independent 80-bit fixed-point replay

Reimplemented #277's outward 2^-80 interval arithmetic in JavaScript
BigInt (floor and ceiling directed division, integer square root,
exp/log/trig/atan series and their analytic remainder bounds).
Used the actual #286 source-only changes: q=0, minM=2048, relative
level indices i>=10 known present, the beta multiplier at 2048,
and the same tail pad. Tested the u interval [64/128,65/128] and
five N intervals from the necessary 1536-cell mesh. Each parameter
box uses all 320 beta intervals. For every one of the 1600 frequency
cells, the retained old/new minimum is no worse than the old bound.
72 improve strictly; all five full exact squared acceptance checks
pass both before and after the change.

Raw curvature lower numerators, and density upper numerators,
all on denominator 2^80:

| u index | N endpoints | old c | new c | density d | improved beta cells |
|---:|---|---:|---:|---:|---:|
| 0 | 128,136 | 46186749950332363306 | 49847232694289366913 | 144183590860333161912969 | 18 |
| 0 | 182,193 | 54381556078541396544 | 56407710152722473511 | 121691803202945087244252 | 13 |
| 0 | 259,275 | 46703702842828273582 | 47685704849172875403 | 102664761197606642312760 | 13 |
| 0 | 370,384 | 38307898213001855126 | 38721173311438539683 | 86640184383939422176194 | 14 |
| 0 | 488,512 | 28680922118263331695 | 28863273081313076806 | 76044764463412231629327 | 14 |

Scaled curvature lower bounds (display only):
0.0553264372163 -> 0.0597112763516;
0.110448305989 -> 0.114563401277;
0.161027966063 -> 0.164413774385;
0.225523216912 -> 0.227956217260;
0.255754444770 -> 0.257380510665.
Exact acceptance compares c>0, c^2*Nlo^3*200^2>9*Q^2,
d>=0 and d^2*Nhi<4*Q^2. No floating point controls acceptance.
The grid, integer capacities and loop counters are exactly
representable small integers. These are external computations
on selected continuous cells, not sampled m rows. Do not infer
that the remaining 1531 boxes have been checked in this run.

## 3. Reproduce using #277 integer interval implementation

Start from the Python code block in
research/BBFM7/notes/necessary-phase-mesh-replay.md at
937bd7edf19b5e2046b6f8aa68ffc4983d0e4698. Change both occurrences
of C(8192) to C(2048), change the lower count guard in verify to
i>=10 or t.l>=lam.h, enumerating zip(levels,ds) with i, and remove
the deleted-unit terms +(beta*H(lam)).sq() in aU and -beta*H(lam)
in hlo (direct source q=0). All other pointwise and tail bounds
stay as in #277/#286. Insert:

```python
def sharp(hlo,hhi,mu,var):
    A=I(max(hlo.sq().h,hhi.sq().h))
    if hlo.l<=0:
        return H(A+var+(mu-hlo).sq()-hlo.sq())
    best=H(A+var+mu.sq())
    for i in range(1,16):
        t=hlo*C(i,8); c=C(64,i*(16-i))
        candidate=H(A+c*(var+(mu-t).sq()))
        if candidate.h<best.h: best=candidate
    return best
```

At each cut after pred, rms and rms2 are calculated, compute
newRMS=(sharp(hlo,hhi,mu,var).pos().sqrt()+pred).h.
Replace min(rms.h,rms2.h) by min(rms.h,rms2.h,newRMS).
Retain the old replay separately for comparison. Run check(0,128,136),
check(0,182,193), check(0,259,275), check(0,370,384),
check(0,488,512). Evaluation order differences in the separate
BigInt replay can change the lowest bits of outward endpoints.
No claim that this Python patch itself was executed.

The new majorant improves slack; it has not lowered the global
row cutoff or the number of required accepted parameter cells.
The direct-source outer/edge connections below 8192 still need
independent work, as do the complete kernel-level actual Fourier
certificate and finite bridge.

## 4. Verification boundary

Local pinned Lean/Lake/gh unavailable; Git DNS failed. The required
local check_research.py could not run; connector equivalents used.
Only new module/note relative to #211. No protected file changes
or added axiom or native proof shortcut. Draft pending CI; keep
#202 and #1 open.
