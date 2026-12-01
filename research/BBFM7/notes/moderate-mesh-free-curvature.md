# Moderate source curvature without a finite mesh

Root #1; task #446. Base: audited #410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6. This is a mathematical proof candidate and new Lean implementation, not a kernel-certified result yet.

## Statement

For every integer m >= 10^12, z in [1/3,8/9] and integer k >= 1 satisfying the literal reference saddle k = refMean - 4/(1-z), the signed Fourier integral of numB(2m) is strictly positive. More generally the reference shift may be any real S in [0,36]. No external interval replay, assumed moment budgets, independent lag law, or previous-row log-concavity.

## Derivation

Write lambda = -log z, so 1/9 <= lambda <= 2. Let M=m, R=sqrt M, let a be the conditional variance of the actual Bernoulli bit list, and b its conditional mean minus k. The verified source-law identities and all-tilt estimates on #410 apply directly.

* The two-or-one root group always supplies variance >= M/3: the root Bernoulli variance is >=3/16, the merged bit has variance >=9/100 and stride 2. Thus the sum of the retained low-stride variances is >=M/3. For 0 <= theta <= 1/8, the retained-two damping bound in GoodPathDamping gives exp(-(9/20)(M/3-32)theta^2) <= exp(-M theta^2/8) (M>=576). This is deterministic, including paths with all root bits merged.
* The audited all-tilt Taylor bounds give sumE <= 327 M theta^4 and sumI <= 66 M theta^3 when lambda>=1/9 (916/189 * 81 / 6 < 66 and 3382/315 * 729 / 24 < 327).
* E[a] = V + E[varShift] <= 2M/lambda + 9/lambda^2 <= 20 M. The all-tilt L2 bound on lambda meanLoss is (11/2) log(M lambda). Since log(2M) <= 32 sqrt(M)/10^6 for M>=10^12, the L2 meanLoss bound is 1584 sqrt(M)/10^6. For 0<=S<=36 the actual b=S-meanLoss satisfies E[b^2] <= 36^2 + 1584^2 M/10^12 <= M/250000. The logarithm bound follows by writing 2M=(2*10^12)(sqrt(M)/10^6)^2, using log(2*10^12)<=32 and log x<=x-1 for x>=1.
* The Gaussian comparison uses a tangent to exp, averaged under the actual jointExpect: exp(-a theta^2/2) >= exp(-10M theta^2)(1+(20M-a)theta^2/2). Also cos(b theta)>=1-b^2 theta^2/2, and exp(-a theta^2/2)<=exp(-M theta^2/8). Hence the mixture Gaussian is >= exp(-10M theta^2) - exp(-M theta^2/8) M theta^2/500000. This uses an upper bound on the EXPECTED variance, not an upper bound on every path's variance.
* Apply actual_mixture_error with the retained-two damping above and A=R theta/500, U=327 M theta^4, T=66 M theta^3. The actual phase is bounded below by exp(-10M theta^2) minus exp(-M theta^2/8) times
  M theta^2/500000 + 327 M theta^4 + 2178 M^2 theta^6 + (66/500) M R theta^4.
  This applies on the entire continuous low arc, not just nodes. Multiplying by the actual nonnegative curvature weight 2(1-cos theta), use its lower bound (9/10)theta^2 on the positive term and its upper bound theta^2 on the adverse term.
* On the entire exterior 1/8<=theta<=pi, root unit angular cost >=1/1024 (by cos monotonicity and root variance). Every good path with root lag <=m/2 has at least m original unit bits. Thus its modulus is <=exp(-M/1024); for the remaining paths use <=1 and the actual root MGF E exp(prob(z)L0/2)<=3, with prob(z)>=1/4. More precisely the pointwise envelope is exp(-M/1024)+exp(-M/16)exp(prob(z)L0/2). Its expectation is <=4 exp(-M/1024). Absolute exterior curvature integral <=64 exp(-M/1024).

## Exact integration and margin

Normalize the curvature integral by M sqrt(M) and put s=sqrt(M) theta. The positive part dominates the integral of (27/80)s^2 from 0 to 1/4 (because exp(-10s^2)>=1-10s^2>=3/8 there): 9/5120.

The adverse terms are bounded by Gaussian moments of exp(-s^2/8) over [0,infinity). The zeroth moment is sqrt(8*pi)/2 <=3; the exact moment recurrence gives I4<=144, I6<=2880, I8<=80640. Thus the normalized error is at most
144/500000 + (327*2880+2178*80640)/M + 66*2880/(500 sqrt(M)) <= 85/100000.
The high-arc normalized error is <=64*M^2*24/(M/1024)^4 <=1/10000000, using the fourth term of the exponential series.
The normalized signed integral is therefore >=9/5120 - 85/100000 - 1/10000000 > 9/10000. Exact finite Fourier inversion and arithmetic/geometric mean for the two neighboring tilted weights, followed by detilting, prove the desired local log-concavity.

Independent rational arithmetic:
```python
from fractions import Fraction as F
M = 10**12
err = F(144,500000)+F(327*2880+2178*80640,M)+F(66*2880,500*10**6)
assert err == F(2639799,3125000000)
assert err < F(85,100000)
assert F(64*24*1024**4,M*M) < F(1,10000000)
assert F(9,5120)-F(85,100000)-F(1,10000000) > F(9,10000)
assert F(916,189)*81/6 < 66 and F(3382,315)*729/24 < 327
assert 36**2+1584**2 < M//250000
```
The rational computation checks constants only; the uniform inequalities follow from the analytic derivation, not from an exhaustive scan.

## Implementation / audit status

Four additive Lean modules: BBFM7ModerateMeshFreeLocal, BBFM7ModerateMeshFreePhase, BBFM7ModerateMeshFreeHigh, BBFM7ModerateMeshFreeIntegral. Proposed endpoint actual_moderate_lc_shift4 imports the audited #410 all-tilt moments and exact source inversion, not draft #490 or #488. No protected files touched. No intentional proof placeholders or new axioms. Local Lean/Lake/gh unavailable and direct GitHub DNS blocked, so no local mandatory check or new kernel audit has been completed. Draft pending exact-head Research verification; any elaboration or audit failures must be repaired. The explicit row cutoff is conservative and the smaller-row moderate range, other regimes and terminal assembly remain open. Keep #446 and #1 open pending verification.