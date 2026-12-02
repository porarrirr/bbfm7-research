# Literal rational-table to signed low-arc integral transport

Refs #1, #314, #410, #418, #420, #421, #422, #423, #424.
Research claim 7303502968. This is a partial proof attempt, not a
completed unconditional proof of RevisedConjecture7.

The parent is the verified #410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6.
The DirectedExp and DirectedScalarReplay modules are copied byte-for-byte
from the #422 candidate. The expensive 512-cell replay modules are not
imported in this branch, so analytic transport can be checked independently.
The four Literal modules are new. Their elaboration and kernel checking
remain pending: the local environment has no lean/lake/gh executables and
cannot resolve github.com for git access.

## Row and dyadic transport

For the actual logistic law, write p(t)=1/(1+exp(t)), v(t)=p(t)(1-p(t)).
The directed table bounds p and v at t and 2t, the mean-loss coefficient,
the excess ratio, positive variance shift, and the exact signed costs.
For c3=v(1-2p), use p>=v and monotonicity of v(1-2v) on [0,1/4].
For c4=max(v(1-3v),3v^2), clamp 1/6 to the certified variance interval
and also use c4<=v. These are the quantities in the literal row formula,
not new abstract parameters.

For N=m*lambda >=128 and 0<lambda<=1/8, choose p as the least natural
with u=lambda*2^p>1/2. Then p>=3, u<=1 and p+6 is present in the
actual finite product. A middle level i corresponds to row j=i+12-p
in 0,...,18. For fine levels the upper sums use
t/2, 2t^2, 4t^3. For coarse levels t>=64, use
2t exp(-t), 8t^2 exp(-t), 16t^3 exp(-t).
For q<=3, the first coarse term is bounded by 64^q (3/8)^64
and successive terms decrease by at least a factor 1/2.
The fine dyadic sum is bounded by c*(1/4096)^q/(2^q-1).

Independent exact Fraction arithmetic checked the three pads:
V fine <=1/8192 and coarse <1e-8;
B3 fine <=1/25165824 and fine+coarse <1e-6;
B4 fine <=1/120259084288 and fine+coarse <1e-6.
This checks the scalar padding arithmetic, not Lean elaboration or the
entire 512-cell table.

Using M_i*t_i<=N and the actual original/merged Bernoulli factor
multiplicities yields lambda^3 * bitSum(cubic)<=N*B3table,
lambda^4 * bitSum(fourth)<=N*B4table, lambda^2*V<=N*VupperTable.
For the lower variance, the ten guaranteed present levels j=9,...,18
and M_i*t_i>=N-t_i yield N*VlowerTable<=lambda^2*V. These comparisons
are expressed in the actual source definitions and literal rational
table functions.

## Signed low-arc integral

Let s=theta*sqrt(V), X=max(0, lambda*meanLoss-4), and R be the actual
retained-2 signed-factor product. On 0<=theta<=9lambda/32, the pathwise
signed error is bounded by
R*(B4*s^4/(24*C*vl^2) + B3^2*s^6/(72*C*vl^3)
    + X*B3*s^4/(6*C*vl^2)),
where 0<C<=N and the table lower variance vl is positive.
For finite count bands C=N0. For the unbounded count band C=N,
the mixed coefficient can be rewritten using X/sqrt(N) and
1/sqrt(N)<=1/sqrt(N0); the integrated unbounded variant is still to do.

Multiplying by V*2*(1-cos(theta))<=s^2, taking the actual finite
joint expectation, and changing variables gives the finite-band
literal_low_arc_integral_payment candidate:
V^(3/2)*integral_low 2*(1-cos(theta))*E[signedPathErrorS] <=
 B4/(24*N0*vl^2)*integral_0^S s^6 E[R] ds
 + B3^2/(72*N0*vl^3)*integral_0^S s^8 E[R] ds
 + B3/(6*N0*vl^2)*integral_0^S s^6 E[X*R] ds,
S=(9lambda/32)*sqrt(V).
The joint law here is the actual conditioned lag law, with no
independence substitution. Positivity of vl is connected to the literal
margin guard. The uniform 128-cell pivot cover is also provided.

## Still open

The three retained moment integrals need the certified fixed-slab
angular decay and mixed-deficit envelopes (not merely a restatement
as hypotheses). The unbounded count integral variant, main Gaussian
lower bound and lattice/tail corrections, and mid/high frequency
payments must be assembled into hlow_margin. Relevant concurrent
attempts #418, #420, #421, #423, #424 are not assumed verified.
No full signed-integral positivity or log-concavity theorem is claimed.
No sorry/admit/native_decide or new axioms are intentionally used.
CI and source-level proof review are required.
