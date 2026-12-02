# Direct modulus-reweighted phase bound (small tilt, effective count 48–512)

Status: new mathematical argument with an external directed-rounding interval certificate; **not a Lean proof**, not a terminal result, not a claim that any pending PR is verified. Depends on the actual positive path representation in #105 and the core identity in #86. No LC/PC/mixed-slope hypothesis on smaller rows. The original target is unchanged.

## Statement

For m >= 524288, lambda > 0, N = m lambda in [48,512], put
w_i=2^i, m_i=floor(m/w_i), t_i=lambda w_i,
p(t)=exp(-t)/(1+exp(-t)), v(t)=p(t)(1-p(t)),
mu=sum_i 2m_i w_i p(t_i). At any integer k=mu-3/lambda,
for F=P_m, (1+X)C_m, or C_m, the normalized Turan margin is at least
1/(10 m^2). Here P_m=numB(2m), and P_m=T_m+(1+X)^2 C_m is the
positive-core identity of #86. In particular the argument concerns the
actual coefficient sequence, not a continuous approximation.

The new step is to tilt the path law *again*, by the modulus of its
exact complex Bernoulli product. This preserves the antitone-completion
structure. It permits direct control of the phase variance under the
correct law, instead of paying an independent Gaussian replacement
error. The resulting interval certificate covers 9,088 continuous
(u,N) cells with lower scaled curvature > 0.0420229764603 (rounded
display; certified conservative cutoff 0.015) and upper scaled density
< 1.399 (conservative bound 2).

## 1. Actual path law and exact modulus reweighting

Iterating the two-level identity of #105 gives paths
0<=j_0<=m, 0<=j_{i+1}<=floor(j_i/2), l_i=m_i-j_i.
The path polynomial is the product over i of
(1+X^(w_i))^(2m_i-2l_i) (1+X^(2w_i))^l_i.
For q=0 use all paths; for q=1,2 discard the unique j_0=0 path
and delete q unit factors. This gives respectively P_m, (1+X)C_m,
C_m. The deletion factor is common to all retained paths.

Under z=exp(-lambda), path weights are proportional to
prod_i r_i^l_i with r_i=1-2v(t_i).
For a prefix, the completion sum is antitone in the next lag:
larger lag shrinks the next permitted cutoff. Consequently the
conditional excess above the least possible lag has tail <= r_i^h
when r_i<1 (shift the tail sum by h and compare term by term).
The lag satisfies l_i <= (l_(i-1)+1)/2+excess, and always l_i<=m_i.
The q>=1 top cap does not change the tail comparison.

Write theta=lambda beta, x_i=beta t_i, f(t,x)=1-p(t)+p(t) exp(ix).
Its real part is strictly positive. Let g(t,x)=arg f(t,x),
alpha(t,x)=p(t)x-g(t,x), and b(t,x)=2g(t,x)-g(2t,2x).
Put
L1=log(1-4v(t)sin^2(x/2)),
L2=(1/2)log(1-4v(2t)sin^2(x)).
The exact centered characteristic function at k is E[A exp(i phi)],
where
log A=sum_i (m_i L1_i+l_i(L2_i-L1_i))-q L1_unit/2,
phi=3 beta-sum_i 2m_i alpha_i-sum_i l_i b_i-q g(lambda,lambda beta).

Under Q_beta, the law with probability proportional to A times the
real-tilted probability, path weights are proportional to prod_i R_i^l_i,
where R_i=r_i exp(L2_i-L1_i). The same completion comparison therefore
holds for Q_beta with R_i in place of r_i. When R_i>=1 use the
deterministic cap. Crucially the phase moment is now taken with respect
to Q_beta, not the original real tilt. From cos s>=1-s^2/2,
Re psi >= E[A] max(-1,1-E_Q[phi^2]/2).
If the latter factor is positive use a lower bound for E[A]; otherwise
use an upper bound. This also gives the trivial lower bound -E[A].

## 2. Interval primitives and fine/high tails

The explicit certificate uses u=lambda w_* in [1/2,1], where w_*
is the largest dyadic <=1/lambda. Included relative levels j=-12..6
have t=u 2^j. For j>=-9, t>=1/1024>=lambda, so every such level
with positive floor(N/t) exists; for smaller j use zero as the lower
count, and floor(N/t) upper endpoints for upper counts (including
fictitious levels only in upper bounds). lambda<=N/524288.

The phase functions are evaluated directly:
g=atan(exp(-t)sin(x)/(1+exp(-t)cos(x))).
The derivative of alpha with respect to x is
v(t)(1-2p(t))(1-cos x)/(1-2v(t)(1-cos x)), nonnegative.
For x<=1/2, integration gives the lower bound
v(1-2p)(x^3/6-x^5/120), and upper
v(1-2p)x^3/(6(1-v x^2)).
For x<=1.5 and positive denominator, b is also exactly atan of
2z(1-z^2)sin x /
(1+z^4+2z^2 cos(2x)+2z(1+z^2)cos x), z=exp(-t).
There is no branch ambiguity: g lies in (-pi/2,pi/2), and on
0<=x<=1.5, 0<=2g(t,x)<1.5, 0<=g(2t,2x)<pi/2;
the positive denominator and nonnegative imaginary part place the
argument in the first quadrant. Otherwise use the difference of g's.

For beta<=8, omitted fine levels have t<=1/8192, x<=1/1024.
Both group logs >= -x^2, alpha <= x^3/6, and
0<=b<=2 beta t^2: in the preceding formula use
1-z^2<=2t, sin x<=x, denominator >=2 (indeed near 8).
Sum t<=1/4096 and sum t^2<=1/4096^2, m_i<=N/t.
Thus omitted fine log-modulus loss <=N beta^2/4096;
the sum of 2m_i alpha_i <= N beta^3/4096^2.
The original and modulus-reweighted ratios on fine levels are <=0.51
(use v near 1/4 and M1>=1-x^2/4); geometric tail domination and
Minkowski in the lag recurrence give E_real l<=4 and ||l||_(Q,2)<=5.
For the latter, ||excess||_2 <= sqrt(.51*1.51/.49^2)<2, so
the recurrence maps 5 to at most 5. Consequently omitted fine
positive-b contribution has L2 norm <=10 beta/4096^2.

The first omitted high t is >=64, and successive t double.
Use |g(t,x)|<=2exp(-t), |alpha|<=exp(-t)(x+2),
|b|<=6exp(-t), |L1|,|L2|<=8exp(-t), and m_i<=512/t:
each of the combined omitted high amplitude, alpha, and signed
b sums is bounded by 1e-12 (geometric tail). Unit deletion contributes
phase in [0,lambda beta], and inverse modulus <=exp((lambda beta)^2)
on beta<=8.

## 3. Amplitude and signed phase bounds

Upper-bound E[A] deterministically with the sum of each group
max(L1,L2) times its lower count, plus the deletion correction.
Lower-bound it by the maximum of:
(a) deterministic sum of group min(L1,L2) times upper counts;
(b) Jensen, exp(E[log A]), with baseline sum upper count * L1_lower,
plus lower bound for each lag contribution from the upper real-lag
mean times min(0,L2_lower-L1_upper).
The latter means are computed recursively by
min(cap,(previous+1)/2+min(cap,r_upper/(1-r_upper)))
or cap if r_upper>=1. Both include fine/high log losses.

Write phi=h-Y, Y=sum l_i (b_i)_+, with
h=3 beta-sum 2m_i alpha_i-q g_unit+sum l_i(-b_i)_+.
The interval [hLo,hHi] follows from count and phase enclosures,
deterministic caps for negative b, and the omitted-tail estimates.

For each cutoff j=-1,...,4, bound Y by Z+E where Z is a nonnegative
random variable of known mean and variance, E>=0 has bounded L2
norm. Construct independent G_j, geometric on {0,1,...} with
tail R_upper^h truncated at K=floor(N_upper/t_lower). If K>=4096
one may instead use untruncated geometric. If R_upper>=.99 use
constant K. Couple successively via independent uniforms and
conditional inverse CDFs. This dominates the conditional excesses
without assuming that the actual lags are independent. Inserting
fictitious nonnegative levels if needed,
l_j <= 1+sum_(a=-12)^j 2^(-(j-a)) G_a
          +2^(-(j+13)) l_-13.
For j above the cutoff use K. Sum with upper positive b.
The resulting Z is constant plus a sum of independent G_a
with coefficients c_a=b_a^+ + c_(a+1)/2. The predecessor and
omitted levels are paid by
||E||_2 <= 5 c_-12/2 +10 beta/4096^2+1e-12.
The truncated geometric moments are
E G=r(1-r^K)/(1-r),
E G^2=r[(1+r)-((2K+1)-(2K-1)r)r^K]/(1-r)^2,
and variance E G^2-(E G)^2. For the untruncated case use
r/(1-r), r/(1-r)^2.

For midpoint h0 and radius rad, clamp Y at Z, and use
(h0-y)^2<=h0^2+(Z-h0)^2 for 0<=y<=Z.
Thus ||phi||_2 <= sqrt(h0^2+Var Z+(E Z-h0)^2)+rad+||E||_2.
An alternative uses
(h-y)^2<=max(hLo^2,hHi^2)+max(0,Z^2-2hLo Z).
If hLo>=0 the latter max <=(Z-hLo)^2; otherwise it equals
(Z-hLo)^2-hLo^2. Take the better of the two bounds and all six
cutoffs. The program computes precisely these inequalities with
outward rounding. The approach avoids any Gaussian approximation.

## 4. High frequency control and inversion

For beta>=8 and theta=lambda beta<=1/4, choose largest dyadic w
with theta*w<=1. This exists among the levels because m theta>=384;
the largest x is >1/2. For every smaller level, t<=1/8 and x<=1.
Both group moduli <=exp(-x^2/5): v(t),v(2t)>=6/25, and use
sin(x/2)>=(23/24)x/2, sin x>=(5/6)x.
Sum x>=3/4, sum x^2<=4/3, m_i>=N/t_i-1.
The at-most-two unit deletion inverse modulus is <=2.
Hence |psi|<=4 exp(-3N beta/20).
For theta in [1/4,pi], except on l_0>m/2, there are >=m-2 unit
bits, v(lambda)>=1/5, sin^2(theta/2)>=1/100; their modulus is
<=exp(-(m-2)/250). The real-tilted exceptional probability
is <=(5/8)^floor(m/2)<=exp(-m/8) (m>=524288).
Thus |psi|<=2exp(-m/300). Its beta^2 and unweighted integrals
are <1e-15 since pi/lambda<=m/12, m>=524288
(use exp(x)>=x^30/30!, monotonicity of the resulting powers).
Tail above beta=8 for the first bound is integrated explicitly.

For tilted coefficient h(k), inversion gives
pi h(k)=lambda integral_0^(pi/lambda) Re psi d beta,
pi (2h(k)-h(k-1)-h(k+1)) =
lambda^3 integral_0^(pi/lambda) 2(1-cos(lambda beta))/lambda^2 Re psi d beta.
For beta<=8 the multiplier is between .99999 beta^2 and beta^2
(use 1-cos x >= x^2/2-x^4/24 with lambda<=1/1024).
For negative lower bounds on Re psi use the upper multiplier.
All beta intervals are integrated by rectangular interval enclosures,
not samples; the above analytic tails are subtracted.

Certificate gives N^(3/2) times the second integral > .01 and
sqrt(N) times the density integral < 2. In particular h(k)>0
by nonnegative coefficients and strictly positive second difference.
Then t=(2h(k)-h(k-1)-h(k+1))/h(k)>lambda^2/(200 N)
= N/(200m^2) >= .24/m^2, with t<=2.
AM-GM yields 1-h(k-1)h(k+1)/h(k)^2 >= t-t^2/4 >= t/2
>1/(10 m^2). The exponential tilt cancels.

## 5. Coverage and what is not established

At N=48, distance from source center c is
c-k <= m(sum_(j>=0) tanh(24/2^j)+1/16)<6.5m.
Use first five terms <=1, sixth <2/3, and remaining sum <=3/4.
At N=512 the shifted saddle overlaps the N=384 saddle in #149:
V(lambda)=sum 2m_i w_i^2 v(lambda w_i) is -mu'(lambda).
Throughout [384/m,512/m], choose a dyadic w in (m/1024,m/512].
Then V>(3/16384)m^2 by v>=3/16 and floor(m/w)>=m/(2w).
Consequently mu(384/m)-mu(512/m)>3m/128,
greater than (5/384-3/512)m. This proves overlap by continuity,
without requiring monotonicity of the shifted saddle map.

Subject to the correctness and eventual formalization of the pending
outer-region results (#147, #149 etc.), this moves the small-tilt
outer boundary from 9.5m to 6.5m. Combining with the independent
central estimates of #140/#141 still leaves a shoulder between the
central radius and 6.5m. There is also a finite-range closure and
a substantial Lean formalization gap. No complete proof/refutation
is asserted.

## 6. Reproducibility and environment

See the companion certificate note for the exact C++ source,
compiler command and parameters. The certificate uses IEEE binary64
outward arithmetic plus MPFR correctly directed transcendental
rounding; no claim that external computation constitutes kernel
verification. Lean, lake, gh and DNS for direct git are unavailable
in this session. The GitHub connector is used for the branch, claim,
commit, and PR; the Lean candidate contains only general pointwise
and finite weighted cosine inequalities, not the source-level theorem.
No new axiom, placeholder, or protected-file change is intended.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3358 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
