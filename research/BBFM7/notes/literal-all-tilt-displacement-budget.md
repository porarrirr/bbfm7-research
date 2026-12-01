# All-tilt literal lag moments and full displacement budget

Root #1; task #263; #143 sections 2–3 (M),(S),(D). Stack on #207
head b8c95d0fed486e14364f089d3b79f7835ec30729 (Research CI success)
for its exact conditional excess normalization and actual marginal recursion.
Distinct from #254 (third/fourth Bernoulli moments), #240/#242
(exponential bad-event probability), #236 (reference variance), #258
(central mask extraction) and #199/#246 (retained product damping).
This is a mathematical derivation and Lean proof candidate, not a
verified terminal theorem. No previous-row LC/PC, independent lag
assumption, external interval, or sampled estimate is used.

## 1. Uniform adaptive moment invariant

At a level with local tilt t in (0,1], put p=t/(1+t),
r=(1+t²)/(1+t)²=1-2p(1-p). The actual excess e over the
minimum lag has conditional moments from the source-linked #207:
(1-r) E e <= r and (1-r)² E e² <= r(1+r).
The cap may be truncated at the root (positive core); the same inequalities hold.

The identities
  1-p-r = p(1-2p),
  3(1-p)²-r(1+r)=(1-2p)(1+2p-3p²+2p³)
prove p E e <= 1/2 and p² E e² <= 3/4 for all such t.
The second factor in the latter expression is nonnegative since
p(2-3p)>=0 and p³>=0.

For an actual child of parent lag l and capacity M, let
x=p_child*(floor(M/2)-floor((M-l)/2)), Y=p_parent*l.
Then x<=p_child*(l+1)/2. The exact conditional affine and quadratic
expansions give E[Y_child | past]<=x+1/2 and
E[Y_child² | past]<=x²+x+3/4. Since p_child<=p_parent<=1/2,
x<=Y/2+1/4. Consequently
  E Y_child <= E Y / 2 + 3/4,
  E Y_child² <= E Y² / 4 + 3 E Y / 4 + 17/16.
At the root E Y<=1/2 and E Y²<=3/4. The invariant
  E Y <= 3/2, E Y² <= 3
is preserved: the second upper bound is 3/4+9/8+17/16=47/16<3.
It is strictly stronger than the 81/16 second moment used in #143.
All expectations are of the normalized actual path transitions,
not of independent geometric lags.

## 2. Sharp large-stride norm

The exact child ratio is p(t²)/p(t)=t(1+t)/(1+t²)<=5t/4
because 5t²-4t+1=(2t-1)²+t². Also p(t²)<=t².
Thus x<=A Y+B with A=5t/8, B=t²/2. Applying the preceding
conditional expansion and averaging,
  E Y_child² <= 3A²+(2AB+A)*3/2+B²+B+3/4
              <= (7/8+(9/4)A+B)².
The last difference is 33A²/16+3AB/2+39A/16+3B/4+1/64,
nonnegative for A,B>=0. Taking square roots gives exactly (S)
of #143; at the root the stronger bound 7/8 suffices.
For local tilt t=exp(-lambda*w/2) at the preceding scale,
  ||p_i l_i||_2 <= 7/8+(45/32) exp(-lambda*w/2)
                         +(1/2) exp(-lambda*w).

## 3. Finite telescoping instead of improper integration

For any real x,
  x exp(-x) <= 2 (exp(-x/2)-exp(-x)),
from exp(x/2)>=1+x/2. Summing at x=a*2^i telescopes, so
for any a>0 and any finite depth,
  sum 2^i exp(-a*2^i) <= 2/a.
Thus the low-stride sum of 2*w_i*||p_i l_i||_2 for w_i<=W
is at most (7/2)W+53/(4 lambda), using sum w_i<=2W.
The low-stride variance displacement budget is at most
  4 sum w_i² E[p_i l_i] <= 6 sum w_i² <= 8W².

For high strides starting at w0>W (if any), w0<=2W
and exp(-lambda*w0)<=1/4. Set a=lambda*w0.
Each succeeding exp(-a*2^i) is the square of its predecessor,
so both exp(-a*2^i) and 2^i exp(-a*2^i) decay by factors at
most 1/2. Finite telescoping of f_i <= 2(f_i-f_{i+1})
bounds either sum by 2exp(-a). The literal capacity m_i*w_i<=m
gives both E[p_i l_i] and ||p_i l_i||_2 <= m_i exp(-lambda*w_i).
Therefore high mean and variance budgets are bounded by
  4m exp(-lambda*w0), 8m w0 exp(-lambda*w0)
respectively, independently of the maximum row depth.
This also holds when the omitted levels have zero capacity.

## 4. Full source-level mathematical displacement estimate

For the actual positive path law of #180/#186, conditional means
and variances are computed by the replacement of two stride-w
Bernoulli bits by one stride-2w bit. Delete q=0,1,2 root bits
in the relevant families. With Q_i=p_i(1-p_i),
  mu-mu_J = 2 sum w_i l_i(p_i-p_{i+1})+q p_0,
  V_J-V = sum w_i² l_i(4Q_{i+1}-2Q_i)-q Q_0.
The latter summand has absolute value <=4w_i² l_i p_i,
since Q_{i+1}<=Q_i for 0<p_i<=1/2. Apply the ordinary
finite weighted triangle inequality in L² to the first and
the ordinary triangle inequality in L¹ to the second; no
independence of coordinates is needed.

For lambda<=1 put L=1/lambda, N=m*lambda; otherwise L=1,
N=m exp(-lambda). With N>=65536 let B=1+log N, W=LB.
In either case m exp(-lambda W)<=L and
exp(-lambda W)<=1/4. For lambda<=1 this follows from
lambda W=B and m exp(-B)=L/e; otherwise
m exp(-lambda W)=N^(1-lambda)<=1.
Since L>=1, q p_0<=1<=L and q Q_0<=1/2,
the full finite low+high sums imply
  ||mu_J-mu||_2 <= ((7/2)B+73/4)L,
  E |V_J-V| <= 8W²+16WL+1/2 <= 11W²
(the latter uses B>=8 and L>=1). These are the literal
estimates required in #143 (D). Assuming only the separately
targeted reference variance bound V>=N L²/2 from #236 gives
  ||mu_J-mu||_2/sqrt V <= (10/7)*((7/2)B+73/4)/sqrt N,
  E |V_J-V|/(2V) <= 11B²/N.
No numerical or asymptotic premise is introduced here.

## 5. Verification boundary

The added Lean module proves candidates for the actual all-depth
marginal moment invariants, sharpened L² bound, exact finite dyadic
exponential telescope, and actual low/high marginal-sum budgets.
The final joint-payoff identification, finite L² triangle inequality
on the particular joint law, and normalized Fourier error integration
are not yet combined in this module. #240 is developing a full joint
expectation/marginal interface, so do not duplicate that implementation.
The mathematical argument in section 4 is not an assertion that its
entire source-level theorem has been kernel-checked.

On this checkout `python3 scripts/check_research.py --base origin/main`
completed successfully: 3248 build jobs passed, `leanchecker` replayed
all contributions, and the audit found only the standard axioms in the
new endpoints. Only new modules and notes are present relative to main;
no protected/preexisting source modification, additional axiom or
unchecked proof shortcut. Do not close #263 or #1 until the remaining
joint-payoff and Fourier-integration acceptance criteria are verified.
