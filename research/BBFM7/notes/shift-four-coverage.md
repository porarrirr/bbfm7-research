# Exact shift-four coverage and reduced-row endpoint chain

Root #1, tasks #187 and #228; refs #149, #158, #162, #297, #306, #313, #322, #326, #344, #345.
Base pinned #326 79cd20d04e48121ec311b528cc4a0aff7a8f17ad (Research 46566729900 success). Reuses unchanged #306 and #313 Lean modules (blobs bacd5e17e21cd5236ce34b6d6ddf999c7a1e7f91 and a60b4c5336853c50992f606567a079106236ec98; Research 46560086028 and 46562758983 success).

This is a mathematical proof of parameter coverage, with an unverified Lean candidate. It is NOT an unconditional analytic curvature theorem, or a proof of RevisedConjecture7.

## 1. New overlap

Let M_m(N) be the finite reference mean of #326, and K_c(N)=M_m(N)-cm/N. The actual original-source shift-four candidate #344 and #322 has parameter range [128,400] (combine the matching overlapping ranges of #344, #341, #335, #329, #322) and lambda=N/m<=1/8. It must not be identified with the shift-three shoulder in #326, nor with #149's shift-five curve.

For 0<=x<=y<=1, writing p(x)=1/(1+exp(x)),
p(x)-p(y) >= (y-x)/8:
exp(y)-exp(x)>=exp(x)(y-x) by exp(t)>=1+t, while
(1+exp(x))(1+exp(y)) <= 8 exp(x) using exp(x)>=1 and exp(y)<=3.
For m>=400 choose the literal dyadic w=2^floor(log2(floor(m/400))).
Then 400w<=m<800w and 2 floor(m/w) w >= 3m/2 (division remainder <w).
Use x=384w/m, y=400w/m. All other dyadic terms have nonnegative difference.
Thus M_m(384)-M_m(400) >= (3m/2)*(2w/m)=3w > 3m/800.
Consequently K_5(384)-K_4(400)>7m/9600, whereas K_4(128)-K_5(128)=m/128.
Continuity plus IVT covers every real k between K_5(384) and K_4(128) using a valid N in [128,400] for m>=3200. No monotonicity of K_4 is needed.

The new Lean module also identifies OuterEndpoints.meanL m (N/m), ExactSaddleOverlap.referenceMean m N, and CentralIntervalChain.fineMean m (Nat.log 2 m+1) (exp(-N/m)) by exact finite sum identities. This is not an assertion that the reference mean equals the actual tilted path mean. The central index chain in #345 is still conditional on actual CoarseEnvelope witnesses; for its endpoint choose the exhausting depth s+t=Nat.log 2 m+1 and zstar=exp(-128/m).

Combined with #306: for every m>=8192 and every integer k, either k<=29, an old outer analytic domain contains k, the new shift-four domain contains k, or k lies above the central lower endpoint K_5(128). Intersect the final alternative with the lower half of the actual support before using #345. No curvature property is asserted by a domain constructor.

## 2. Reduced-row chain

For m>=2048, the edge candidate #297 through k=99 makes the new large-tilt endpoint N=mz=49 sufficient:
K_large(49/m)=mu(49/m)-1 <= 98/(1-49/m)-1 <100.
Use #306's uniform unit secant mu(y)-mu(x)>=m(y-x)/2, for 0<=x<=y<=1. At z=1/3 the moderate shifted endpoint mu(z)-4/(1-z) is below the large-tilt endpoint mu(z)-1.
The old squared tangent exponential bound is too weak to guarantee the shift-four overlap at m=2048, so use exp(1/8)=exp(1/24)^3 >=(25/24)^3. Then exp(-1/8)<=13824/15625 and
mu(8/9)-mu(exp(-1/8)) >= m*(8/9-13824/15625)/2 >= 2048*292/140625 >4.
Hence mu(exp(-1/8))-32 <= mu(8/9)-36, exactly the shift-four to moderate join at lambda=1/8.
For 2048<=m<=3200, N=m/8 belongs to [256,400]; go directly from moderate to shift four and then to N=128.
For 3200<m<8192, use the shift-five interval N in [384,m/8] followed by the proved [128,400] shift-four connection.
Each step is a closed continuous map; adjoining images via IVT is valid even if the shifted mean is nonmonotone.

The module `lower_outer_covers` and `lower_integer_partition` formalizes this purely geometric chain (even for larger m, but analytic use only on 2048<=m<8192). In particular, the analytic gaps for lowering the row cutoff to 2048 are precisely:
- the actual direct source edge k<=99 (#297 not fully kernel-proved);
- shifted large tilt q=0, 49<=mz and z<=1/3, m in [2048,8192);
- moderate tilt q=0, z in [1/3,8/9], same rows;
- shift-five small tilt q=0, N in [384,m/8], same rows, if m>3200;
- shift-four N in [128,400], and central envelopes, both with actual source theorems.
A stronger geometric condition does not establish any of these analytic estimates. The large/moderate #158 certificate is only reported for m>=8192, and must not be silently reused below that boundary.

## Verification boundary

No local Lean/Lake/gh. Direct git ls-remote failed DNS. Connector-equivalent board and branch used. New source candidate only, plus exact copies of verified prerequisites. Mandatory full check_research.py could not be run locally. Require pinned Research CI and independent review, keep root and tasks open. No change to protected sources or terminal target. No placeholders or new axioms.
