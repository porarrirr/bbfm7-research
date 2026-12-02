# Literal composition source transport

Root #1; #288, #291, #293, #297, #348, #353. Claim 7301504725.
Concurrent #382 was opened after this branch had already constructed the
source endpoint. Both are candidate proofs; do not merge duplicate variants.

## Mathematical derivation

Write L_r = sum_s b(s) choose(2s,r), and H_{s,l} =
[X^l](tailHalf(M,s) numB(s)). For each original binary partition summand,
multiply by complementBits(s,p). Its constant coefficient is one and all
coefficients are nonnegative. The completed summand is a product of s
ordinary uniform columns. The tailHalf contributes M-s more columns.
Hence the coefficient at l is bounded by the number of weak compositions
of l into M parts. Summing the original partition summands yields

    0 <= H_{s,l} <= b(s) multichoose(M,l).

This is an actual source bound, not a hypothesis on an abstract envelope.
It uses the exact partition-completion identity from verified #291 and
the coefficientwise composition majorant from verified #297.

Let rho(M,t)=1/M for t=1 and t^2/((t-1)(2M-t)) for t>=2.
The exact leading moment theorem from #293 gives L_(t-1)<=rho(M,t)L_t.
For every M>=2048 and 1<=t<=100,

    M rho(M,t) <= 2048 rho(2048,t).

For t>=2, clearing positive denominators reduces the inequality exactly
to M*(4096-t)<=2048*(2M-t), equivalent to (M-2048)*t>=0.
For t=1 there is equality. In particular rho(M,t)<=rho(2048,t).
The multichoose recurrence is

    multichoose(M,l+1)=multichoose(M,l)*(M+l)/(l+1).

By splitting (M+l)rho(M,t)=M rho(M,t)+l rho(M,t),
the entire adjacent-slice multiplier is bounded at M=2048:

    (M+l)/(l+1) rho(M,t)rho(M,t-1)
      <= (2048+l)/(l+1) rho(2048,t)rho(2048,t-1).

Inducting in l proves the fixed degree-specific weight bound

    multichoose(M,l) L_(r-2l) <= weight(2048,r,l) L_r.

For an occupied slice of degree k-1, put r=k-1-2l, h=r+1,
D=(M-s)/M, K=k/h, and a=(k-1)/4096. The literal ratio variable is
U=K*(1-D-r/(2M)). The exact inequality K*r/(2M)<=a follows
from k*r <= (k-1)*(r+1) and M>=2048. Since K>=1,
U>=1-a-KD. Weighting and using the exact first gap moment
gives the deficit payment weight(2048,k-1,l)*L_(k-1)*k/h^2
on EACH occupied slice. Summing gives the actual first moment
lower bound in #297, without any monotonicity assumption on H_{s,l}.
The second moment payment from #293 is reused with the stronger
composition envelope and degree-specific bound; the only changed
range restriction is k<=99, still implying r<=2M. The boundary slice
uses the exact parity split and the leading upper ratio twice.

With the resulting lower mean A, upper centered variance W, and
boundary B, #297's fixed2048 verifies A>0 and

    k W+(k+1) B <= (31/32) A^2.

The unnormalized moment identities of #293 then give, for the actual
P=numB(2M) and 4<=k<=99,

    P[k]^2 <= 32*(k+1)*(P[k]^2-P[k-1]*P[k+1]).

The k<=3 cases use the existing verified #293 source edge. The new
source_edge theorem therefore has no external certificate, previous-row
log-concavity or abstract envelope premise. This is a mathematical
derivation and a Lean proof candidate, not yet a kernel-verified result.

## Exact diagnostics

Independently recomputed all 96 rational scalar budgets at M0=2048,
using Python Fraction and math.comb. Every budget passed. The minimum
eta=1-(kW+(k+1)B)/A^2 is at k=99 (approximately 0.0582916709888).
The exact candidate stronger bound eta>=7/120 is false (it is not used).
All normalized factor inequalities independently checked for
M=2048,2049,4096,8192,10^6,10^12; t=1..100 and l=0..49 where applicable.
Those checks are diagnostic; the algebraic proof above is uniform in M.
At mz=49, the upper shifted-saddle index bound
2*49*2048/(2048-49)-1=198705/1999<100, matching the intended
#348/#353 low-row outer-coverage endpoint. The actual outer Fourier
curvature and central/finite region proofs remain separate.

## Formalization and verification

Pinned base #293 bad6e6b05d90480ddfbe0b779788090aa8c2e77d
(Research run 46565729292 success); unchanged #297 module at
f0f5ad2604de2999da958b5b83b27668666289f4 (46566869215 success);
unchanged #291 completion module at 6be3974195969e66115de0d84e4ffa6a4869264f
(46559495677 success). New modules:
BBFM7CompositionSourceBound, BBFM7CompositionSliceTransport,
BBFM7CompositionJointTransport, BBFM7CompositionActualEdge.
Local Lean, Lake and gh unavailable; direct Git DNS failed.
Mandatory local verifier and axiom audit have NOT run for the new
modules. Exact-head Research CI and peer review required. No protected
source or existing module edited. Keep #1 and #288 open. Coordinate with
#382 and select a single verified source-edge implementation.
