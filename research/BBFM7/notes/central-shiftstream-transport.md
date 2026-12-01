# Source-linked central envelope replay using #179

Refs #1, #162, #177, #179, #182. Stacked on #179 at
153b2a98a41897c387571c58f5f90ce853105cef (Research CI success).
This is an independent rounded-source route, not the exact digit
extraction being attempted under #178.

## Mathematical result

For a <= M <= 8191, start the #179 positive-shift stream at row a
and apply the jump factors for a,...,M-1, in order. The protected
prefix identity

  prefixNumerator (m+1) a = jump m * prefixNumerator m a

gives the full zero-extended source representation by induction.
There is no external coefficient input. The new executable
prefixState computes a rounded coefficient array and an addition
depth d. The already verified expression error bound gives

  0 <= c_hat[j] <= c[j],
  (1-d/2^63)*c[j] <= c_hat[j].

For a positive rational tilt n/q, form integer weights
v[j]=c_hat[j]*n^j*q^(D-j), w[j]=c[j]*n^j*q^(D-j), with zero
extension. The degree check rules out dropping coefficients.
Let A=sum v and T=sum w. The same relative inequality holds for
A,T. If A>0 and e=d/2^63, then A<=T and

  (1-e)*w[j]/T <= v[j]/A,
  (1-e)*v[j]/A <= w[j]/T.

(The first inequality is trivial if e>=1.) Both normalized
probabilities lie in [0,1], so their absolute difference is <= e,
not 2e. With S=2^60 and the executable depth check d<=8D, the
error in scaled probability units is <=D. This bound is for the
actual protected prefix, not a hypothetical input array.

Let L=B*(R2-(j-xi)^2). The signed integer acceptance condition is

  (L+4D)*A <= S*(2*v[j]-v[j-1]-v[j+1]).

Then L <= S*(2*w[j]/T-w[j-1]/T-w[j+1]/T). This is independent
of the sign of L and uses only positive cross multiplication.
The full envelope checker examines j=-1,...,D+1. The two explicit
radius checks R2<=(xi+1)^2 and R2<=(D+1-xi)^2, with B>=0 and
0<=xi<=D, prove the same inequality on both remaining zero tails.
The factor q^D cancels in the exact normalized probabilities.

## Why the existing witnesses need not change

The sharpened coordinate estimate in #182's note is
(2D+3)/2^61 + 2^-60 <= (D+3)/S. Let r be the old scaled
fixed-point probability and v the new scaled probability.
Then |r-v| <= 2D+3, so

  2*v[j]-v[j-1]-v[j+1]
  >= 2*r[j]-r[j-1]-r[j+1] - 4*(2D+3).

The old acceptance margin is 4*(4D+16). Since
4*(2D+3)+4D <= 4*(4D+16), every previously accepted quadratic
witness is retained provided its old coordinate estimate and the
new source depth/support/mass checks hold. The two radius checks
are also forced by the old exterior-index inequalities when B>0
and the original polynomial is nonnegative. This is a comparison
of proof obligations, NOT a claim that the old external accepted
witnesses have been checked by the kernel.

## Independent depth diagnostic

The following exact Python integer calculation was run locally.
It checks the addition-depth metadata, not the envelope witnesses
or the conjecture. The output was
PASS depth checks 8448 max depth 2035 min slack 8D-depth 35833.

```python
def v2(k):
    return (k & -k).bit_length()-1
def cost(r,m):
    if r == 0:
        return v2(m+1)+1
    return 2+(0 if m%2==0 else cost(r-1,m//2))
def carry(r,m):
    return r==0 or (m%2==1 and carry(r-1,m//2))
d=[0]*14
rowdepth=[0]
for m in range(511):
    nxt=[0]*14
    for r in range(13,-1,-1):
        pre=d[r]+cost(r,m)
        nxt[r]=max(pre,nxt[r+1])+1 if carry(r,m) else pre
    d=nxt
    rowdepth.append(d[0])
maxdep=0
minslack=10**8
checked=0
for M in range(256,512):
    D=2*sum((M//(1<<i))*(1<<i) for i in range(M.bit_length()))
    for a in range(M-32,M+1):
        dep=rowdepth[a]+sum(cost(0,j) for j in range(a,M))
        assert dep<=8*D
        checked+=1
        maxdep=max(maxdep,dep)
        minslack=min(minslack,8*D-dep)
print("PASS depth checks",checked,"max depth",maxdep,"min slack 8D-depth",minslack)
```

## Verification status and limitations

The new Lean file is a proof candidate submitted for CI, not a
verified proof yet. No local Lean, Lake, or gh is installed and
direct git access fails DNS. The board claim, branch and commits
were created via the connector. Local check_research.py could not
be run. No existing source, target, audit or lock files changed;
no new axiom or admitted proof is introduced.

The initial rational-integer checker is a specification-oriented
implementation: computing large tilt powers and full sums repeatedly
will be costly at the scale of #162. It should share row snapshots,
compute weights/mass once per prefix and tilt, and use a certified
efficient fixed-point division or batched comparisons. It does not
prove that the complete list of #162 accepted certificates passes;
nor does it establish the analytic probability and transport bounds.
The depth diagnostic is not a substitute for the executable Lean
depth check. The full finite replay, moment/interval bounds and final
assembly are still needed. Do not close #1 or claim a terminal proof.
