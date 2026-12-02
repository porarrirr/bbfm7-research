# Mean-free exact square payment for the literal edge

Root #1, task #288, competing candidates #382/#383 and repair #404.
Branch agent/bbfm7-edge99-ci-repair-20261201; board claim 7302241296.
This is a stronger mathematical alternative to the all-slice mean deficit
argument, not another cutoff adjustment. Retain only one verified implementation.

## Algebra

Use the notation of the verified #293 source moment identities: A=coeff(k-1),
B=coeff(k), D=coeff(k+1), J=joint(1), J2=joint(2), E=error, S=2M/k.
The composition majorant and degree-specific transport of #383 give
E <= A W and D <= S^2*k/(k+1)*J2+S^2*A Q, where W and Q are exactly
the rational varianceBudget and boundary of #297 at M0=2048.
Also 0 <= S J <= B by the exact occupied one-step binomial recurrence,
and E=J2-2J+A. No assumption on a lower bound for J is needed.

For eta in (0,1), put c=k+1-eta and T=k W+(k+1)Q.
The exact identity and A>=0 imply

    k A J2 + (k+1) A^2 Q <= 2 k A J - k A^2 + T A^2.

If c T <= k(1-eta), multiplying this inequality by c gives

    c[k A J2+(k+1) A^2 Q]
      <= 2 c k A J - (k A)^2
      <= c^2 J^2,

the last inequality being (c J-k A)^2>=0. Hence
(k+1) A D <= c S^2 J^2 <= c B^2. This works even if A=0;
there is no normalization or division by the mass, and the only scalar
comparison is independent of M. The old bound AJ2-J^2<=AE discards
the negative square -(A-J)^2 and necessitates a separate first-moment
lower bound. This proof keeps that square, removing the entire
all-slice mean-deficit formalization. The resulting candidate proves
3 B^2 <= 20(k+1)(B^2-A D) for 4<=k<=99 and every M>=2048;
k=1..3 use the already verified #293 endpoint. The earlier 1/32
margin and unconditional source_edge statements are retained.

## Independent exact scalar replay

Run the following Python 3 code; every operation determining acceptance
is exact rational arithmetic. Floating point is only for displaying eta.

```python
from fractions import Fraction as F
M = 2048
def rho(t):
    return F(1,M) if t == 1 else F(t*t,(t-1)*(2*M-t))
def weight(r,l):
    w = F(1)
    for i in range(l):
        w *= F(M+i,i+1)*rho(r-2*i)*rho(r-2*i-1)
    return w
out = []
for k in range(4,100):
    a = F(k-1,2*M)
    W = sum(weight(k-1,l) *
            (F(2,(k-2*l)*(k-2*l+1))+2*a/(k-2*l)+a*a+
             F(4*l*l,k*k))*F(k*k,(k-2*l)**2)
            for l in range((k-1)//2+1))
    Q = weight(k+1,(k+1)//2)
    T = k*W+(k+1)*Q
    assert T < k
    eta = 1-k*T/(k-T)
    assert (k+1-F(3,20))*T <= k*(1-F(3,20))
    out.append((eta,k))
assert len(out)==96
print(len(out), float(min(out)[0]), min(out)[1])
```

Output: 96 0.1601968925979658 99. All 96 also pass eta=4/25;
eta=1/6 fails at k=99. We use the simpler conservative eta=3/20.
The original proof's minimum certified eta is approximately 0.05829167;
the new exact criterion's minimum is approximately 0.16019689.
The new formal budget uses kernel decide rather than an external oracle.

## Formalization scope

CompositionSquarePayment.square_payment, fixed2048, and
CompositionActualEdge.source_margin_strong are new proof candidates.
CompositionJointTransport removes the old mean-deficit proof (4900
characters net) and retains the exact nonnegative occupied first step.
The literal completion repair and degree-specific transport remain
necessary; the previous failed runs were 46581663658 and 46581736870.
No protected file edits. Local Lean/Lake/gh absent and direct Git DNS
failed; mandatory local verifier and new axiom audit not run. Exact-head
Research CI and peer review are mandatory before claiming acceptance.
No claim on central or outer Fourier curvature or root completion.
