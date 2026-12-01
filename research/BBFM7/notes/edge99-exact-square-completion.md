# Exact square completion for the literal direct edge

Refs #1, #288, #297, #382, #383, #404. This is an alternative repair,
not a second independent edge theorem to merge alongside those branches.

## Mathematical reduction

Use the actual joint weights from the direct-source binomial expansion.
Write A = coeff(k-1), B = coeff(k), D = coeff(k+1), J = joint moment 1,
J2 = joint moment 2, and S = 2M/k. The existing occupied-binomial
transport gives B >= S J >= 0 and
D <= S² [k/(k+1) J2 + A Q], where Q is the parity boundary budget.

The exact centered error E = J2 - 2J + A satisfies E <= A W using the
literal composition majorant and the checked first/second gap moments.
Unlike the older assembly, do not discard the mean correction square
or establish a separate all-slice lower bound for J.

For c = k+1-eta > 0, the exact identity is

    c * (c J² - k A J2 - (k+1) A² Q)
      = (c J - k A)²
        + A² [c(k-kW-(k+1)Q)-k²]
        + c k A (A W-E).

All three terms are nonnegative when the division-free scalar
certificate k² <= c(k-kW-(k+1)Q) holds. Hence
(k+1) A D <= S² c J² <= c B². This is valid for A=0 as well, and
needs no independent estimate or positivity for J in the square
payment itself. J's sign in the last inequality is obtained from
the exact occupied-slice sum, not the deleted mean-bound proof.

## Exact audit and reproducer

With eta=1/32 and the unchanged #297 W,Q, all 96 rational tests for
k=4..99 pass; the minimum slack k-kW-(k+1)Q-k²/c occurs at k=99,
approximately 0.12662320223173595, and every slack is strictly > 1/8.
The following uses Fraction only for every comparison:

```python
from fractions import Fraction as F
M=2048
eta=F(1,32)
def rho(t):
    return F(1,M) if t==1 else F(t*t,(t-1)*(2*M-t))
def weight(r,l):
    ans=F(1)
    for j in range(l):
        ans*=F(M+j,j+1)*rho(r-2*j)*rho(r-2*j-1)
    return ans
out=[]
for k in range(4,100):
    a=F(k-1,2*M)
    W=sum((weight(k-1,l)*(F(2,(k-2*l)*(k-2*l+1))
        +2*a/(k-2*l)+a*a+F(2*l,k)**2)/F(k-2*l,k)**2
        for l in range((k-1)//2+1)),F(0))
    Q=weight(k+1,(k+1)//2)
    c=k+1-eta
    slack=k-k*W-(k+1)*Q-F(k*k)/c
    assert c*(k-k*W-(k+1)*Q)>=k*k
    assert slack>F(1,8)
    out.append((slack,k))
assert len(out)==96 and min(out)[1]==99
```

## Lean status

This branch derives the literal source endpoint with the original
quantified hypotheses and relative margin, removes actual_slice_mean
and actual_joint_mean from the candidate, and adds square_payment
and fixed_square_budget. The remaining composition bound, slice
transport, second-moment and parity estimates are inherited from #404
and still require exact-head verification. No local Lean/Lake/gh
is installed; the independent rational audit is not a kernel check.
Do not merge duplicate candidates or close #288/#1 before CI and review.
