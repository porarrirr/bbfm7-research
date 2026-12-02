# Uniform scaled reverse transport for the actual edge

Root #1, task #288, claim 7303310503. Supersedes the failed transport
in #406 (head 2d9c0708a2aeeda4749b15ef0faa2f3c16513d3f, Research 46586836924).
The source completion and row-centered square payment of #406 are
retained. Only the transport and scalar budget are replaced.

Let L_t = sum_s w(s) choose(2s,t), with nonnegative nondecreasing w.
The kernel-verified leading_forward (from #293) gives
(t-1)(2M-t)L_(t-1) <= t^2 L_t for 2<=t<=100.
For M>=2048 and t<=100,

  M <= (33/64)(2M-t),
  t^2 <= (t+2)(t-1).

Multiplication and positive cancellation give
M L_(t-1) <= (33/64)(t+2)L_t.
For t=1 the verified leading_forward_zero gives M L_0<=L_1,
which is stronger than the same bound. Applying twice gives

  M^2 L_(t-2) <= (33/64)^2 (t+2)(t+1)L_t.

For t=r-2l>=2 and r<=100, l<=50, the exact multichoose recurrence
uses (M+l)/(l+1). Since M+l<=(2098/2048)M and
7500*(33/64)^2*(2098/2048) = 2141926875/1048576 <= 2048 <= M,
the combined step is

  ((M+l)/(l+1)) L_(t-2) <= (t+2)(t+1)/(7500(l+1)) L_t.

Induction proves multichoose(M,l)*L_(r-2l) <= weight(r,l)*L_r,
where weight(r,0)=1 and weight(r,l+1)=weight(r,l)*(r-2l+2)*(r-2l+1)/(7500*(l+1)).
This removes the previous separate rho_scaled, rho_le, multiplier_le,
reverse_at and the degree-specific denominator bookkeeping. There is no
unproved source ratio hypothesis. The literal source half-block
composition majorant of #404 is retained.

Use #406's exact centered error and square identity with d=k+3/5,
c=1-(k-1)/(2M), and the new weights in both the second-moment budget
and the parity payment. The resulting candidate theorem is

  2*a_k^2 <= 5*(k+1)*(a_k^2-a_(k-1)*a_(k+1))

for every M>=2048 and 4<=k<=99, with the same source_edge for
all 1<=k<=99. It does not require a separate first-moment lower bound.
The weaker margin is intentional and sufficient for the terminal partition.

Exact independent replay, executed with Python Fraction:

```python
from fractions import Fraction as F
assert F(7500)*F(33,64)**2*F(2098,2048)<=2048
def weights(r):
    w=[F(1)]
    for l in range(r//2):
        w.append(w[-1]*F((r-2*l+2)*(r-2*l+1),7500*(l+1)))
    return w
out=[]
for k in range(4,100):
    c=1-F(k-1,4096)
    W=sum(s*((2*l*(1+F(1,4096)))**2
        +F(2*k*k,(k-2*l)*(k-2*l+1)))/(k-2*l)**2
        for l,s in enumerate(weights(k-1)))
    Q=weights(k+1)[-1]
    R=k*W+(k+1)*Q
    slack=F(3,5)*c*c-(k+F(3,5))*R/k
    assert slack>0
    eta=1-k*R/(k*c*c-R)
    out.append((slack,eta,k))
assert len(out)==96
print(len(out),min(out)[2],float(min(out)[0]),min(out,key=lambda x:x[1])[2],float(min(out,key=lambda x:x[1])[1]))
```

Output: 96 99 0.033007832260599446 99 0.4348436389975907.
All decisions use exact fractions; decimals only for display.
This corrects the earlier imprecise reported normalized slack.

Verification boundary: no local Lean/Lake/gh, git ls-remote DNS
failure. Local mandatory check_research.py and kernel/axiom verification
not performed. These are uncompiled Lean candidates. Require current-head
Research CI and independent review; do not merge multiple competing
edge routes or close #288/#1 yet. All modified Lean paths are additions
relative to main; no protected source modifications.
