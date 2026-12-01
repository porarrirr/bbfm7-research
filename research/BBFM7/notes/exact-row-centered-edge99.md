# Exact finite-row centering for the original source edge

Refs #1, #288, #382, #383, #404. Claim 7302243741.
This supersedes the old variance proof rather than adding an unused lemma.
The source completion repair and the mean sum grouping are taken from
#404 at 37c18358b750d19424b9d495b6a03a5320c4c539 (CI pending when checked).
No earlier row LC or new source hypothesis is introduced.

## Exact cancellation

For an occupied slice l, write h=k-2l, r=h-1,
D=(M-s)/M, U=(k/h)(s/M-r/(2M)).
The exact row center is c=1-(k-1)/(2M).
Direct multiplication gives

    h(U-c)=2l(1+1/(2M))-kD.

Indeed h*c=h-h(k-1)/(2M), and h*U=k-kD-kr/(2M).
The difference of the two drift numerators is
h(k-1)-k(h-1)=k-h=2l.
For 0<=s<=M, both terms on the right are nonnegative.
Hence

    (U-c)^2 <= ((2l(1+1/(2M)))^2+k^2 D^2)/h^2.

Unlike the bound around 1, this has no deterministic shift square or
mixed shift/first gap moment cost. At l=0 it is exactly D^2.
For M>=2048 one can replace 1+1/(2M) by 1+1/4096.
The existing second gap moment gives
sum_s w(s) C(2s,r) D^2 <= 2 L_r/(h(h+1)).
With the actual source multichoose cap and degree-specific slice
transport of #383 this yields the new term

    V(k,l)=((2l(1+1/4096))^2 + 2 k^2/(h(h+1)))/h^2.

The normalized uncentered variance is bounded by
A_raw*sum mass*(U-c)^2 since their difference is
(J_1-c*A_raw)^2. No sign assumption on U is required.
The previous all-slice mean lower bound and parity payment remain valid.
Let W_new=sum_l weight(2048,k-1,l)*V(k,l).
The exact rational scalar inequality checked below is

    k W_new+(k+1) boundary <= (4/5) meanLower^2.

Therefore the same joint Turan argument gives the stronger literal source
endpoint, for EVERY M>=2048 and 4<=k<=99,

    a_k^2 <= 5(k+1)*(a_k^2-a_(k-1)*a_(k+1)).

The k<=3 proof is reused. This proves the desired scope mathematically
conditional only on the already described source composition and
transport derivations, not on a sampled-row estimate. The Lean candidates
are not yet kernel verified.

## Exact independent arithmetic diagnostic

Executed with Python Fraction (no floats for the assertions).
All 96 inequalities pass with eta>=1/5. Minimum new eta occurs at k=4
(approximately .24645755186086507), minimum old eta at k=99
(approximately .05829167098881658). At k=99 new eta is
approximately .4809334746515781. These decimals are display only.

```python
from fractions import Fraction as Q

def rho(m,r):
    return Q(1,m) if r==1 else Q(r*r,(r-1)*(2*m-r))

def weights(m,r):
    s=[Q(1)]
    for l in range(1,r//2+1):
        s.append(s[-1]*Q(m+l-1,l)*rho(m,r-2*l+2)*rho(m,r-2*l+1))
    return s

m=2048
etas=[]
for k in range(4,100):
    a=Q(k-1,2*m); s=weights(m,k-1); B=weights(m,k+1)[-1]
    A=1-a-sum(s[l]*Q(k,(k-2*l)**2) for l in range(len(s)))
    W=sum(s[l]*((2*l*(1+Q(1,2*m)))**2
        +Q(2*k*k,(k-2*l)*(k-2*l+1)))/(k-2*l)**2
        for l in range(len(s)))
    assert A>0
    assert k*W+(k+1)*B <= Q(4,5)*A**2
    etas.append((1-(k*W+(k+1)*B)/A**2,k))
print(len(etas),min(etas)[1],float(min(etas)[0]),float(etas[-1][0]))
```

## Verification boundary

Lean, Lake, gh absent locally; direct git ls-remote failed DNS.
The local mandatory verifier and axiom audit cannot be run here.
The endpoint uses ordinary Lean proofs and decide +kernel, not native
shortcuts. Existing main files and protected sources are unchanged.
Use the pinned Research CI for the exact submitted head, then fix any
elaboration errors and audit source_edge. Keep #288/#1 open.
Do not merge overlapping implementations of #382/#383/#404 and this PR.
