# Exact finite-row centering for the original source edge

Refs #1, #288, #382, #383, #404. Claim 7302243741.
This supersedes the old variance proof rather than adding an unused lemma.
The source completion repair is taken from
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
The parity payment remains valid. The first-moment lower bound is no longer needed in the final proof.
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

## Final combined route: no separate first moment bound

The concurrent #405 introduced unit-center square completion. Combining
it with our exact row-dependent center gives a stronger identity.
Write t=k, d=k+1/2, c=rowCenter(M,k), A=a_(k-1), J and J2 for the
unnormalized ratio moments, W for the centered error bound and Q for
the parity correction. Then

    d*(d*J^2-(t*A*J2+(t+1)*A^2*Q))
      = (d*J-t*c*A)^2
        + A^2*(t*(d-t)*c^2-d*(t*W+(t+1)*Q))
        + d*t*A*(A*W-(J2-2*c*J+c^2*A)).

Every term is nonnegative using the actual centered second-moment
payment and a single division-free scalar inequality. Since
c(M,k)>=c(2048,k)>=0 for all target rows, the scalar test is

    (k+1/2)*(k*W+(k+1)*Q) <= (k/2)*c(2048,k)^2.

This removes the separate all-slice mean lower-bound proof entirely.
The actual occupied-binomial identity supplies nonnegativity of
the scaled first moment directly. The final source_margin is now

    a_k^2 <= 2(k+1)*(a_k^2-a_(k-1)*a_(k+1))

for every M>=2048 and 4<=k<=99, with source_edge unchanged for 1<=k<=99.
The new endpoint is a Lean candidate, not a verified theorem yet.

## Exact independent arithmetic diagnostic

Executed with Python Fraction. All 96 division-free inequalities pass.
The largest admissible eta for the new budget has minimum
0.5158627194428786 at k=99 (decimal for display only); hence eta=1/2
is supported by exact arithmetic. The older eta=1/5 check from the
previous iteration of this branch also passed, but is no longer used.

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
    s=weights(m,k-1); B=weights(m,k+1)[-1]
    c=1-Q(k-1,2*m)
    W=sum(s[l]*((2*l*(1+Q(1,2*m)))**2
        +Q(2*k*k,(k-2*l)*(k-2*l+1)))/(k-2*l)**2
        for l in range(len(s)))
    R=k*W+(k+1)*B
    assert (k+Q(1,2))*R <= Q(k,2)*c*c
    assert k*c*c>R
    etas.append((1-k*R/(k*c*c-R),k))
print(len(etas),min(etas)[1],float(min(etas)[0]))
```

## Verification boundary

Lean, Lake, gh absent locally; direct git ls-remote failed DNS.
The local mandatory verifier and axiom audit cannot be run here.
The endpoint uses ordinary Lean proofs and decide +kernel, not native
shortcuts. Existing main files and protected sources are unchanged.
Use the pinned Research CI for the exact submitted head, then fix any
elaboration errors and audit source_edge. Keep #288/#1 open.
Do not merge overlapping implementations of #382/#383/#404/#405 and this PR.
