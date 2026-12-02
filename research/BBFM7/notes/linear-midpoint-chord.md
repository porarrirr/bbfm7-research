# Lossless dyadic midpoint chords: a linear-width central region

Root #1, task #33. This is a partial result towards the original
`BBFM.RevisedConjecture7`, not a terminal proof. The mathematical
argument below reduces the all-scale central region to the existing
quantitative unimodality theorem and finite exact bases. The companion
Lean development is an **unverified candidate** until Research
verification passes on the PR head. It does not change the original
target or any protected source.

## Claim

Write `P_n = numB n`, `c_n = center n`, and
`delta_P(i) = P[i] - P[i-1]` on all integer indices with zero
extension. Let `D(n)=2^floor(log2(n))` for n >= 32, and
`n_e=2 floor(n/2)`. The proposed stronger invariant is

    i < j <= c_n,  i+j >= 2 c_n+1-D(n)
    => delta_Pn(i)-delta_Pn(j) >= 2^n_e.                 (SC)

In particular, for n >= 32 and |k-c_n| <= D(n)/2, the source numerator
is discretely concave and thus log-concave at k (for k >= 1). This
is a band of linear radius, between n/4 and n/2; it requires no
restriction on the last carry jump. The earlier #56 argument has a
square-root sufficient radius. The present argument is different:
it inducts on a nonlocal comparison of first differences with a
midpoint constraint, which survives smoothing without loss.

## 1. Midpoint interval closure

For any integer sequence f, write C(f;l,h) for
`f(i)>=f(j)` whenever i<=j and l<=i+j<=h.
Let W_L f(z)=sum_{t=0}^{L-1} f(z-t). For i<j and L>=1,

    W_(L+1)f(i)-W_(L+1)f(j)
      = f(i-L)-f(j) + W_L f(i)-W_L f(j-1).

Both pairs have the *same input midpoint*, since
(i-L)+j=i+(j-1)-(L-1). Induction proves

    C(f;l,h) => C(W_L f;l+L-1,h+L-1)    (L>=1).

The first term alone is also a lower bound for the difference of
the two windows. This is true for arbitrary signed f, without a
positivity or unimodality premise.

Ordinary uniform convolution commutes with first difference, so the
same closure holds for delta of a polynomial. A shift by X^a adds
2a to both bounds; a positive scalar and aligned addition preserve C.
Consequently so does each ordinary Bernoulli factor 1+X.

Exact dyadic refinement satisfies

    delta_((1+X)^2 P(X^2))(z)=delta_P(floor(z/2)).
    C(f;l,h) => C(f(floor(z/2));2l+1,2h+1).

Indeed, if 2l+1<=i+j<=2h+1, the two floors have sum in [l,h].
The two Bernoulli factors are essential: they copy each first
difference twice without creating alternating zero slopes. The width
of the midpoint interval doubles **exactly**; no loss from any
subsequent ordinary uniform convolution.

For a symmetric unimodal polynomial P of degree d, if i<=j and
i+j<=d then P[i]<=P[j]; when i+j>=d the inequality reverses.
Reflect the coefficient on the upper side if necessary and use
lower-half monotonicity. Since
delta_(U_L P)(i)=P[i]-P[i-L] for U_L=1+...+X^(L-1), this gives

    C(delta_(U_L P);d,d+2L).                             (SEED)

The center of the output's first-difference reflection is
(d+L)/2, so SEED supplies a lower-midpoint width of L without
any curvature assumption on P.

For an even-degree symmetric unimodal P of center c, SC with K>=0
also implies C(delta_P;2c+1-W,2c+1) on *all integer pairs*: the
only additional nontrivial case has i<=c<j, where delta_P(i)>=0
and delta_P(j)<=0.

## 2. An exponentially large three-point layer

Let B=1+X. Two exact elementary identities are

    B^2 U_3 = U_5 + 2 X U_3 + X^2,
    B^4 U_3 = U_7 + 4 X U_5 + 6 X^2 U_3 + 3 X^3.

If Q has C(delta_Q;l,h), then B^(4s+2)Q is the sum of
6^s X^(2s) U_3 Q and a remainder satisfying C on the whole
shifted interval [l+4s+2,h+4s+2]. Base B^2=U_3+X.
For the induction step, apply B^4 to the previous remainder,
and use the second identity on the retained layer. All remaining
terms are nonnegative multiples of aligned ordinary uniform
convolutions. They therefore satisfy C by section 1.

For exponent 4s+4, use the first identity once more. The retained
weight is 2*6^s at shift 2s+1. In both cases the retained layer
is centered exactly with the full smoothing mask.

Write t=m-1=2s+1+e with e=0 or 1. In B^(2m-2)Q this yields
a layer of weight A=2^e 6^s and shift m-2. For m>=49,
s>=23, and

    A >= 5*2^(m+1)

follows from 6^s >= 40*4^s (already true at s=10, preserved
by induction). The peeled-window inequality from section 1 implies
that for i<j, its chord difference is at least

    A*(delta_Q(i-m)-delta_Q(j-m+2)).

Thus the layer supplies a strict quantitative surplus even when
two adjacent output slopes came from the same duplicated slope.

## 3. Induction on the actual recurrence

Take n=2m, m>=49 and H=D(m). Then H<=m<2H and
D(2m)=2H. Odd n follows from numB_even_part and center_even_part.
Induct over m, with finite bases 16<=m<=48.
Fix i<j<=c_(2m) and i+j>=2 c_(2m)+1-2H.

The exact unrolled recurrence in BBFM.Binary.Blocks gives

    P_(2m) = prefixNumerator(m,H-1)
           + sum_(b=H..m-1) sourceBlock(m,b)
           + sourceBlock(m,m).

### Lower prefix

The jump at a=H-1 has q_a=jumpLength(a)=2H (even just q_a>=H
suffices). Write the prefix as U_(2q_a) Q_0 + E, using
numB_reconstruction at source 2(H-1) and pulling out this jump.
Q_0 is the odd-degree residual multiplied by the other sparse
jumps. It remains symmetric unimodal: use strong_even at H-1
>=31 and polynomial_odd_geometric_lower_mono, with support and
reflection preserved by the symmetric factors. The degrees align
by center_step and tail_center. In particular
deg(Q_0)+2q_a=2c_(2m)+1.

SEED gives a nonnegative chord difference for the uniform core
on the entire requested interval. Every coefficient of the signed
correction E is bounded in absolute value by amplitude(2m).
This follows from the residual identity and the fact that each
sparse jump has q unit coefficients and multiplies amplitude by q.
Hence its chord difference is at least -4*amplitude(2m).
The prefix budget therefore costs at most 4*2^(2m).

### Middle blocks

For H<=b<=m, the lower source P_b has D(b)=H and even part
at least H. Strong induction gives SC for P_b, hence its weak
midpoint chord. Each sourceBlock(m,b) factors exactly as

    B^(2b-(m-b)) P_b(X^2) * product_(a=b..m-1) U_(2q_a).

Here B*jump(a)=U_(2q_a) and 2b-(m-b)>=2, since m<2H<=2b.
The two reserved Bernoulli factors give exact dyadic doubling of
the lower chord width; all remaining Bernoulli and uniform factors
preserve it. Degree alignment is the same as in the exact recurrence.
Every middle block therefore has nonnegative chord difference
on the required midpoint interval.

### Top block pays the prefix and the new strict margin

Take Q=B^2 P_m(X^2) and use the retained layer in section 2.
The exact indices in the outer pair of the three-point window are

    u = floor((i-m)/2),  v = floor((j-m+2)/2).

Since c_(2m)=m+2c_m, these satisfy u<v,
u+v>=2c_m+1-H, and v<=c_m+1. If v<=c_m, apply the
inductive SC for P_m, obtaining delta_Pm(u)-delta_Pm(v)>=
K=2^(2 floor(m/2)). Otherwise v=c_m+1, u>=c_m-H.
The protected strong_even slope theorem applies to u:
H<=2 floor(m/2), and the slope window reaches the full even
source index plus two. Thus delta_Pm(u)>=3^(2 floor(m/2))>=K.
Unimodality gives delta_Pm(v)<=0. This proves the same outer-pair
lower bound in both cases.

The top block therefore contributes at least
A*K >= 5*2^(m+1)*2^(m-1)=5*2^(2m).
Subtracting the prefix correction and adding the middle chord
differences proves SC at 2m. This is the entire inductive step.

To get the claimed band, use the weak midpoint comparison at
i=k,j=k+1, where 2k+1>=2c_n+1-D(n), followed by
concavity_implies_turan. Reflection gives the upper side.

## 4. Exact base and supplementary computation

The base consists of all even n=32,34,...,96, and the lower
pairs (a,b) of distances from center with 0<=b<a and a+b<D(n).
The protected coefficient lists and their packed recurrence
certificates already exist in BinaryCertificate.Bases.
The new list-check module attempts to verify exactly those
comparisons with kernel decision procedures.

Independent Python integer verification: **21,504 base pairs**,
and **2,461,696 pairs** for all even n=32..512 inclusive. No
violations of SC. Minimum observed ratio of the chord difference
to 2^n was 195157341484684 / 4294967296 at n=32, a=1, b=0.
The larger scan is supplemental evidence, not the proof of the
inductive step.

Reproducer (uses carry-free packed polynomial recurrence):

```python
P = [[1]]
total = base = 0
minimum = None
for m in range(1, 257):
    n = 2*m
    L = 2*(m & -m)
    prev, half = P[-1], P[m//2]
    w = ((L*sum(prev) + (1 << n)*sum(half)).bit_length()+7)//8
    bits = 8*w
    def pack(a, s=1):
        return int.from_bytes(b''.join(x.to_bytes(w, 'little') +
            b'\x00'*(s-1)*w for x in a), 'little')
    a = pack(prev)
    for z in range(L.bit_length()-1):
        a += a << (2*bits*(1 << z))
    d = n+2*(len(half)-1)+1
    b = pow(1+(1 << bits), n)*pack(half, 2)
    data = (a+b).to_bytes(d*w, 'little')
    p = [int.from_bytes(data[i:i+w], 'little')
         for i in range(0, len(data), w)]
    P.append(p)
    if n < 32:
        continue
    c = d//2
    W = 1 << (n.bit_length()-1)
    D = [p[k]-(p[k-1] if k else 0) for k in range(c+1)]
    K = 2**n
    for a in range(1, W):
        for b in range(min(a, W-a)):
            x = D[c-a]-D[c-b]
            assert x >= K, (n,a,b,x)
            total += 1
            base += n <= 96
            if minimum is None or x*minimum[1] < minimum[0]*K:
                minimum = (x,K,n,a,b)
print(base, total, minimum)
```

## 5. Verification and remaining work

- `BBFM7CentralChord.lean`: window and dyadic midpoint closure, seed.
- `BBFM7CentralChordMargin.lean`: exact three-point layer remainder.
- `BBFM7CentralChordBases.lean`: strict base check from protected lists.
- `BBFM7CentralChordBlocks.lean`: prefix and filled upper blocks; prefix
  setup adapted from earlier independent PR #56, without importing
  an unmerged branch.
- `BBFM7CentralChordTop.lean`: outer-pair surplus and smoothing margin.
- `BBFM7CentralChordInduction.lean`: candidate
  `Swarm.BBFM7.CentralChord.source_strict_dyadic` and
  `linear_band_lc`.

In this verification branch the modules were repaired for the pinned Lean
4.34.0-rc2 toolchain and kernel-checked successfully:
`python3 scripts/check_research.py --base origin/main` completed the full
build (3248 jobs), replayed all contribution modules with `leanchecker`,
and reported `BBFM7: open`. No terminal theorem is submitted. The
unrestricted middle and source/residual mixed power-concavity step remain
open. This result does not imply the full conjecture; it eliminates a
linearly growing central region from that remaining analytic problem.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3252 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
