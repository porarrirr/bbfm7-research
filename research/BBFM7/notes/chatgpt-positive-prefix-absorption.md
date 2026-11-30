# Absorb the dyadic prefix correction by a positive odd-interval template

Refs #33, #1. This is a mathematical continuation of the linear core
decomposition in the same branch. In contrast to the initial zero-path
bound, the following argument absorbs the omitted terms completely, at
a smaller fixed linear radius. The proof is not yet a kernel-checked
Lean theorem.

## Statement

Let W(L,D) be the cone `Wide L D` in BBFM7LinearCore.lean.
The proposed all-index theorem is

    64 * 2^h <= n  ==>  P_n belongs to W(2^h, 2*c_n).

It implies D_2 P_n(c_n+s) >= 0 if 2|s| <= 2^h and
64*2^h<=n. Taking the greatest admissible power of two gives
a genuinely linear radius (at least floor(n/256), up to integer
rounding), with no restriction on the last jump. By nonnegativity
this implies the local Turan/log-concavity inequality there.
The constants are conservative.

## 1. A quantitative odd-shape lemma

Write delta_R(k)=R[k]-R[k-1], using zero padding at both ends.
Suppose R is symmetric of degree 2r-1, has nonnegative coefficients,
and delta_R(k)>=1 for all 0<=k<r. For any 1<=q<=r,

    R J_q, J_q = sum_{i=0}^{q-1} x^(2i),

has the same property with r replaced by r+q-1.

Indeed its first difference at k is the sum of delta_R(k-2i).
If 0<=k<r, every summand is nonnegative and the i=0 term is
at least one. If r<=k<r+q-1, the terms i=0,...,k-r cancel
by reflection about r (delta_R(2r-z)=-delta_R(z)). The remaining
terms are nonnegative; the first remaining term has argument
2r-k-2, which is in [0,r-1] because k<=r+q-2 and q<=r.
It is therefore at least one. This is a strict version of the
existing antisymmetric_progression_nonneg proof.

In particular take R_0=U_r U_(r+1), of degree 2r-1, whose lower
first differences are exactly one. For any product T of J_q with
all q<=r, induction preserves the strict property (the center
only increases). Set M=T(1), a positive integer, and

    V = M (1+x) R_0 + eps*x^r,  eps in {-1,1}.

Then T V has nonnegative symmetric unimodal coefficients:
(1+x)T R_0 has lower first differences >=1, including the center;
the first difference of the correction eps*x^r T has absolute
value <=M, since all coefficients of T are nonnegative and <=M.
The constant coefficient is nonnegative and reflection gives the
upper half. This also proves V>=0 (take T=1 or directly use its
central coefficient). The degree of TV is 2r+deg(T).
Moreover V(-1)=eps because r will be even.

## 2. Slightly enlarged quantitative source-residual slope window

For even N=2v>=126 and p>=1 with 64p<=v+1, the existing source
shape and strong slope theorems imply

    delta_(residual N)(k) >= 3^N
    for c_N-(N+2+p) <= k < c_N.                         (S)

Here is a derivation including the quantitative constants. Let
n'=2*floor(v/2), c'=center(n'), W=n'+2, K=3^n'.
Existing strong_even supplies source shape and slopes >=K over
the lower window of width W. Subtract K times the centered
triangle of width W, leaving a symmetric unimodal polynomial.
Under the smoothing mask (1+x)^(2v-1) and substitution x^2,
the triangle becomes

    K*x^(2(c'-W)) * (1+x)^(2v-3) * U_B^2,
    B=2W+2.

The remainder has odd symmetric unimodal shape, hence contributes
nonnegative lower first differences. For k in the enlarged window,
the local triangle index z=k-2(c'-W) satisfies

    v-p <= z <= v+2W-1 = B+v-3.

The lower endpoint uses W>=v+1. The index k is positive:
the first three terms of the center sum give c_N >= 3N/2-4,
which exceeds N+2+p. Likewise W<c' by the existing center_window.

If z>=v-2, triangle_binomial_difference bounds the first
difference below by choose(2v-3,v-2). If z<v-2, z<B and
triangle_difference together with coeff_mul_uniform_low
identifies that first difference with the prefix of the
binomial coefficients through z, hence at least choose(2v-3,z).

Writing b=v-2, N_b=2v-3, every downward ratio of consecutive
binomial coefficients between b and v-p is >=1/2:
choose(N_b,j-1)/choose(N_b,j)=j/(N_b-j+1), and 3j>=N_b+1
throughout that range. There are at most p steps. The central
coefficient is at least the binomial average. In either case
the triangle first difference, before multiplication by K,
is at least 2^(2v-3-p)/(2v-2). Thus smoothing's first difference
is at least

    3^(v-1)*2^(2v-3-p)/(2v-2) >= 2*3^(2v).

For the latter inequality it suffices that
(4/3)^v >= 48(2v-2)2^p. Since (4/3)^3>2 and
64p<=v+1, v>=63, floor(v/3)-p>=floor(v/4).
And 2^floor(v/4)>=96v for v>=63 (check 63..66,
then increase by four: LHS doubles, RHS increases by <2).
These estimates give the stated inequality.

The exact residual_step has three contributions: the odd
geometric residual, the smoothing, and signedCorrection.
The geometric contribution is nondecreasing on the lower
half by geometric_residual_mono, and signedCorrection's first
difference is >=-2*amplitude(N)>=-2*2^N.
Since 3^N>=2*2^N for N>=126, the residual first difference
is at least 3^N. This proves (S); no wider inductive invariant
than the already established strong_even was assumed.

## 3. Positive absorption of one entire prefix

Let p=2^h, m>=64p, t=p*floor(m/p), a=t-1, N=2a,
c=center N, A=amplitude N, sigma=(-1)^c. Let

    T=tailFactor(m,a) = J_a T',
    q=jumpLength(a), r=q, l=2p+1, d=r+p.

We use the exact identity P_N=(1+x)R+sigma*A*x^c with
R=residual N. Since t is a positive multiple of p, q>=2p.
It is the largest jump in the tail: for i+1=t+u with
0<u<p, v2(t+u)=v2(u), so jumpLength(i)<=p.
Also q<=2t=N+2. Thus d<=N+2+p<c, and
N>=126, 64p<=N/2+1, so (S) applies.

Take M=T(1) and the template V from section 1 with
eps=(-1)^(c-d). The polynomial

    W_0 = x^(c-d) U_l V

is symmetric with explicit degree 2c, nonnegative, supported
in [c-d,c+d], and W_0(-1)=1. In particular

    S = (W_0 - sigma*x^c)/(1+x)

is an integer polynomial. By symmetry of the numerator and
reflection of the factor 1+x, S has odd reflection degree
2c-1; it is supported in [c-d,c+d-1]. (The quotient is just
the alternating partial coefficient sums.) Each coefficient
of S has absolute value <=W_0(1)+1 and each first difference
has absolute value <=2(W_0(1)+1).

We claim R-A*S still has odd symmetric unimodal nonnegative
shape. Only slopes within the central d-window can be changed
on the lower half. By (S) these have original size >=3^N.
The following elementary budget pays the entire change.

Writing u=m-t<p, the tail mass satisfies
M=q*product_{s=1}^u 2^(1+v2(s)) <= (N+2)4^u:
sum_{s<=u}v2(s)=sum_{i>=1}floor(u/2^i)<=u.
Also r<=N+2, l<=N+3, and

    W_0(1) <= l*(2*M*r*(r+1)+1)
            <= 3*(N+3)^3*M.

Since A<=2^N, it suffices that

    8*(N+3)^4*4^p <= (3/2)^N.

Indeed (3/2)^N >= 2^(N/2) for even N, and
N/2-2p >= floor(N/3), because 128p<=N+2.
For N>=126, 2^floor(N/3) >= 8*(N+3)^4:
check 126,127,128, then add three; LHS doubles and
((N+6)/(N+3))^4<2 (it is at most (9/8)^4).
This proves the budget. Outside the window the old slopes
are unchanged; the constant coefficient is unchanged because
c-d>0. Reflection and lower monotonicity give nonnegativity.

Now the signed correction is absorbed exactly:

    T P_N =
        U_(2q) [T' (R-A*S)]
        + A U_l [x^(c-d) T V].                         (A)

Expansion using (1+x)S=W_0-sigma*x^c proves (A).
The first bracket is odd symmetric unimodal by the odd geometric
closure; the second bracket is symmetric unimodal by section 1,
padding with equal numbers of zeros on both sides and scaling by A.
Both terms are centered at c_(2m) by the telescoping center
identity. Both ordinary interval lengths are >=2p.
Thus the entire prefix, **including its alternating correction**,
belongs to W(2p,2*c_(2m)).

## 4. Induct on the dyadic scale

For h=0 and n>=64, P_n=U_1 P_n has the required shape.
Assume P_j belongs to W(p,2*c_j) whenever 64p<=j.
For n>=128p, write m=floor(n/2) and t=p*floor(m/p).
Then t>=64p, and the exact source split is

    P_n = tailFactor(m,t-1)*P_(2(t-1))
        + sum_{j=t}^m tailFactor(m,j)*(1+x)^(2j)*P_j(x^2).

The prefix belongs to W(2p,2*c_n) by (A). Each other term
does so by wide_lift and the induction hypothesis because
j>=t>=64p. The cone is closed under sums. This proves the
stated all-index cone membership mathematically, and hence
the central linear-band log-concavity result.

## 5. Independent exact screening

Python integer arithmetic tested the actual prefix identity (A),
the full shape of TV and R-A*S, and exact coefficient equality
of the two positive terms, for every m=64..256 and every
p=2^h with 64p<=m: **323 cases, no failures**.
This includes the largest last jumps at powers of two,
where the previous positive zero-path construction gave
the largest error/core ratios.

The reproducible script is attached as a separate Markdown
research note (not a compile-time script). The mathematical
proof above is independent of the finite screening.

## Remaining work

The proof uses the established main-branch strong shape,
slope, residual, and unrolled recurrence results. The new
parts to formalize are strict progression transfer, extended
slope window (S), the centered template quotient shape and
budget, the exact positive prefix identity (A), and the final
dyadic induction. The companion Lean candidate proves some
of these pieces and defines an explicit prefix certificate.

This is not a terminal theorem for RevisedConjecture7:
the central band is only part of the unrestricted index
range. Lean kernel verification is still required; local
Lean/lake/gh and a working clone are unavailable in this
session. No protected source changed.
