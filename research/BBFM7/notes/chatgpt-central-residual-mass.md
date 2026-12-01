# A growing central band of first-residual ordinary concavity

Status: mathematical derivation; Lean candidates committed but not yet kernel checked. No terminal theorem. Related to #76 and dependent on the even-mask central curvature lemma from #81.

Write P_m = numB(2m), c_m = center(2m), R_m = residual(2m),
A_m = P_m(-1), M_m = P_m(1), and D(f,k)=2f_k-f_{k-1}-f_{k+1}.
The target obtained below is

    D(R_m, c_m-1-u) >= 0
    (m >= 1024, u >= 0, 64 (u+1)^2 <= m).

Thus every power-concavity inequality with parameter p>=1 holds there, with the
symmetric counterpart on the upper half. This avoids the reverse-variation
condition on this region. The band grows without bound, although it is much
narrower than the full coefficient support.

## 1. Exact normalized mass

The established recurrence is P_m = J_{m-1} P_{m-1}
+ (1+x)^(2m) P_floor(m/2)(x^2). J_{m-1}(1)=J_{m-1}(-1)
is 2 lowbit(m). The even and odd jump identities give
A_{2h}=2^(2h) A_h, A_{2h+1}=2^(2h+1) A_h, by induction from A_0=1.
In particular A_m>0, A_m<=4^m, and W_m=M_m/A_m satisfies exactly

    W_0=1, W_m=W_{m-1}+2^m W_floor(m/2).

Induction proves W_m<=5^m: for even m=2h>=2 use
20^h<=20*25^(h-1), and for odd m=2h+1 use 2*20^h<=4*25^h.
These are precisely 2^m 5^floor(m/2)<=4*5^(m-1).

Let F_{m,j} be the product of jumps from j to m-1 times P_j.
Its total coefficient mass is exactly A_m W_j<=A_m 5^j.
This controls the whole low prefix, not its individual parity-sensitive blocks.

## 2. Residual decomposition and low-prefix error

Put j=floor(m/2). Let B_{m,i} be sourceBlock(m,i)/(1+x) for i>j,
i.e. the tail jumps times (1+x)^(2i-1) numB(i)(x^2).
Then

    R_m = E + sum_{i=j+1}^m B_{m,i}
    (1+x) E = F_{m,j} - (-1)^c_m A_m x^c_m.

For k<c_m the coefficients of E are alternating partial sums of F_{m,j}.
All coefficients of F are nonnegative, hence |E_k|<=A_m 5^j.
Consequently D(E,k)>=-4 A_m 5^j if 1<=k and k+1<c_m.

## 3. Every high residual block has nonnegative central curvature

Use t=floor(m/8). For i>j, reserve (1+x)^(2t+1) in B_{m,i}.
There remain r=2i-1-(2t+1)>=m-i+1 Bernoulli factors. Pair one with each
tail jump, converting the gapped jump into an ordinary uniform interval.
At least one factor remains to fill gaps in numB(i)(x^2).
The remaining polynomial has nonnegative, symmetric, unimodal coefficients,
of even degree 2(c_m-1-t). (This is maskedBlock_shape.)

For an even-centered symmetric unimodal core H, the verified even-mask
central lemma in #81 gives nonnegative D((1+x)^(2t)H,d+t-v)
when 2(2v-1)^2<=t+1. The exact identity

    D((1+x)G,k)=D(G,k)+D(G,k-1)

therefore gives the odd-mask lemma at k=d+t-u if 8(u+1)^2<=t+1.
The assumed 64(u+1)^2<=m implies this condition. All high blocks
contribute nonnegative curvature independently of each other.

## 4. Strict margin from the top block (remaining formalization)

Let P=numB(m), a=center(m), d=2a+1 and Q=(1+x)^2 P(x^2).
It has nonnegative symmetric unimodal coefficients, degree 2d, and

    Q_d-Q_{d-1}=P_a-P_{a-1} >= K=3^(m-1).

The last inequality follows from the existing strong_even central slope
bound at index 2*floor(m/2), the odd-index source identity and monotonicity
of powers of 3. Since K does not exceed the central increment,
Q'=Q-K x^d is also nonnegative, symmetric and unimodal.

For the top residual block B=(1+x)^(2m-1) P(x^2) put t=m-2.
Then B=(1+x)^(2t+1)Q. The odd-mask lemma applies to Q' in the same band;
the monomial contribution gives, at k=c_m-1-u=d+t-u,

    D(B,k) >= K D((1+x)^(2t+1), t-u)
           >= K D((1+x)^(2t), t-u).

The second inequality uses nonnegativity of the even curvature at t-u-1.
For n=2t and l=t-u the direct binomial ratio calculation gives

    ((t+1)^2-u^2) D((1+x)^(2t),l)
      = (2(t+1)-4u^2) choose(2t,l).

Under the band hypotheses the multiplier on the left is positive and at
most (t+1)^2, and the multiplier on the right is at least t+1.
Also choose(2t,t-u)>=choose(2(t-u),t-u)>=4^(t-u)/(2(t-u)+1),
by monotonicity in the upper argument and the maximum coefficient
being at least the average of all coefficients. Thus

    D(B,k) >= 3^(m-1) * 4^(m-2-u)/(2m^2).

This exceeds or equals 4 A_m 5^j. Indeed, h=floor(m/2)>=512 and h>=8u.
Since 4*5^8<=6^8, 4^u 5^h<=6^h. For h>=512,

    9^h >= 384(2h+1)^2 6^h.

Prove by induction: the base is an exact integer inequality and the step
follows from 2(2h+3)^2<=3(2h+1)^2. Since m<=2h+1,
3^(m-1)>=9^h/3>=128m^2 6^h>=128m^2 4^u 5^h.
Combining this with A_m<=4^m proves the claimed margin, with room to spare.

## 5. Consequences and outstanding goals

For u>=1, add the lower prefix curvature estimate, the nonnegative upper
block estimates, and the top block margin. For u=0, the central pair of
R_m has equal coefficients by odd-degree symmetry and the preceding
coefficient is no larger by the established residual shape. Hence its
ordinary curvature is nonnegative as well.

Ordinary concavity of a nonnegative triple (a,b,c) implies b^2>=ac.
For p>=1 the power-concavity expression is
(p-1)(b^2-ac)+b(2b-a-c), so it too is nonnegative.

This is a mathematical derivation of an unbounded central band, not a
Lean-certified theorem. The three candidate modules cover steps 1–3
and the assembly conditional on the strict top margin. Step 4 still
needs formalization and the whole chain needs CI. The residual away from
this band and the mixed recurrence slope inequality remain unresolved.
Do not interpret this as a proof or refutation of RevisedConjecture7.
