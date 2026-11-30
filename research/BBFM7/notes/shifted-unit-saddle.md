# Shifted unit saddle removes the astronomical low-index row threshold

Root #1; related #35, #76, #86, #105, #126, #139, #142, #143.
Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Independent mathematical partial proof candidate and executed exact arithmetic.
Not an analytic Lean theorem or terminal proof/refutation.

## 1. Results and new mechanism

Write P_m=numB(2m), c=center(2m), C_m=core m as in the exact
positive-core identity of #86, P_m=zeroBlock(2m)+(1+X)^2 C_m.
Use F=P_m, (1+X)C_m or C_m. At z in (0,1), the full-path
reference mean and variance are

    mu(z)=sum_i 2m_i w_i p_i,
    V(z)=sum_i 2m_i w_i^2 Q_i,
    w_i=2^i, m_i=floor(m/w_i), p_i=z^w_i/(1+z^w_i),
    Q_i=p_i(1-p_i).

The following uses a SHIFTED reference saddle k=mu(z)-1, not
k=mu(z) as in #139/#143. Put N=m*z. For every

    m>=2^18, 15<=N<=65538, k=mu(z)-1 an integer,

the actual coefficient triple has positive middle and

    1-F[k-1]F[k+1]/F[k]^2 >= 1/(32V) >= 1/(32m^2).       (T)

There is no inductive PC/LC, mixed-slope or reverse-variation
assumption. This is a direct positive-core result. The mechanism
is the exact top-lag CENTERED second moment bound

    E[(2(p_0-p_1) l_0-1)^2] <= 1.                      (CM)

A usual triangle inequality on the uncentered mean deficit loses
the cancellation of its first and second moments and would require
a substantially higher effective count. Paying the remaining
higher-stride deficit by sharp deterministic/lag moment caps
and using STRATIFIED unit-bit damping on the rare paths gives a
small effective count threshold even when z tends to zero.

The independent cubic-edge argument of #139 can also be sharpened
by retaining the exact geometric ratio 2m/(m-1) in its upper
envelope. We give the margin >=1/(4(k+2)) under
m-1>=8(k+2)^3, rather than the earlier constant 32 and stronger
1/(2(k+2)) margin. Combined at the mathematical level with #143,
this proves positive-core relative margin >=1/(32m^2) throughout

    0<=k<=c-17m, for every m>=2^18,

and its reflection about c-1. Using #142 as well improves this
to c-13m for m>=2^19. These combined conclusions explicitly depend
on the other NOT YET LEAN-FORMALIZED analytic arguments. Our shifted
saddle result is independent of their unproved curvature conclusions.

The former large-tilt/fixed-index connection in #143 needed
m>=1+32(2^18+2)^3, about 2^59; #139/#142 used a still larger
threshold. Reducing this to 2^18 (or 2^19 for the 13m band) is
the principal benefit here. The central shoulders and actual finite
rows are not solved. Even 262144 rows would be an expensive finite
check. This does not establish a terminal theorem or the original
reverse-variation sufficient condition.

## 2. Exact centered lag moment

The actual path expansion follows by iteration of the verified
#105 two-level identity: j_(i+1)<=floor(j_i/2), 0<=j_i<=m_i,
l_i=m_i-j_i. The level polynomial is
(1+X^w_i)^(2m_i-2l_i)(1+X^(2w_i))^l_i.
For the positive core and its first Bernoulli convolution
restrict j_0>=1 and delete q=2 or q=1 unit bits; for P_m use
all paths and q=0. The excluded unique zero path is the
zeroBlock polynomial. The normalized tilted path weight is
proportional to prod_i r_i^l_i, r_i=1-2Q_i. Deletion multiplies
all valid weights by the same factor.

Conditional on earlier choices, the future completion weight
is antitone in l_i. The excess e_i over the minimal allowed lag
has tail <=r_i^s by shifting the numerator; the minimum at the
next level is <=(l_(i-1)+1)/2. At i=0 the minimum is 0, and
the top cap may be truncated to m-1 without changing the tail
argument.

More precisely for the top lag L=l_0, if T(s)=Pr(L>=s), then

    T(s+h)<=r^h T(s), r=r_0, s,h>=0.

Indeed shift each summand of the upper tail down by h, using
the antitone continuation and truncation. Consequently

    E L = sum_(s>=1) T(s),
    E L^2 = E L + 2 sum_(s>=1) sum_(h>=1) T(s+h)
           <= (1+r)/(1-r) E L.

Let a=2(p_0-p_1), where p_1=z^2/(1+z^2). Direct algebra gives

    2(1-r)-a(1+r)
        = 4 z^2 (2z^2+z+1)/((1+z)^3(1+z^2)) >=0.

Thus a^2 E L^2<=2 a E L, proving (CM), including the degenerate
distribution concentrated at zero. We never assume E L is large,
nor that the geometric comparison is an exact distribution.

For higher levels use the sharper moment inequalities from #143,
whose elementary derivation is included here. The geometric tail
of the excess e gives E[p e]<=1/2 and E[(p e)^2]<=3/4,
because r=1-2p(1-p) and

    (1-r)/2-p r=p^2(1-2p),
    3(1-p)^2-r(1+r)=(1-2p)(1+2p-3p^2+2p^3).

For 0<=p<=1/2 both are nonnegative. Minkowski and the lag recursion
give E[p_i l_i]<=3/2 and ||p_i l_i||_2<=9/4; at i=0 the norm
is <=7/8 and the mean <=1/2. For i>=1 use
p_i/p_(i-1)=x(1+x)/(1+x^2)<=5x/4 where x=z^(w_i/2).
Hence

    ||p_i l_i||_2 <= 7/8+(45/32)z^(w_i/2)+z^w_i/2.       (L)

These are unconditional tilted moments of the actual families.

## 3. Coupled interval bounds on the exact conditional mean and variance

Fix a real closed interval n<=N<=u, within [15,65538].
Write m0=2^18, Z=u/m0, so z<=Z<=65538/262144< 1/3.
For a=0,1,2,3 set the rational bounds

    tail_a=8^a Z^7/(1-2^a Z^8),
    S_a=2^a Z+4^a Z^3+tail_a.

These upper bound the dyadic sums of w^a z^(w-1) for w>=8
and w>=2, respectively. Each consecutive dyadic term beyond
w=8 has ratio <=2^a Z^8<1. We use the actual coupling
z=N/m, not independent worst cases N and z.

The reference variance has

    v N <= V <= 2 N(1+S_1), v=2/(1+Z)^2;  V<=m^2.     (V)

The unit contribution is 2m Q_0, exactly 2N/(1+z)^2.
For the upper bound use m_i<=m/w_i, Q_i<=z^w_i.
The final bound follows from Q_i<=1/4 and sum_i w_i<2m.
In particular V>=v n> 19.

For each actual path let mu_j,V_j be the mean/variance after
deleting q<=2 units. At k=mu-1,

    mu_j-k = 1 - 2(p_0-p_1)l_0
              - sum_(i>=1) 2w_i(p_i-p_(i+1))l_i - q p_0.

By (CM), Minkowski, and (L), the L2 norm of this shift is <=D,
where

    D=1+2Z + sum_(w=2,4) min(
           2w(7/8+(45/32)Z^(w/2)+Z^w/2), 2u Z^(w-1))
           + 2u tail_0.

The deterministic cap follows from l_i<=m/w_i, giving
2w p_i l_i<=2N z^(w-1). All omitted large strides are charged
with this deterministic tail.

Similarly, replacing two stride-w bits by one stride-2w bit
changes their variance by w^2(4Q_(i+1)-2Q_i).
For every x=z^w<=Z<=65538/262144, Q_(i+1)/Q_i
=x(1+x)^2/(1+x^2)^2<=Z(1+Z)^2<1/2.
Thus the absolute difference is <=2w^2 p_i l_i.
At the top E[p_0 l_0]<=1/2. With deletion cost <=2Z,

    E|V_j-V| <= Dv,
    Dv=1+2Z+sum_(w=2,4) min(3w^2,2u*w*Z^(w-1))
                +2u tail_1.

For B_r=sum of p times stride^r over the actual individual bits,
unit count<=2m, and nonunit bit count<=4m/w
(including a possible final extra stride), give

    B_3 <= N J_3, J_3=2+4 S_2,
    B_4 <= N J_4, J_4=2+4 S_3.

These estimates hold on every path, independent of the cap.

## 4. Unit reserve and stratified rare-path payment

Set f=1/6. A good path has l_0<=f*m; the probability of its
complement is at most exp(-2 f N/(1+Z)^2), using r_0=1-2Q_0
and the top tail. On a good path there are at least
2m(1-f)-2 unit bits after the q deletions. Even omitting any
two individual bits leaves at least 2m(1-f)-4 unit bits.
Their reference variance fraction is at least

    R/(1+(1+Z)^2 S_1), R=1-f-2/m0.

For |theta|<=1 the Bernoulli modulus inequality and
sin(theta/2)>=23|theta|/48 yield deterministic damping
exp(-d s^2), s=theta sqrt(V), with

    d=2(23/48)^2 R/(1+(1+Z)^2 S_1).

This remains true if centered factors are replaced by their real
parts or their matching Gaussian factors; it holds after two
omissions. The same reserve bounds below both V and V_j,
so the Gaussian variance mean-value comparison retains the
same damping.

Do NOT discard every bad path by a constant. Split them into
three disjoint strata:

    f*m<l_0<=m/2,   m/2<l_0<=3m/4,   l_0>3m/4.

Their probabilities are respectively <=e1,e2,e3, where

    e1=exp(-2f n/(1+Z)^2),
    e2=exp(-n/(1+Z)^2),
    e3=exp(-3n/(2(1+Z)^2)).

For the first two strata the retained unit bit counts are >=m-2
and >=m/2-2. On the ENTIRE lattice Fourier interval |theta|<=pi,
sin(|theta|/2)>=|theta|/pi and pi^2<10. Using the reference
variance bound in terms of 2m Q_0 (as in the reserve above) gives
actual modulus <=exp(-d1*s^2) and <=exp(-d2*s^2), with

    d1=(1-2/m0)/(10(1+(1+Z)^2 S_1)),
    d2=(1/2-2/m0)/(10(1+(1+Z)^2 S_1)).

The last stratum is charged by its entire probability on the
finite scaled interval; no damping claim is needed for it.
The reference Gaussian on the whole bad event costs at most
e1 times its full integrals, each <2 for the two weights 1,s^2.

For high frequency 1<=|theta|<=pi the good paths retain
2m(1-f)-2 unit bits. Since sin^2(theta/2)>=(23/48)^2,

    modulus <= exp(-2(2(1-f)-2/m0)(23/48)^2*n/(1+Z)^2)
            = e_high.

Thus with Smax=(22/7)sqrt(2u(1+S_1)), Vmin=v*n, the high
good-path integral at weight s^r is <=e_high Smax^(r+1)/(r+1).
The worst remaining bad stratum is charged similarly by e3.
The lower two strata integrate their Gaussian envelopes on the
whole positive half-line. No rare-event bound is multiplied
by an arbitrarily long unscaled interval.

## 5. Real Fourier error and exact rational calculation

For h(j)=z^j F[j]/F(z) the conditional tilted law is a sum of
independent Bernoulli bits. Center the bit b at its conditional
mean and denote its complex factor f_b, variance v_b. Taylor gives

    |Im f_b|<=p_b w_b^3 |theta|^3/6,
    |Re f_b-exp(-v_b theta^2/2)|<=p_b w_b^4 theta^4/6.

For the second, use the cosine remainder and
0<=e^(-x)-(1-x)<=x^2/2 (v_b^2<=p_b w_b^4).
Telescoping product f_b against product Re f_b charges the real
part error in pairs of imaginary factors (telescope the imaginary
part of each preceding product once more); all terms omit at
most two factors, retaining the reserve in section 4. A single
telescope bounds the imaginary part. Rotating by exp(i theta
(mu_j-k)) costs half its squared phase and the cross with the
imaginary bound. Comparing the real product to the matching
Gaussian and then its variance to V costs the remaining two terms.
Together the absolute real-part difference from exp(-s^2/2) on
good paths is bounded by

    exp(-d s^2) [
      (|mu_j-k||theta|+B_3 |theta|^3/6)^2/2
      + B_4 theta^4/6 + |V_j-V|theta^2/2 ].

Take expectation, expand the square without doubling the two
square terms, use Cauchy-Schwarz for its cross term, and the bounds
of section 3. The good error is bounded by exp(-d s^2)
times c2 s^2+c4 s^4+c6 s^6, with

    c2=(D^2+Dv)/(2 v n),
    c4=(D J_3+J_4)/(6 v^2 n),
    c6=J_3^2/(72 v^3 n).

Here B_3,B_4 scale with the same actual N, and V>=v N;
therefore no erroneous use of the upper N endpoint in a numerator
and the lower endpoint in the same normalized factor is needed.

Put I(d,r)=integral_0^infinity s^r exp(-d s^2) ds for even r.
I(d,0)=sqrt(pi/(4d)), and I(d,r)=(r-1)/(2d) I(d,r-2).
At weights r=0,2 the absolute errors of the two real Fourier
integrals relative to g=sqrt(pi/2) are consequently bounded by

    c2 I(d,r+2)+c4 I(d,r+4)+c6 I(d,r+6)
    + e1 (I(d1,r)+2) + e2 I(d2,r)
    + (e3+e_high) Smax^(r+1)/(r+1)
    + exp(-Vmin/4) (2 if r=0 else 4)
    + (0 if r=0 else 1/(2 Vmin)).

The next-to-last term covers the Gaussian reference outside
|theta|<=1 by splitting its exponent into two halves; the last
term pays the lattice second-difference multiplier replacement
|2V(1-cos(s/sqrt V))-s^2|<=s^4/(12V), whose integrated Gaussian
cost is 3g/(12V)<1/(2V).

The companion exact arithmetic code partitions [15,65538] into
147 closed rational intervals [n,u], u=min(65538,n+max(1,floor(n/16))).
It evaluates the above bounds using rational square-root upper
enclosures, pi<22/7, and rational exponential upper bounds. For
0<=x<64 use a 64-term positive exponential series at the
downward-rounded x on a 1/256 grid and take its reciprocal.
For x>=64 use (10/27)^min(128,floor(x)), valid since e>27/10.
No floating-point value is used in the inequalities.

Executed maximum error upper bounds:

    r=0: 0.20045524990579483 < 21/100
    r=2: 1.1299655445494532 < 113/100

Both maxima occur in the first interval. These are checks of
continuous parameter boxes covering every real N and every
integer m>=m0, not a finite sample of large rows.

## 6. Curvature at the SHIFTED saddle

Lattice Fourier inversion (use conjugate symmetry to integrate
the real part over the positive half) gives
b'=pi sqrt(V) h(k) and
d'=pi V^(3/2)(2h(k)-h(k-1)-h(k+1))
as the two integrals estimated in section 5. The reference
Gaussian integrals are both g=sqrt(pi/2)>6/5.
Thus b'>0, and

    b'/21 <= d' <= 3b'.

Indeed (g-113/100)/(g+21/100)>=7/141>1/21, and
(g+113/100)/(g-21/100)<3 for g>6/5.
Put t=(2h(k)-h(k-1)-h(k+1))/h(k).
Then 1/(21V)<=t<=3/V<=1. Since all coefficients in the
actual positive family are nonnegative, AM-GM implies

    1-h(k-1)h(k+1)/h(k)^2 >= t-t^2/4
                                  >=1/(28V)>=1/(32V).

Exponential untilting cancels exactly in this Turan ratio.
This proves (T) at every integer shifted saddle in its domain.
There is no need to establish the sign of the literal reverse
Bernoulli gap or an independent mixed-slope condition.

## 7. Sharper elementary cubic edge for the actual core

Use the positive-core unrolling and exact binomial moment
comparison of #139 (derived from the verified #105 generic
moment lemmas). For clarity, put M=m-1, K=k+2, t=K^2/M,
and monotone weight w(s)=b(s+1). The source core is the sum
over j=1..m of
tailFactor(m,j) (1+X)^(2j-2) numB(j)(X^2).
Each even-variable factor has constant b(j) and degree-l
coefficient <=b(j)(2m)^l: each literal partition term has at
most 2j elementary dyadic 0/1 factors, and the tail adds
m-j 0/1 factors. Count degree-l choices by the number of
words of length l over the available factors (each weak
composition yields at least one word).
Writing L_r,S_r for leading/scaled binomial moments with
parameter M, the exact inequalities for r<=k+1 are

    S_r<=L_r<=C_m[r]<=sum_l (2m)^l L_(r-2l).

The #105 leadingMoment_upper gives (1-t/2)L_r<=S_r, and
moment_drop_bound gives S_(r-2l)<=S_r (K/M)^(2l).
The resulting geometric ratio is y=(2m/M)*t, not 4t.
For M>=4, y<=5t/2. Thus when t is small,

    (1-3t) C_m[r] <= (1-t/2)(1-y) C_m[r] <= S_r.

The verified scaledMoment_margin gives S_(k-1) S_(k+1)
<=(1-1/K) S_k^2 and S_k>0. For M>=8K^3, all the
generic moment hypotheses hold (2r<=M, t<=1/(8K)), and

    (1-3t)^2(1-1/(4K)) >=1-6t-1/(4K)>=1-1/K.

This proves for the actual core

    m-1>=8(k+2)^3, k>=1
    => normalized Turan margin >=1/(4(k+2)).

This uses no smaller-source LC/PC; it is the same source
envelope mechanism as #139 with its actual geometric ratio
retained. It is used only to connect the first 29 indices.
In particular 1+8*31^3<2^18. At k=0 and outside the positive
support the Margin inequality follows from nonnegativity and
zero extension (at outside indices one of the neighbors is zero).

## 8. Actual index coverage and remaining obligations

For m>=2^18, mu(z) is continuous strictly increasing for 0<z<1;
mu(15/m)<=30/(1-15/m)<31. The lower shifted endpoint is
therefore less than 30. At the upper endpoint, let N=m z.
The derivative of mu with respect to N is V/N, at least
2/(1+z)^2>1 on [65536,65538]. Consequently

    mu(65538/m)-1 > mu(65536/m).

The shifted interval therefore overlaps the unshifted
#143 saddle interval, with no integer indexing gap. The
cubic edge covers k=1..29, and k=0 is trivial.

At the paper level, #143 gives the unshifted margin for
lambda in [65536/m,log(m/65536)], since m>=4*65536.
Here z=exp(-lambda). At the small-lambda endpoint the
deficit from the center is <=17m (the low dyadic levels
contribute <=m and the remaining at most 16 levels <=m each).
Thus (T) + the cubic edge + #143 cover 0<=k<=c-17m, for
every m>=2^18, with relative core margin >=1/(32m^2).
By the exact positive path symmetry the upper counterpart
is reflected about c-1.

For m>=2^19 use instead lambda in
[4096/m,log(m/65536)]. At lambda<=1/8, #142 covers
4096<=m lambda<=2^21 and #143 the larger values. At
1/8<=lambda<=1 we have m lambda>=65536, and at lambda>=1
we have m exp(-lambda)>=65536. Thus no uncovered
effective-count interval occurs. The same elementary
deficit estimate gives 13m in place of 17m.
This is the actual c-13m noncentral core margin at a
finite row threshold of 2^19 rather than #142's 2^74-scale
threshold. Only this combination uses #142/#143's
unformalized analytic theorems.

The central shoulder is still not closed, even after
concurrent #141/#144's improvements. The finite threshold
has been reduced drastically, but no finite check through
2^18 or 2^19 was executed or claimed. Positive-core margin
must hold over ALL indices to invoke the terminal reduction.
The sharp centered moment may also be useful for a lower
threshold at smaller m, but the present proof does not claim
that domain. This does not independently settle PC,
mixed slope or negative variation.

## 9. Evidence and verification

The companion exact code executes the 147 continuous
parameter boxes and 15,790 exact scalar/actual top tilted
lag moment and tail checks. These finite diagnostics are
not themselves a kernel proof of the probabilistic or
Fourier theorem. The new Lean candidate module records
the elementary centered shift inequality and scalar
margin payment; the key finite-sum, analytic and source
assembly remains to be formalized.

Local Lean/lake/gh absent, direct git DNS failed; used
GitHub connector for board and branch operations.
No existing/protected source changed. Initial numerical
diagnostics were run before registering the claim; board
and main were rechecked before publication.
The required pinned command remains
python3 scripts/check_research.py --base origin/main.
A green CI for the scalar helpers is not a proof of (T).
Keep #1 and #76 open.
