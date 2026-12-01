# Quadratic edge and low-row saddle bridge

Root #1. Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Related #86, #105, #126, #139, #142, #143, #147, #148, #149.
Status: mathematical partial-proof candidate with exact rational certificates,
not a kernel-certified source theorem. The accompanying Lean module contains
only algebraic support. In particular the outer prefix bound is not a
complete proof of the conjecture and depends on other unformalized results.

## 1. New statements

Let P_m=numB(2m), C_m be the positive core from #86, and c be the
center of P_m. Set M=m-1. The new edge argument gives

    k>=11, M>=4(k+2)^2
      => C_m[k]>0,
         1-C_m[k-1] C_m[k+1]/C_m[k]^2 >= 1/(32(k+1)),

with 1/(4(k+1)) in place of 1/(32(k+1)) for k>=12.
This is quadratic, not the cubic scaling of the earlier edge envelope.
The neighboring ratios are transported jointly, so the perturbation
does not have to be smaller than the entire order-1/k Turan margin.

The direct large-tilt theorem is proposed for F=P_m, C_m, or (1+X)C_m:

    m>=8192, 0<z<=1/3, 15<=N=mz<=65538,
    k=mu(z)-1 integral
      => F[k]>0, 1-F[k-1] F[k+1]/F[k]^2 >= 1/(60 V).

The new moderate-tilt theorem is proposed for the same three polynomials:

    8192<=m<=2^20, 1/3<=z<=8/9,
    k=mu(z)-4/(1-z) integral
      => F[k]>0, 1-F[k-1] F[k+1]/F[k]^2 >= 1/(60 V).

Here mu,V are the full-path reference mean/variance, not the moments
of F. Neither proof assumes any lower-row log-concavity, mixed-slope
inequality, power concavity, or residual estimate. In combination with
the mathematical candidates in #142/#143/#148/#149, these close the
entire outer core prefix 0<=k<=c-(19/2)m at m>=8192 (and reflection
about c-1). This is a reduction by 64 of the outer-region row threshold
2^19 in #149's concurrent update. It is NOT a reduction of the cutoff
for all indices: the central/shoulder coverage has its own thresholds.

## 2. Exact quadratic edge

Use the literal nonnegative block expansion from #86/#105:

    C_m[r] = sum_{s=0..M,l>=0} h_{s,l} choose(2s,r-2l),

where h is the coefficient of the even-variable factor of block j=s+1
after undoing the even dilation. The constant is w(s)=b(s+1), positive
and nondecreasing. As in #148, each summand of that factor is a product
of at most 2m polynomials with nonnegative 0/1 coefficients and constant
one. The number of assignments of exponents of sum l is at most
(2m)^l: inject each weak composition into a sorted word of length l.
Thus 0<=h_{s,l}<=(2m)^l w(s), and h_{s,0}=w(s).

Define L_r=sum_s w(s) choose(2s,r). In the probability law proportional
to these summands, D=M-s obeys

    Pr(D>=d) <= (1-d/M)^r        (0<=d<=M).

Indeed translate every s<=M-d to s+d. The weight increases, while the
ratio of the two binomial coefficients is at most (s/(s+d))^r
(by their falling factorial products, with zero terms discarded).
Then s/(s+d)<=(M-d)/M. The shifted set is a subset of all summands.
For r=0 use the trivial tail bound 1, including endpoint conventions.
Integrating the survival bound for D/M gives first and second moments
at most 1/(r+1) and 2/((r+1)(r+2)), respectively. At r=0 the first
moment is also at most 1/2 by pairing s with M-s and monotonicity.

Consequently L_1>=M L_0, and for 2<=r<=k+1:

    L_r/L_(r-1) >= (2M/r)(1-1/r-(r-1)/(2M)).

This is the expectation of (2s-r+1)/r under leading index r-1.
All L_r in use are positive since r<=2M. For all r=1..k+1,
the reverse ratio is at most R=101(k+2)/(198 M). To verify, for
r>=2 its bound is r^2/[2M(r-1)(1-r/(2M))]; r^2/(r-1) increases
for r>=2 and is at most k+2+1/k, and
(1+1/143)/(1-12/(8*169))<=101/99 for k>=11. The r=1 bound
1/M is smaller. Since M>=4(k+2)^2>=676, y=2m R^2<=Y=2/15.
The contribution of each l slice of C_m[r], r<=k+1, is
at most (2m)^l L_(r-2l)<=Y^l L_r. In particular

    L_r <= C_m[r] <= L_r/(1-Y).

Now take the true joint (s,l) probability law at index k-1.
Put h=k-2l (>=1) and U=(k/h)(s/M-(h-1)/(2M)).
This is nonnegative on its support. The forward coefficient ratio in
that slice is (2M/k)U. At the next step the product of the two
forward ratios is at most (2M/k)^2 * k/(k+1) * U^2:
the exact factor h/(h+1) is <=k/(k+1), and the numerator of the
second forward factor decreases by one. When there is no remaining
success the product is zero. At k or k+1 new l slices can enter.
Discard them in the lower bound at k, but pay them explicitly at
k+1. Since L_(k+1)/L_(k-1)<=(2M/k)^2 by the pointwise upper
forward ratios, with B=Y^floor((k+1)/2)/(1-Y) we get

    C[k]   >= C[k-1] (2M/k) E U,
    C[k+1] <= C[k-1] (2M/k)^2 [k/(k+1) E U^2+B].

Set a=1/(8k). On l=0 the joint law is the leading law with mass
L_(k-1)/C[k-1]>=1-Y. Therefore E U>=A=(1-Y)(1-1/k-a)>0.
To bound variance use E[(U-1)^2], dropping the negative cross
term between 2l/k and D/M+(h-1)/(2M). Dominate every l slice by
(2m)^l times the leading law at h-1. Its total relative mass is
at most Y^l; (h-1)/(2M)<=a. The moment bounds above give

    Var U <= W =
        sum_{l=0..floor((k-1)/2)}
        Y^l [2/(h(h+1))+2a/h+a^2+4l^2/k^2] / (1-2l/k)^2.

Combining the ratios proves the normalized Turan lower bound

    (1 - (k W + (k+1)B)/A^2)/(k+1).

The exact scalar certificate checks k=11..127, with numerator
>=1/32, and >=1/4 for k>=12. Its minimum is >0.03573 at k=11.
For k>=128, split l<=k/4, where the summand is at most
Y^l(35+16l^2)/k^2, and l>k/4, where it is at most 3k^2Y^l.
The first sum is <45/k^2 by the geometric second-moment sum.
With b=floor(k/4)>=32 the second is <=1/k^2 because
3[4(b+1)]^4 Y^(b+1)/(1-Y)<=1, verified at b=32 and decreasing
by ratio Y((b+2)/(b+1))^4<1. Also B<=1/k^2, A>=5/6.
Thus the variance+boundary payment is <= (48/k)*(36/25)<=0.54.
This proves the proposed edge estimate uniformly for unbounded m,k.
The code additionally checks 147356 actual coefficient positions with
m<=8192 using the exact recurrence, not as an inference to infinity.

## 3. Actual tilted path law

Use the iterated #105 identity also used in #139/#143/#147/#149.
At strides w_i=2^i, m_i=floor(m/w_i), the paths have
0<=j_i<=m_i and j_(i+1)<=floor(j_i/2); l_i=m_i-j_i.
The path polynomial has 2(m_i-l_i) Bernoulli factors at stride w_i,
and l_i at stride 2w_i. For C_m and (1+X)C_m exclude j_0=0 and
delete q=2 or q=1 unit factors, respectively. For P_m take q=0.
Tilt by z. Define p_i=z^w_i/(1+z^w_i), v_i=p_i(1-p_i),
r_i=1-2v_i and reference mu=sum 2m_i w_i p_i,
V=sum 2m_i w_i^2 v_i<=m^2.
The tilted weights of paths are proportional to prod r_i^l_i.
Antitonicity of the remaining completion weight gives the conditional
geometric tail for excess e_i over the minimum lag:
Pr(e_i>=s | past)<=r_i^s, l_i<= (l_(i-1)+1)/2+e_i.
Use l_0=e_0. These bounds still apply after truncating l_0<=m-1.
The path mean mu_j and variance V_j satisfy the exact identities

    mu-mu_j = q*p_0 + sum_i 2w_i(p_i-p_(i+1))*l_i >=0,
    V_j-V = -q*v_0 + sum_i w_i^2(4v_(i+1)-2v_i)*l_i.

For X_i=p_i l_i, conditional geometric moments give
E[p_i e_i]<=1/2, ||p_i e_i||_2<=sqrt(3/4)<=7/8
(the inequalities are in #143). Hence EX_i<=3/2, and sharper
recursive bounds are obtained by starting at 1/2,7/8 at i=0
and using X_i<=rho_i X_(i-1)+p_i/2+p_i e_i with
rho_i=p_i/(2p_(i-1)). Also X_i<=m_i p_i.

## 4. Fourier estimates, with exact variance-scaled Taylor budgets

For a centered Bernoulli at stride w, variance v before the stride
factor, its characteristic function phi has

    |Im phi(theta)| <= w^3 v(1-2v)|theta|^3/6,
    |Re phi(theta)-exp(-w^2 v theta^2/2)| <= w^4 v theta^4/24.

These follow from the real Taylor remainders, the exact third absolute
and fourth centered moments v(1-2v), v(1-3v), and v<=1/4. The latter
bound holds by putting both real and Gaussian remainders above
1-w^2 v theta^2/2, with upper bounds w^4 v(1-3v)theta^4/24 and
w^4 v^2 theta^4/8. In particular there is no need to bound the
Gaussian and Bernoulli remainders by a sum of separate crude constants.

Use |phi|<=exp(-2v sin^2(w theta/2)). For a product of actual,
real-part, and Gaussian factors (up to two omitted factors), a
common lower retained damping d at s=theta sqrt(V) gives
the following errors by pair telescoping as in #139/#149.
For conditional phase delta=mu_j-k, and B3/B4 the path sums of
w^3 v(1-2v) and w^4 v, compare the real characteristic function
to a Gaussian of reference variance V and center k. Its error on
paths satisfying the retained damping bound is at most

    exp(-d s^2) * [
      (|delta theta|+B3 |theta|^3/6)^2/2
      +B4 theta^4/24 + |V_j-V|theta^2/2 ].

For Gaussian variance replacement both ends and intermediate variances
retain the same damping. The phase-square term follows from
1-cos(x)<=x^2/2, and the cross term from |sin(x)|<=|x|.
Each imaginary-pair term has two factors omitted. If one instead
compares to the conditional Gaussian exp(i delta theta-V_j theta^2/2),
the delta-square and variance-change terms disappear; only
|delta| B3 theta^4/6+B4 theta^4/24+B3^2 theta^6/72 remain.

For I(d,r)=integral_0^infty s^r exp(-d s^2) ds use
I(d,0)=sqrt(pi/(4d)) and I(d,r)=(r-1)I(d,r-2)/(2d).
The upper bound for the tail from a>0 is
TG(d,a,r)=exp(-d a^2) sum_{j=0..r} choose(r,j)j! a^(r-j)/(2da)^(j+1),
by s^2>=a^2+2a(s-a).

## 5. Large tilt, m>=8192

This extends #147's shifted-unit argument to smaller m, with sharp
Taylor budgets and retaining nonunit group damping. For k=mu-1,
#147's centered first-lag bound E[(2(p_0-p_1)l_0-1)^2]<=1
follows directly from the tail-ratio inequality
T(s+h)<=r_0^h T(s). Indeed E l_0^2 <=(1+r_0)/(1-r_0) E l_0,
and a=2(p_0-p_1) obeys a(1+r_0)<=2(1-r_0).
Thus ||delta||_2 <= 1+q p_0+sum_{i>=1}2w_i(1-p_(i+1)/p_i)||X_i||_2.
Use the recursive L1/L2 and deterministic caps in Section 3.
Bound E|V_j-V| similarly from the variance identity. The code denotes
these bounds D,DV. For B3/N and B4/N take group maxima at each
level, normalized by z as in #148, since either two w bits or one 2w
bit occur at each of the m_i groups. Call their upper bounds J3,J4.
Use v_l N<=V<=v_u N. Only strides <=32 are needed explicitly;
sum of w^a z^(w-1) for omitted dyadic w>=64 is <=2*64^a*3^-63
for a=0..3. The explicit padding 10^-12 covers each tail.

Choose f from {1/12,1/8,1/6,1/5,1/4,1/3} and theta cutoff
a from {3/4,1,5/4,3/2} per parameter box. On l_0<=fm at least
2(1-f)m-4 unit bits remain after deletion/omission. With |theta|<=a,
sin(x)>=x(1-x^2/6) gives damping d via those bits plus all
nonunit groups with aw<=2; use the lesser of the two group
contributions and remove two groups at every such level for omissions.
The Gaussian replacements retain this bound too. On the full Fourier
interval |theta|<=pi, use sin(|theta|/2)>=|theta|/pi,
2/pi^2>1/5 and only unit bits, giving good-path damping d_h.
For bad paths, separate fm<l_0<=m/2, m/2<l_0<=3m/4, and
l_0>3m/4. Their probabilities are bounded by e1,e2,e3 respectively,
where e_i=exp(-[2f,1,3/2]_i N/(1+z)^2) from the geometric tail.
The first two strata retain at least m-2 and m/2-2 unit bits,
respectively, giving d1,d2; the last is paid by its full interval volume.

Use n<=N<=u in each box. The normalized reference error bound at
r=0,2 is exactly the expression in the companion reproducer:

    c2 I(d,r+2)+c4 I(d,r+4)+c6 I(d,r+6)
    +e1(I(d1,r)+2)+e2 I(d2,r)+e3 Smax^(r+1)/(r+1)
    +TG(d_h,s0,r)+TG(1/2,s0,r)+[r=2]/(2v_l n),

where c2=(D^2+DV)/(2v_l n),
c4=(D J3/6+J4/24)/(v_l^2 n), c6=J3^2/(72v_l^3 n);
s0=a sqrt(v_l n), Smax=(22/7)sqrt(v_u u).
The final term pays the lattice multiplier error, since
0<=s^2-2V(1-cos(s/sqrt(V)))<=s^4/(12V).
The total Gaussian reference contribution for bad paths is <=2e1
in both integrals. The good tail, including beyond the Fourier domain,
is paid separately by the two TG terms. No independence between
actual lags is required.

The exact interval certificate covered 3053 (N,z) boxes with
m>=8192, z<=min(1/3,N/8192), 15<=N<=65538. The upper density
and curvature errors are <0.21 and <1.15, respectively (observed
maxima 0.18810017 and 1.13996620). The reference integrals both equal
g=sqrt(pi/2)>6/5, so if b=pi sqrt(V) h(k) and
d'=pi V^(3/2)(2h(k)-h(k-1)-h(k+1)), then b>0 and d'/b>5/141>1/30.
Here h is the tilted coefficient probability distribution.
By AM-GM and nonnegative coefficients, relative Turan margin >=
t/2>=1/(60V), where t=(2h(k)-h(k-1)-h(k+1))/h(k) is in [0,2].
Relative Turan is unchanged by tilting.

## 6. Moderate tilt, m in [8192,2^20]

This connects the large-tilt region to #149 without requiring the
large effective threshold of #143 at the intervening tilts.
For z in [1/3,8/9], k=mu-S, S=4/(1-z), use a Gaussian mixture,
retaining the actual path means and variances until integration.

Use strides <=256 explicitly; the omitted dyadic w>=512 have
sum w^a z^w<=2*512^a*(8/9)^512 for a<=3. The pads 10^-12
cover each omitted sum of reference variance/m, group moments/m,
positive variance excess and mean-deficit term. For the latter
two use l_i<=m/w and m<=2^20 (only powers a=0,1 needed).
Let v_l<=V/m<=v_u. The deterministic ratio a_min<=V_j/V uses
sum w min(2v(w),4v(2w))*(1-w/m_lower), subtracting 1/(2m_lower)
for the two deleted unit bits, then dividing by v_u. An upper
bound D on E[(V_j-V)_+] uses the variance identity with the
positive parts and E l_i<=min(3/(2p_i),m_upper/w).
Bound B3/m,B4/m by group maxima J3,J4.

For a rigorous bound A on ||mu_j-k||_2 use #149's domination
argument: independently dominate the conditional excess e_i by G_i
with geometric survival r_i^s, capped by floor(m_upper/w).
Couple with fresh uniforms sequentially; since each conditional
survival bound is independent of the past, the independent upper
variables can be used on the same probability space. Do not assume
the true lags independent. Uncapping a dominator is also valid.
Then l_i<=1+sum_{j<=i}2^(-(i-j))G_j. For any chosen stride cutoff
use this bound below it and the deterministic cap above it.
With A_i>=2w_i(p_i-p_(i+1)), obtain 0<=mu-mu_j<=Z, where Z is
the nonnegative affine combination of independent G_i given by
this sum, including q*p_0 and the omitted-tail pad.
For capped geometric G of cap K,

    E G=r(1-r^K)/(1-r),
    E G^2=r[(1+r)-((2K+1)-(2K-1)r)r^K]/(1-r)^2.

For r=1 use constant K. For an uncapped geometric use the usual
mean r/(1-r) and variance r/(1-r)^2. The certificate bounds
Var Z and EZ by these exact moments. Since
(x-S)^2 <= (Z-S)^2+S^2 for 0<=x<=Z, use

    A^2 >= Var Z + max_{EZ endpoints, S endpoints}(EZ-S)^2 + S_upper^2.

Minimize the certified bound over the finitely many stride cutoffs.

The scaled integral of s^2 times the real conditional Gaussian
equals g E[a_j^(-3/2) (1-b_j^2/a_j)exp(-b_j^2/(2a_j))],
where a_j=V_j/V, b_j=(mu_j-k)/sqrt(V).
By (1-x)exp(-x/2)>=1-3x/2 for x>=0 and Jensen on a_j^(-3/2),
this is at least

    g[(1+D/(v_l m))^(-3/2) - (3/2)A^2/(v_l m a_min^(5/2))].

For low |theta|<=a choose a from {1/64,1/32,1/16,1/8,1/4,1/2}.
All paths retain group damping d from the group minimum as above,
using all w with wa<=2, dropping up to 4 groups per level for
the two deleted and two omitted bits (conservative). No rare-good
condition is needed. The low Fourier error is bounded by
[(A J3/6+J4/24)/(v_l^2 m)] I(d,6)
+ [J3^2/(72 v_l^3 m)] I(d,8), using the second comparison
in Section 4. For a<=|theta|<=1 split into doubling intervals and
use the same group damping with two deletions (no omitted factors).
For |theta|>=1, use the good event l_0<=m/2. There are at least
m-2 unit bits, so the modulus is <=exp(-2(m-2)v_0(23/48)^2)
because sin(1/2)>=23/48. The complement has probability
<=exp(-mv_0). Pay these by full interval volume. The Gaussian
mixture tail beyond a sqrt(V) is bounded by TG(a_min/2,a sqrt(V),2).
Lattice multiplier replacement costs at most I(a_min/2,4)/(12 V).

The companion exact certificate uses the seven dyadic m boxes
[2^j,2^(j+1)] for j=13..19 and 64 equal z boxes, total 448.
All pass: d'>0.1, b<=3 (observed min lower bound 0.37020196,
max upper bound 1.72891254). In particular d'>0 forces h(k)>0
by nonnegativity of the neighboring coefficients. AM-GM gives
the claimed 1/(60V). These boxes include both endpoints, rather
than testing only finitely many rows/tilts.

## 7. Combining domains (paper-level only)

At m>=8192, k=1..10 are covered by #148's cubic core edge since
m-1>=4*12^3. Our quadratic core edge covers k=11..29 since
m-1>=4*31^2. The k=0 margin is immediate from nonnegativity and
zero padding. At N=15, z=15/m, the high-tilt saddle mu-1<30
because mu<=2mz/(1-z). Its continuous range therefore attaches
to this edge. If 65538/m<=1/3, the high-tilt saddle at N=65538
is above mu(65536/m): the derivative of mu with respect to N
is V/N>=2/(1+z)^2>1. #143's unshifted saddle region connects
from N=65536 up to z=1/3 (lambda>1 there).
If m/3 is smaller, the high-tilt range reaches z=1/3 itself.
In the narrow crossover with m/3 in [65536,65538], the shifted
range already reaches mu(1/3)-1. In all cases the covered range
reaches at least mu(1/3)-1, exceeding the moderate lower endpoint
mu(1/3)-6. The moderate theorem connects continuously to
mu(8/9)-36; no monotonicity assumption on its shifted map is needed.

For 8192<=m<=65536, #149 can use z=8/9, where
lambda=log(9/8)<1/8 and 384<=m lambda<=8192. Its shifted
position mu-5/lambda<mu-40 overlaps the moderate range:
the separation of reference means between z=1/3 and z=8/9
is >=(m/2)(5/9), from dmu/dz>=m/2. Also 5/lambda<45.
For 65536<=m<=2^20, #142 at lambda=1/8 is reachable because
mu(8/9)-mu(exp(-1/8)) >= (m/2)*(8/9-128/145)
=4m/1305>36. Here #142 applies since N=m/8 is between 4096
and 2^21. Its range extends to lambda=4096/m. #149 at
lambda=8192/m has shifted index below this endpoint, and at
lambda=384/m has shifted index above it (use V>=m/lambda
from #149 over [384/m,4096/m], integrating the reference mean
difference). Thus their continuous ranges overlap. Finally #149
reaches c-(19/2)m at lambda=384/m by its explicit deficit bound.
For m>=2^20 the existing #147/#149 combination already applies.
The common margin is at least 1/(60m^2), or the edge bound
which is larger. Symmetry gives the reflected core suffix.

This combined coverage uses #142/#143/#147/#148/#149 as
mathematical proof candidates; it does not assert their Lean
formalization or use a helper-only CI as evidence of that.
The independent edge result and the two new saddle results have no
such LC hypotheses. Recent #153/#154/#155 may improve the outer
radius, but their overlaps with our small-m ranges are not claimed.

## 8. Verification, remaining goal

Executed exact arithmetic: 117 scalar edge budgets, 147356 actual
integer core comparisons, 3053 large-tilt boxes, 448 moderate-tilt
boxes (a finer exploratory moderate grid was interrupted after
2560 passes; the complete coarse grid supersedes it). The float
heuristic used locally only ordered the finite choices of f and a;
each accepted inequality was compared in exact rational arithmetic.
The reproducer allows deterministic search without any heuristic.

No local Lean/Lake/gh, and direct git DNS failed. Therefore the
pinned local check and board CLI could not run; used connector branch,
claim, commits and draft PR instead. New Lean algebraic support is not
a proof of the actual path law, edge source theorem, or saddle bounds.
No protected or pre-existing file changed. No placeholder or new axiom.

The intermediate shoulder between the central certificates and outer
prefix remains unproved for all m, as do the remaining finite rows
and complete Lean formalization of the analytic arguments. Even if
the present outer bound were integrated, it would not close #1.
Next: independently audit these estimates and run the pinned
python3 scripts/check_research.py --base origin/main; then attack
the missing shoulder, not merely verify more finite edge indices.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
