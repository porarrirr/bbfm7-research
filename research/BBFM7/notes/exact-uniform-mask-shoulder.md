# Exact uniform-mask extraction: a non-Fourier central shoulder certificate

Refs #1, #35, #76, #86, #101, #105, #126, #134, #136, #139--#147.
This is a mathematical partial proof candidate, with an executed exact
integer certificate, NOT a Lean-verified source theorem. The new method
does not use Fourier inversion, a normal approximation, a previous-row
LC/PC assumption, mixed-slope, or reverse variation.

## 1. New quantified result

Write P_m=numB(2m), c=c_m=center(2m), H=2^floor(log2 m), and let
C_m=core m be the literal positive double quotient in #86/#101.
For every m>=2^17, q=0,1,2, take respectively F=P_m,(1+X)C_m,C_m,
with center c-q/2. At every integer k in

    4H <= c-q/2-k <= 5H,

the three consecutive coefficients of F are positive and

    1 - F[k-1]*F[k+1]/F[k]^2 >= 6/(25 H^2).

Also F satisfies strict PowerConcaveAt(p) at k for every real p>=4m-1.
The same statement for q=1 holds for the literal corrected first
residual R_m on this lower shoulder. Reflection applies to the
symmetric positive polynomials. The candidate argument is independent
of the separate Fourier-spline certificates: #140 has a wider radius
11H/2 at m>=2^22, #141 reaches 4m at m>=2^20, and #144 also has
mantissa-dependent larger margins/radii. Our distinct gain is the exact
extraction/positive-local-convolution method, all mantissas, and lower
explicit row threshold 2^17. We do not assert dominance of their
results, a global mixed-slope inequality, or a complete proof.

## 2. Actual dyadic paths and exact extraction

Use the exact two-level identity of #105 and the literal source
recurrence. Write w_i=2^i, m_i=floor(m/w_i), d=floor(log2 m).
The actual paths are 0<=j_0<=m, 0<=j_i<=floor(j_(i-1)/2).
Put l_i=m_i-j_i. Their polynomials are exactly

    F_path(X)=prod_(i=0..d) (1+X^w_i)^(2j_i) (1+X^(2w_i))^l_i.

Their common degree is 2c=2 sum_i m_i w_i. The unique path j_0=0
is the exceptional zeroBlock, and all others have two unit bits.
Thus restriction to j_0>=1 followed by deletion of q=1 or 2
unit bits gives exactly (1+X)C_m or C_m, with positive coefficients.
At a tilt z in (0,1) the path weights, including the restricted
families, are proportional to prod_i rho_i^l_i, where
rho_i=(1+tanh(lambda*w_i/2)^2)/2 and z=exp(-lambda).
Deleting q bits multiplies each retained path's mass by the same
factor (1+z)^(-q).

Set N=512, L=H/N, s=log2 L, M=floor(m/L), so 512<=M<=1023.
A fine stride is i<s. Choose rational y in [39/40,1) from the
finite certificate, z=y^(1/L), tau=-N log y<=14, so lambda=tau/H.
Conditioning on all fine choices leaves the literal coarse prefix
polynomial

    Q_{M,a}=P_a * prod_(j=a+1..M) jump(j-1),

at X^L, with a=floor(j_(s-1)/2). Its normalized tilt at y has
probabilities p_j. This is exactly the continuation sum, not a
stand-in for it. Let c_M be its common center.

At every good fine level retain six factors (1+X^w_i) from the
actual 2j_i bits (in addition to allowing q removed unit bits).
Then the product of the retained bits is literally

    prod_(i=0..s-1) (1+X^(2^i))^6 = U_L(X)^6,
    U_L(X)=1+X+...+X^(L-1).

This is the binary expansion identity. The rest of the fine bits
remain an independent Bernoulli sum conditional on the fine path.
Its center at zero tilt is deterministic given the fine choices,
and the coarse polynomial's center plus the extracted mask's center
plus this fine center is exactly c-q/2. All convolution weights
at z are positive.

Call the fine choices good if l_i<=m_i/16 at every i<s and
l_(s-1)<=64. This guarantees at least six original bits at
each fine stride, even after deleting q<=2 at the unit level.
Since m_(s-1) is either 2M or 2M+1, a lies in [M-32,M].

## 3. Rare fine failures: charge at the first deficient level

Later completion weights are antitone in the current lag: increasing
the lag only removes available subsequent choices. This remains true
for the restricted j_0>=1 paths. Given previous choices the conditional
excess above the minimum lag has tail <=alpha^h at h>=0, by shifting
the positive tail and using the antitone completion weight, where
alpha=501/1000 is valid for all fine strides (tau<=14,
w_i/H<=1/(2N)). At the first level the minimum is 0, and each later
minimum is <=(l_prev+1)/2.

For 1<=r<1/alpha let G(r)=(1-alpha)/(1-alpha*r).
Tail summation gives E r^excess<=G(r) conditionally, and induction
gives E r^l_i<=G(r)^3. Indeed put u=sqrt(r). The induction uses
u G(u)^3<=G(u^2)^2, equivalent to

    u(1-alpha)(1-alpha*u^2)^2 <= (1-alpha*u)^3.

At alpha=1/2 the difference after multiplying by 8 is
(u-1)^2(8-u^3-2u^2)>=0 for u in [1,sqrt(2)).
For alpha>=1/2 the log derivative of the left/right quotient
is (u-1)/((1-alpha*u)(1-alpha))
-2u(u-1)/((1-alpha*u^2)(1-alpha*u))<=0, since
1-alpha*u^2<=2u(1-alpha). Thus the induction holds.

On failure at the first deficient fine level i=s-t, t>=1, one
still has a retained U_(2^i)^6 mask from the previous fine levels.
Include the additional coarse cutoff failure at t=1. Set x=H/2^i=N*2^t.
The event has probability <=G(19/10)^3*(10/19)^(32*2^t+1),
since m_i>=N*2^t. At t=1 the threshold is at least 65,
including the separate last-lag cutoff. The exact rational budget is

    sum_(t>=1) x^3 Pr(first failure at s-t) < 10^(-6).

The first upper term is 9.11554e-7; the remaining terms are
bounded by twice the second (successive ratios <=8*(10/19)^128).
This is uniform in the number of fine levels. Merely bounding the
bad probability and multiplying by H^3 would NOT suffice.

For a normalized tilted coefficient array h define the linear
de-tilted jets

    b=H*h[k],
    D=H^2*(h[k+1]/z-z*h[k-1])/2,
    E=H^3*(h[k+1]/z-2*h[k]+z*h[k-1]).

A tilted uniform mask U_J^6, J=2^i, has the exact difference identity
(1-X)^r U_J^6=(1-X^J)^r U_J^(6-r). The sup norm of U_J^(6-r)
is <=J^(5-r), by bounding one uniform probability by 1/J.
Normalization costs at most y^(-6), and the centered jet stencil
costs at most another z^(-1)<=y^(-1). Since y^(-7)<6/5<2,
the absolute jet bounds from this mask, even after arbitrary
normalized positive convolution, are respectively 2x,4x^2,8x^3.
This also holds for J=1. Thus first deficient scale i contributes
those bounds times its probability. For a in [0,32], define
T_a^kappa=E-2aD+(a^2+kappa)b. With x>=1024 and kappa=1/4,
the total bad contribution to T is bounded in absolute value
by 9 sum x^3 Pr(event)<9e-6. The individual bad jet bounds are
at most 2e-6,4e-6,8e-6, respectively.

## 4. A finite linear cone that survives positive local convolution

Let B6 be the centered six-uniform cardinal B-spline:

    B6(v)=sum_(j=0..6) (-1)^j choose(6,j) (v+3-j)_+^5/120.

For a coarse interval Nx=r+t, t in [0,1], put
g(x)=N sum_j p_j y^(r+c_M-j) B6(Nx+c_M-j), using the fixed r
in the weights even when differentiating or evaluating at x+-1/H.
The finite certificate checks the following statements, for ALL
M=512..1023, every a=M-32..M, all coarse indices, and each interval
in the enlarged shoulder:
* y>=39/40 and N(1-y)/y<=14;
* max_j N^(h+1)|Delta_y^h p_j| <= D_h for h=0,1,2,
  zero extended, Delta_y p_j=p_j-y*p_(j-1),
  (D_0,D_1,D_2)=(13/10,17,216);
* for each target r=-5N..-4N-1, there exists one score a0 in
  [0,32] with 1/1000 grid spacing such that simultaneously for
  every coarse cutoff and every x' in all cells indexed by
  r-R-1..r+R+1, the continuous g in its own cell satisfies

      g(x') >= 7/100,
      g''(x')-2a0*g'(x')+(a0^2+1/2)*g(x') <= 0,

  where R is the least integer with 25 R^2>=MN.

There is no maximization of separate slope and curvature bounds
in the proof of this cone. It is a linear test on the actual
positive mixture with one score shared by all coarse cutoffs and
all nearby shifts. All six Bernstein controls of each polynomial
triple are certified. For the value controls, multiply by 120 and
use, for d=-3..2 and i=0..5,

    A_(d,i)=sum_(v=0..d+3)(-1)^v choose(6,v)
                         (d+3-v)^(5-i)(d+4-v)^i.

The derivative controls are the degree-5 elevations of
5*(A_(i+1)-A_i) and 20*(A_(i+2)-2A_(i+1)+A_i).
For each control use outward integer rounding for b,d,e and
certify an interval of nonnegative scores satisfying
e-2a0*d+(a0^2+1/2)*b<=0. Because the leading quadratic coefficient
is positive, exact satisfaction at both endpoints certifies the
entire interval. Intersect intervals across all controls, cutoffs,
and shifted cells. Bernstein weights are nonnegative and sum to
one, so the same inequality holds at every real point.

The companion C++/GMP program uses 512-bit lower approximations
to the literal normalized recurrence, with rigorous propagated
error, then exact rational tilt and outward rounding. It checks
integer endpoints, not numerical roots or sampled x values.
Executed results over all 512 coarse rows:
77,609,268 Bernstein control triples and 262,144 target cells,
minimum score interval width 0.674, minimum density lower bound
0.071681, maximum global difference upper bounds 1.262075,
16.478484,215.517359, minimum numerator of y=63914/65536.
All checks pass. See the reproducer for the exact arithmetic and
rounding justification.

## 5. Exact finite-mask correction instead of Fourier approximation

The essential identity is exact. At grid points v=(k-3(L-1))/L,
with U_L^6[k] zero extended,

    K_L(v) = L*U_L^6[k]/L^6
           = B6(v) - B6''(v)/(4L^2) + B6''''(v)/(30L^4).

To see it, expand (1-X^L)^6/(1-X)^6. Each binomial coefficient
choose(k-jL+5,5) is the centered falling factorial
(y^5-5y^3+4y)/120 with y=k-jL+3. The positive-part convention
gives exactly the same value at the grid: y=1,2 contribute zero,
and negative y is outside the corresponding truncated term.
Since B6'' is 20 times the truncated-cube sum divided by 120,
and B6'''' is 120 times the truncated-linear sum divided by 120,
the displayed identity follows. The derivative orders are ordinary
continuous functions; B6 is C^4.

For the actual coarse plus reserved uniform distribution tilted at z,
at position x from its center, define
Gamma=y^(t+3-3/L)/(U_L(z)/L)^6. Its jets are exactly Gamma times
the value, centered first difference and centered second difference
of

    g_L(x) = g(x) - g''(x)/(4H^2) + g''''(x)/(30H^4)

on the grid. This follows by substituting K_L in the convolution:
the factor z^(k-Lj) is y^(r+t+c_M-j+3-3/L), and the factors
z^(-1),z in the jets cancel the changed exponential factor at the
two neighboring grid points. The r in g is fixed for these evaluations.
Since L>=256 and y>=39/40, Gamma>=y^4>9/10 and Gamma<=y^(-6)<2.

We need quantitative derivative bounds on g across the whole
neighboring grid window. For h<=5, derivative of B6 is the h-th
finite difference of B_(6-h), shifted by h/2. Summing by parts moves
this difference to Delta_y^h p. The integer translates of each
cardinal spline sum to one (a.e. for B1). Wherever nonzero in the
window, the remaining factor y^(r+c_M-j)<=y^(-5)<2.
Consequently |g^(h)|<=2N^(h+1) max |Delta_y^h p|.
For h>=2 we can bound the last expression by
2*216*(2N)^(h-2), using ||Delta_y f||_infty<=(1+y)||f||_infty.
Set M2=432, M3=432*1024, M4=M3*1024, M5=M4*1024.
The fifth derivative bound is a.e.; g'''' is Lipschitz.

Taylor's integral bound for the centered first and second difference
and the exact correction formula give

    E0=M2/(4H^2)+M4/(30H^4),
    E1=5*M3/(12H^2)+M5/(30H^4),
    E2=M4/(3H^2)+M5/(15H^3)

as absolute errors for the three jets before Gamma. In particular,
the centered second difference of g'''' costs <=2 M5 H, not an
unproved classical sixth derivative. For H>=2^17 these errors
are respectively <=6.287e-9,1.073e-5,0.008803. This is a finite-grid
correction, not an asymptotic appeal.

Using the certified cone with kappa=1/2, and paying the error against
a positive margin, the same score a0 obeys on the nearby window

    T_(a0)^(1/4) <= Gamma*(-7/400+E2+64*E1+
                                     (1024+1/4)*E0)
                < -(9/10)*(7/1000),
    b >= Gamma*(7/100-E0) > 62/1000.

The numerical comparisons are exact rational inequalities, included
in the companion note. Both the density lower bound and the linear
curvature surplus survive the discrete correction.

For global bounds, use the *discrete* identity
(1-X)^h U_L^6=(1-X^L)^h U_L^(6-h). It moves the raw difference
exactly to Delta_y^h p; the sum of coefficients of U_L^(6-h) in
each residue class modulo L is L^(5-h), by uniformity of any
one summand modulo L. Thus the absolute normalized centered jet
bounds of the tilted coarse+mask distribution are at most
y^(-7)*D_h <=(6/5) D_h, h=0,1,2. They hold globally, not just
inside the local window, and cost <4000 for |T_a^(1/4)| when
0<=a<=32. These bounds are important for paying the tails.

## 6. The remaining fine convolution: a uniform tail budget

Conditional on a good fine path, let Y denote the centered scaled
displacement of its remaining independent fine bits after extracting
the six uniforms, centered at its *zero-tilt* midpoint. The sum
S of squared scaled strides (even before extraction) is bounded by

    S <= 2 sum_(i<s)(m_i+l_i)*(w_i/H)^2
       <= (17/8) (M+1)/N^2.

Indeed l_i<=m_i/16, m_i<=m/w_i, sum_(i<s)w_i/H<1/N,
and m/H<(M+1)/N. The shifted conditional mean satisfies
|E Y|<=tau*S/4: for a centered Bernoulli of scaled stride v,
the absolute mean under the tilt is v*tanh(tau*v/2)/2<=tau*v^2/4.
For any independent centered Bernoulli sum the log-mgf of each
mean-centered term is <=t^2*v^2/8, by integrating the second
derivative of the log-mgf (a tilted Bernoulli variance <=v^2/4).
Multiplying and optimizing Markov's inequality proves the two-sided
Hoeffding bound

    Pr(|Y|>eta | path) <=2 exp(-2(eta-tau*S/4)^2/S),
    eta=R/N.

We have tau*S/(4eta)<11/100 and
2 eta^2/S >= 16 N^2/(425*(N+1)).
The exponent is strictly >15. Hence the probability is
<1/1500000 uniformly (the partial Taylor sum for exp(15)>3000000
is checked exactly). This pays the whole tail, not just its mean.

The de-tilted jet operators are linear and commute with translation
and positive convolution of tilted probabilities. At target position
x=(k-c+q/2)/H in [-5,-4], the shifted position x-Y for |Y|<=eta
lies in the certified cells. The score a0 selected for the target
cell is common to all coarse cutoffs and all such shifts.
Therefore the local cone and lower density survive averaging over
the good paths and their residual bits. The positive tail error
is <4000/1500000, and the first-deficiency error is <9e-6,
whereas the negative contribution is at least

    (9/10)*(7/1000)*(1-1/1500000-1/10^6).

There is strict surplus (even after allowing 2e-5 additional error).
All good paths have the global jet upper bounds; adding the bad
paths gives |D|<21, |E|<260 and b>=3/50.

## 7. Strict discrete Turan and power-concavity

For the original (not tilted) ratios u=F[k-1]/F[k],
v=F[k+1]/F[k], the exact identities are

    u=1-(D/b)/H+(E/b)/(2H^2),
    v=1+(D/b)/H+(E/b)/(2H^2),
    H^2*(1-u*v)=(D/b)^2-E/b-(E/b)^2/(4H^2),
    H^2*(1-u)*(v-1)=(D/b)^2-(E/b)^2/(4H^2).

The paid linear cone T_a^(1/4)<0 implies
(D/b)^2-E/b>1/4+(D/b-a)^2>=1/4, by completing the square.
The discrete correction is <1/100 since |E|<260,b>=3/50,
H>=2^17. This proves the claimed relative margin >=6/(25H^2).
The bounds also prove positive neighbors and |D/b|<350.
Thus p>=4m-1 gives strict PC because
(4*2^17-1)*(6/25)>350^2. No unproved positivity budget is used.

For q=1 in the literal first residual, the protected identity
(1+X)R_m=P_m-centralCorrection makes its coefficients below c
agree with the formal first division of P_m. The three indices
in this shoulder are all below c. The valid positive quotient
is (1+X)C_m, already handled. The exceptional path j_0=0 has
original normalized mass pi<=alpha^m by the initial lag tail;
its signed first formal quotient costs at most 2pi in each
tilted coefficient, when normalized by P_m(z)/(1+z).
For q=2 the analogous formal series estimate is <=4(k+1)pi.
In the relevant triples k+1<=m^2+1, and all jet errors are
conservatively bounded by 32 m^5*(3/5)^m<1e-8 for m>=2^17.
For this last bound use (5/3)^m>=choose(m,12)*(2/3)^12
>=m^12/(3^12*12!). Here pi<1e-8. The cone error is at most (1+64+1024+1/4)*1e-8 < 2e-5; even after multiplication of the valid negative cone margin by 1-pi, the surplus exceeds this error. Multiplying the valid jets by 1-pi and adding the exceptional contribution also preserves b>=3/50, |D|<21 and |E|<260, using the strict budgets above. We claim the literal corrected first
residual here; no separate second-residual identification is needed.

## 8. Scope and next obstacle

This independent route avoids Fourier approximation and avoids
inverse-Bernoulli variation as a hypothesis on the demonstrated
strip. It does not prove the standalone global mixed determinant
or the accumulated reverse variation inequality. The remaining
shoulder is beyond the union of current candidates (#140/#141/#144
and this note) to the noncentral region in #142/#147.
For the latter candidates the finite row threshold is now of order
2^19, but their full mathematical and Lean verification remain open.
A positive cone with adaptive coarse tilts and much sharper
local tail accounting appears more promising than a single global
score across a large shoulder. The exact mask formula gives a
mechanism to extend those certificates without complex analysis.
The finite rows and source-level formalization are not closed.

The local environment has no Lean/Lake/gh and direct GitHub DNS
is unavailable; use the pinned Research verification and independent
mathematical review. The separate Lean module contains only scalar
candidate lemmas, not the analytic/source-level theorem.
Keep root #1 open; no claim of a terminal proof or refutation.
