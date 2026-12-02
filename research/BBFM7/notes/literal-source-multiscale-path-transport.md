# Literal source path transport and a stronger central payment

Refs #1, #86, #105, #160, #162, #165, #168. Claim 7284878702.
Independent mathematical development and source-level Lean proof candidates.
The Lean files have not been compiled locally. The central-certificate
application below relies on the correctness of #162's independent
external certificate and remaining analytic argument, not on its helper CI.
No terminal proof/refutation is asserted.

## 1. Why this is now a bottleneck

#160 and #161 report the full external finite base 3<=m<=8191
(402,657,275 inequalities) and #162 the center-to-saddle interval
certificate. Their combination with the noncentral candidates gives a
complete proposed partition at paper level. Source-level identification
of the path law and analytic-to-certificate correctness are still
unformalized. This contribution works on those obligations, not the
integration or recompilation of earlier PRs.

The new Lean modules work directly with protected main declarations
BinaryResearch.tailFactor, sourceBlock and prefixNumerator. They derive
the exact two-level factorization, all-depth nested expansion, positive
core recurrence and exact real normalizing weights, and finite-sum
likelihood-ratio, tail, moment, and MGF inequalities. No earlier-row
LC/PC, assumed lag independence, or measure theory is used. The
multiscale comparison also supplies a stronger quantitative payoff:
conditional on the #162 certificate's correctness, its positive-core
central theorem extends from m>=2048 to m>=512 and its margin improves
from 1/(2^31 m^2) to 1/(2^29 m^2). No rerun/extension of the #162
certificate is needed for this deduction.

## 2. Exact finite prefix law

Use P_m=numB(2m), J_m=jump(m-1), and Q_(m,a)=P_a prod_(a<r<=m) J_r.
The protected jump_even_index and jump_odd_index give
J_(2r+1)=1+X^2 and J_(2r+2)=(1+X^2) J_(r+1)(X^2).
Induct on m with a fixed to obtain

    tailFactor(m,a)=(1+X^2)^(m-a) tailFactor(floor(m/2),floor(a/2))(X^2).

Consequently the literal block B_(m,j)=sourceBlock(m,j) is

    (1+X)^(2j)(1+X^2)^(m-j) Q_(floor(m/2),floor(j/2))(X^2).

For every a<=m, Q_(m,a)=sum_(0<=j<=a) B_(m,j).
Repeatedly substitute this finite identity until the current m is zero.
The nested sum in the Lean candidate paths is exact whenever m<2^depth.
This gives exactly the path polynomials used by #162/#160, with
m_i=floor(m/2^i), 0<=j_i<=m_i, j_(i+1)<=floor(j_i/2).

For a>=1 restrict the initial j to j>=1. The polynomial after removal
of two unit factors is the sum of tailFactor(m,j)(1+X)^(2j-2)
numB(j)(X^2). It is corePrefix(m,a) in the Lean module. On the diagonal
its initial value is zero and its recurrence is

    corePrefix(m+1,m+1)=jump(m) corePrefix(m,m)
                           +(1+X)^(2m) numB(m+1)(X^2),

literally the defining recurrence of #86 core. Induction gives equality
with that core when the separate #86 module is integrated. Similarly
tailFactor(m,0) equals #86 zeroBlock(2m) by its step and initial value.
The exact decomposition and recurrence are on main imports only;
the proof code does not assume that the pending #86 modules exist
on main. Deleting just one unit factor gives (1+X) times this core.

For z>0, evaluate the actual integer polynomials into R. Every block
has strictly positive mass: the coarse prefix has positive constant
coefficient b(2 floor(j/2)), and its coefficients are nonnegative.
The evaluated prefix is nondecreasing in the cap a because every
literal block has nonnegative coefficients.

Given a current row m, cap a, and lower cap b in {0,1} with b<=a,
let e=a-j. The actual unnormalized conditional mass is

    w(e) = B_(m,a-e)(z), 0<=e<=a-b; w(e)=0 otherwise.

The normalizer is Q_(m,a)(z) if b=0, and (1+z)^2 corePrefix(m,a)(z)
if b=1. The deleted unit factors multiply all retained blocks by the
same factor, hence cancel in the normalized initial conditional law
for both q=1,2. Given the chosen j, the normalized conditional coarse
law is precisely Q_(floor(m/2),floor(j/2)) evaluated at z^2.
Iterating gives a finite conditional sampler for the actual normalized
coefficient measure, by multiplication of the exact polynomial
factors. This is a source-specific law, not a substitute distribution.

## 3. Finite-sum geometric moments without an infinite-series proof

Put rho(z)=(1+z^2)/(1+z)^2. Comparing two consecutive actual blocks
using the formula above and monotonicity of the coarse prefix gives

    (1+z)^2 B_(m,j)(z) <= (1+z^2) B_(m,j+1)(z).

Thus w(e+1)<=rho(z)w(e), including at the zero-padded cutoff.
The following general finite test is useful for formalization.
Write S(f)=sum_(i=0)^n w(i) f(i). For f>=0 with f(0)=0, shift one
index, apply the consecutive ratio, and append a nonnegative term:

    S(f) <= rho S(f(i+1)).

In particular for W=S(1), M1=S(i), M2=S(i^2),

    (1-rho) M1 <= rho W,
    (1-rho) M2 <= rho(2 M1+W),
    (1-rho)^2 M2 <= rho(1+rho)W.

For v>=1 take f(i)=v^i-1. Its exact affine recurrence
f(i+1)=v f(i)+(v-1) gives

    (1-rho*v) S(v^i) <= (1-rho)W.

When rho*v<1 and W>0 these are the familiar normalized moments
and geometric MGF, proved solely with finite sums. Repeated
pointwise shifts give the conditional tail inequality. This is
a short proof route for the conditional moments/MGF used in the
analytic candidates, avoiding an infinite-tail integral or a
stochastic-domination construction.

## 4. Stronger multiscale tails by direct polynomial comparison

Concurrent #165 obtains the suffix-translation factor through a
combinatorial injection on complete paths. Here we derive the same
real-tilt bound directly from actual prefix polynomials, with a
recursive finite-sum proof. This version does not claim #165's
complex-modulus-reweighted generalization.

For depth d>=0 define

    R_0(z,h)=1,
    R_(d+1)(z,h)=rho(z)^h R_d(z^2,floor(h/2)).

For every a+h<=m,

    Q_(m,a)(z) <= R_d(z,h) Q_(m,a+h)(z).                 (P)

Proof by induction on d. At d=0 use prefix monotonicity.
For the successor, fix j<=a and compare B_(m,j) to B_(m,j+h).
The ratio of their fine factors is exactly rho(z)^h. Also

    floor(j/2)+floor(h/2) <= floor((j+h)/2).

Apply the induction hypothesis to the coarse prefix with cap
floor(j/2) and shift floor(h/2), and then use prefix monotonicity
to increase the resulting cap to floor((j+h)/2).
This proves the block inequality with factor R_(d+1).
Sum it over j=0..a. The shifted blocks j+h are a subset of the
larger actual prefix and all unused terms are nonnegative. This
proves (P) without any independence assumption or path injection.
The same argument gives the all-depth block comparison; hence

    w(e+h) <= R_d(z,h) w(e)  (d>=1)
    Pr(E>=h | previous choices) <= R_d(z,h).

Taking depth large enough that floor(h/2^d)=0 gives the whole
product of rho(z^(2^i))^floor(h/2^i). The proof also handles the
restricted positive core because shifting from e+h to e never
violates the lower block cutoff. The module SourcePathMultiscale
contains source-level candidates for these statements.

## 5. Two-scale bound and improved unconditional fine lag moments

For the complete #162 central certificate use its notation W=H/256,
M=floor(m/W), y=z^W in [3/8,1]. For every fine stride w<W the local
tilt x=z^w satisfies x>=sqrt(y)>3/5 and x^2>=y>=3/8. Thus

    rho(x)<=8/15=:alpha,   rho(x^2)<=73/121=:beta.

These bounds follow also from
rho(x)=1/2+(1-x)^2/(2(1+x)^2). The second constant deliberately
covers the LAST fine level as well as the interior levels.
Set t=alpha^2 beta=4672/27225. The multiscale comparison at depth 2
gives the conditional tail

    Pr(E>=2j) <= t^j,
    Pr(E>=2j+1) <= alpha*t^j.

All the laws have finite support, so the exact tail identities follow
by expanding i=sum_(h=1)^i 1 and i^2=sum_(h=1)^i(2h-1) and interchanging
finite sums. The geometric upper sums can equivalently be paid by
two-step finite shifts (the final nonnegative upper-tail terms may be
appended); this avoids infinite series in a future kernel proof:

    (1-t) E[E] <= alpha+t,
    (1-t) E[E^2] <= alpha+3t+4t E[E].

Indeed for T_h=Pr(E>=h), T_1<=alpha, T_2<=t, and T_(h+2)<=t T_h
by the pointwise source comparison summed over e. Shifting the
finite tail sum by two changes the coefficient 2h-1 by exactly 4.
Since T_h=0 beyond the finite support, there is no boundary error.
Eliminating the first moment gives the exact rational budgets

    E[E] <= (alpha+t)/(1-t) = 19192/22553 < 6/7,
    E[E^2] <= (alpha+3t+3alpha*t+t^2)/(1-t)^2
             = 1002232504/508637809 < 2.

These are conditional at every actual fine path step; the mixture
of conditional laws therefore satisfies the same bounds.

Write l_i=m_i-j_i, p=l_(i-1). The binary floor relation gives
l_i<= (p+1)/2+E (and l_0=E). For any nonnegative l,p,E obeying
this relation, expansion of (p/2-E-1/2)^2>=0 gives

    l^2 <= p^2/2+2 E^2+2 E+1/2.

It follows by induction and finite averaging that

    E[l_i^2] <= 13     for ALL fine levels.

The induction pays 13/2+4+12/7+1/2<13. The exact fixed-point
upper bound from the stronger rational moments is
6248916529/508637809 <13. No independence of successive lags
is used. This improves #162's L2 bound of 5 to sqrt(13)<15/4.
The new Lean module states the actual two-step likelihood ratio
and the scalar/finite-weighted payments. The tail-summation link
from those ratios to the two-step moments is proved above
mathematically but is not fully formalized in Lean yet.

## 6. Consequence for the ENTIRE #162 central certificate

This is a mathematical consequence of the existing #162 certificate
and its remaining unformalized analytic proof, not a claim that we
independently reran its billions of controls.

Use its exact replacement formulas, delta_i=w_i/W, tau=-log y<1.
The fine conditional mean deficit d obeys, for q=0,1,2,

    ||d||_2 <= (15/4)/6 + 1/W = 5/8+1/W.

Here p_i-p_(i+1)<=tau delta_i/4, sum delta_i^2<1/3, and the q
deleted unit-bit contribution is <=1/W. The averaged fine variance
obeys

    E[V_J/W^2] <= (M+1)/2 + (15/4)/3 = (M+1)/2+5/4,

since the positive variance discrepancy is <=delta_i^2 l_i
and E[l_i]<=15/4. These estimates are valid already at W>=2,
i.e. H>=512 and m>=512. In particular

    ||d||_2 + ||l_last||_2/2 <= 5/8+1/2+15/8 = 3.

Thus in Section 6 of #162 replace its S0 by

    Snew=(M+1)/2+5/4+(Dminus+gamma)^2
                   +(3+max(0,Dplus+1/2-gamma))^2.

The old S0 had +2 and 7/2 instead of +5/4 and 3. For every U>=0,

    2+(7/2+U)^2 - (5/4+(3+U)^2) = 4+U >=4.

Consequently Snew<=S0-4. Since h+1/2>=0,

    (sqrt(Snew)+h+1/2)^2
      <= (sqrt(S0)+h+1/2)^2 - 4
      <= R2-6.

All other #162 inequalities remain valid for W>=2 including q=2:
the good path's fine stride counts are >=512, so reserving its 131
uniforms after removing q<=2 bits is valid; its fine deficiency,
coarse cap and label failure probabilities are unchanged (the old
one-scale bounds are still valid), the three-pure-uniform coefficient
identity is exact for W=2, and the original center coverage check
had slack +1 in coarse units, more than q/(2W)<=1/2.
The exact overlap/endpoint conditions and rational tilts do not
depend on W beyond these bounds.

With B,R2 and T as in #162, the good contribution to W^3 times
the centered second difference is now at least B(6-R2*T).
The original bad budgets give B R2*T+badCost<B in both tilt
regimes: R2<10^9, T<10^-13 or 10^-15, badCost<10^-12 or
10^-14, B>=2^-38 or 2^-44 respectively. Thus the full normalized
second difference exceeds 5B/W^3. Use the same density upper
bound 3/W and nonnegative coefficients. For the actual tilted
triple h(k)>0, AM-GM gives

    1-h(k-1)h(k+1)/h(k)^2 > 5*2^-44/(6 W^2)
                           >= 1/(2^29 m^2),

since m>=256 W. Detilting cancels from the ratio. Therefore the
#162 certificate, if correct, establishes for every m>=512,
q=0,1,2, and every integer

    mu_m(exp(-128/m))-5m/128 <= k <= c_m-q/2

a strict relative margin >=1/(2^29 m^2), and by reflection.
This strengthens BOTH its row threshold and relative margin
for the literal positive core without enlarging the external
certificate. It does not lower the complete all-row cutoff
below 8192: the independent outer analytic arguments and
sparse-error absorption have their own thresholds. No full
Lean theorem has been checked.

## 7. Exact diagnostic evidence

The companion reproducer independently compares literal polynomial
recurrences to the two-level decomposition, and exact rational
conditional mass, tail, moment, MGF, and multiscale identities
for small rows and several tilts. The computations are diagnostics,
not proofs of the universal results. All executed assertions passed.

    path=561, prefix=561, core=33, conditional=6534,
    tail=81708, ratios=68640, moments=13068, mgf=6534, step=2178
    block_multiscale=39270, prefix_multiscale=39270,
    tail_multiscale=81708, two_scale_moments=6534,
    two_scale_square_payment=6534

The local runtime lacks Lean, Lake, elan and gh; direct git DNS fails.
The pinned command python3 scripts/check_research.py --base origin/main
could not be executed locally. The new modules are uncompiled
candidates, and their axiom audit has not run locally. Exact
mathematical arguments, independent checks and source-specific Lean
statements are supplied to move the formal proof frontier, not to
claim the terminal theorem. No protected or existing file is changed.
Keep root #1 open and verify before merging.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3246 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
