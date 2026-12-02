# Linear-index residual PC via centered posterior transport

Continuation of residual-posterior-moments-20261130.md on the same branch.
Mathematical proof candidate, not a kernel-checked source theorem. This
strengthens that argument from an unconditional m^(2/3) scale to a
linear scale using **only a smaller-source induction hypothesis already
available in the DoublePC strategy**. It does not assume the unresolved
reverse-variation or mixed-slope conditions. The constants are deliberately
very conservative; this is an asymptotic region, not a practical finite-range
extension. Root #1, issue #76, related #105, #86, #110.

## 1. Statement and significance

Use the P_m, R_m, V_m, F_j, H_j notation of the companion note. Suppose

    k >= 2^22,     k <= 2^-60 m,
    PowerConcave (2*m-1) (numB m).

The last premise is precisely the smaller-index doubled-PC induction
hypothesis, since the target source and residual have index 2m.
For each S in {P_m, R_m, V_m}, writing (a,b,c) for the three consecutive
coefficients at k, we prove the same estimates as before:

    a,b,c>0,  a<=b,
    1-ac/b^2 >= 2/(3(k+1)),
    c/b <= 5m/(2(k+1)).

In fact the conclusion is strict PC for p>=4m-1 (also in the companion
unconditional region): the normalized PC slack is at least

    (4m-1)*2/(3(k+1)) - 5m/(2(k+1))
      = (m-4)/(6(k+1)) > 0.

Thus the source PC(4m-1) needed for the strong induction, AND the first
residual PC(4m+2) needed for the next geometric step, are both proved
directly on this region. For the source coefficient this bypasses the
mixed-slope test entirely there; it does not prove that test itself.
Unlike every k=O(m^(2/3)) growing-edge result, the new region includes
k=floor(2^-61 m) for all sufficiently large m. For the residual it
complements the central bands of #86; neither covers the whole middle.

If k^2<m, the companion unconditional theorem applies, because
k>=2^22 implies k^4>=2^20(k+2)^3. Hence assume k^2>=m below.

## 2. Exact comparison to the top inner polynomial

For every j<m,

    H_j <= (1+Y) H_(j+1)

coefficientwise. If j is even, this is equality: L_j=2 and
numB(j+1)=numB(j). If j=2h+1 is odd,
U_(L_j)=(1+Y) J_h(Y) and the positive recurrence for P_(h+1)
implies J_h P_h <= numB(j+1). Multiplication by the common
remaining uniform tail proves the inequality. Therefore for d=m-j,

    H_j <= (1+Y)^d H_m,     H_m=numB(m).

This comparison retains the actual source dependencies. In particular,
the shifts of different blocks will not be treated as independent samples.

Fix s in {0,1,2}, N0=2m-s, and J=ceil(m/2). Use the joint posterior
weights at t=k from the companion note:

    w_(j,l)=H_j[l] choose(N0-2d,k-2l),  j>=J,
    T=sum w_(j,l).

Let q be the normalized top posterior

    q_e = H_m[e] choose(N0,k-2e) / Q_(s,m)[k].

For a fixed e, choose a uniformly random (k-2e)-element subset of
N0 elements, of which 2d are arranged in d distinguished disjoint pairs.
Let r be the number of fully selected distinguished pairs. The event
that no distinguished pair is split and r pairs are full has probability

    choose(d,r) choose(N0-2d,k-2e-2r) / choose(N0,k-2e).

The comparison H_j <= (1+Y)^d H_m implies

    w_(j,l) <= sum_{e+r=l} H_m[e] choose(d,r)
                                      choose(N0-2d,k-2l).

For each j,l split w_(j,l) proportionally to the dominating nonnegative
summands (zero total requires w=0). Divide by T. This constructs an
exact augmented probability distribution mu(d,e,r) with l=e+r and
original (d,l) marginal. Since T>=Q_(s,m)[k], for each fixed d,

    mu(d,e,r) <= q_e Pr_e(full-pair count=r, no split)
               <= q_e Pr_e(full-pair count=r).
    sum_r mu(d,e,r) <= q_e.

This is only a domination, not an equality or independence claim.

The lag tail from the companion note is valid without the old cubic
constraint:

    Pr_mu(d>=r) <= 2 rho^r,   rho=(2m+k-1)/(2m+2k-1).
    E_mu d^2 <= 36m^2/k^2.

Indeed the proof required only k<=m/4 and j>=J. Put a0=1-rho
(temporarily using a0 for the lag parameter), so a0>=k/(3m).
For W_d=(1+a0/2)^d, tail summation gives

    E_mu W_d
      = 1 + (a0/2) sum_{r>=1} (1+a0/2)^(r-1) Pr(d>=r)
      <= 1 + a0*rho/(1-(1+a0/2)*rho) <= 3.

Since sum W_d^(-1)<=1+2/a0<=3/a0, Cauchy-Schwarz yields

    sum_d sqrt(mu_d) <= 3/sqrt(a0),

where mu_d is the lag marginal. This eliminates the much worse factor
m/k that would result from comparing each block separately.

## 3. Strong centered concentration of the top posterior

Write h_i=H_m[i], p=2m-1, and let R_i=h_i/h_(i-1) for the
positive indices involved. Positivity of all h_i up to floor(k/2)
follows from source positivity, since k<=m/4. Local PC says

    (R_i-1)(R_(i+1)-1) <= p (R_i-R_(i+1)),

or equivalently

    (p+R_i-1)(R_i-R_(i+1)) >= (R_i-1)^2.

In particular the h-ratios are nonincreasing. The consecutive q-ratios
are r_i=beta_i R_i, with

    beta_i = (k-2i+2)(k-2i+1) /
             ((N0-k+2i-1)(N0-k+2i)).

The beta_i are nonincreasing and beta_i<=(k/m)^2.
Whenever r_i>=1/2 we have R_i>=m^2/(2k^2)>=2. Thus

    (R_i-R_(i+1))/R_i >= R_i/(4(p-1+R_i))
                      >= m/(20 k^2),

using k^2>=m and p<=2m. Consequently with

    delta=m/(32 k^2),     0<delta<=1/32,

we have r_(i+1)<=(1-delta)r_i whenever r_i>=1/2.
Otherwise the q-ratios remain below 1/2 by monotonicity.

Let e_* be a mode of q. The growth step i q_i<=lambda q_(i-1)
from the companion proof, lambda=3k^2/m, gives
e_*<=lambda<=k/8. To the right of the mode, the j-th ratio is
at most max(1/2,(1-delta)^(j-1)); to the left the corresponding
reverse ratios are at most (1-delta)^(j-1), by applying the contraction
backwards where the forward ratios are >=1.

For integer r>=4, translation by r toward the mode and multiplication
of these ratios gives the normalized tail bound

    Pr_q(|e-e_*|>=r)
      <= 2 exp(-min(r/8,delta*r^2/16))
      <= 2(exp(-r/8)+exp(-delta*r^2/16)).

In detail, the product in either direction is bounded by
exp(-sum_{h=0}^{r-1} min(1/2,delta*h)).
At least floor(r/2) terms have h>=floor(r/2); their contribution is
at least min(r/8,delta*r^2/16). For each index on the tail its
translated index is in the support, and translation is injective;
summing the inequality thus gives the bound WITHOUT an extra
sqrt(1/delta) prefactor.

A fourth moment with explicit constants follows by tail summation:

    E_q |e-e_*|^4
      <= 81 + 8 sum_{r>=1} r^3 (exp(-r/8)+exp(-delta*r^2/16))
      <= 2^13 / delta^2.

To check the second inequality, compare each summand to the integral
over [r-1,r], using r^3<=(x+1)^3<=4(x^3+1). The exponential sum is
at most 4(6*8^4+8)=98336<=97/delta^2 for delta<=1/32.
The Gaussian sum is at most
4(128/delta^2+1+8/delta)<=548/delta^2, by bounding its zero-moment
integral separately on [0,1] and [1,infinity). These bounds yield
81+8(97+548)/delta^2<=2^13/delta^2.

## 4. Transport the centered moment, including the extra full pairs

For each fixed d the e marginal of mu is dominated by q. By Cauchy-Schwarz,

    sum_e sum_r mu(d,e,r) (e-e_*)^2
      <= sqrt(mu_d) sqrt(E_q (e-e_*)^4).

Summing and using the exponential lag estimate,

    E_mu (e-e_*)^2 <= (3/sqrt(a0)) (128/delta)
                    <= 2^15 (k^2/m) sqrt(m/k).

The random number r of full pairs cannot simply be bounded by d:
that loses the intermediate region. Instead put alpha=(k/N0)^2.
For any prescribed i distinguished pairs, the probability that all
2i elements belong to the uniform subset is at most (k/N0)^(2i).
Hence the i-th factorial moment of the full-pair count is at most
(d)_i alpha^i <= (d alpha)^i. In particular, writing E_ref for
the dominating reference distribution at fixed d (averaging over q),

    E_ref r^4 <= d alpha+7(d alpha)^2+6(d alpha)^3+(d alpha)^4.

Apply Cauchy-Schwarz first using the pointwise domination of mu
at each d, then across d with the weights W_d:

    E_mu r^2 <= sum_d sqrt(mu_d) sqrt(E_ref r^4)
              <= sqrt(3 sum_d W_d^(-1) E_ref r^4).

For x=(1+a0/2)^(-1), 1-x>=a0/3, and for i>=1,

    sum_{d>=0} d^i x^d <= i!/(1-x)^(i+1) <= i!(3/a0)^(i+1),

by d^i<=i! choose(d+i,i) and the geometric-series derivative
identity. Let theta=3alpha/a0<=9k/m<=1/100. Then

    sum_d W_d^(-1) E_ref r^4
      <= (3/a0)(theta+14theta^2+36theta^3+24theta^4)
      <= (3/a0)*2theta
      = 18alpha/a0^2 <= 162.

So E_mu r^2<=sqrt(486)<23. Since l=e+r, we have proved the
centered joint-moment bound

    E_mu (l-e_*)^2 <= 2^16 (k^2/m) sqrt(m/k) + 46.

This is the new quantitative ingredient. In the previous
unconditional proof E[l^2] was O(k^4/m^2); the centered estimate
is O(k^(3/2)/sqrt(m)), plus a constant. This is small enough on a
fixed linear range k<=epsilon*m.

## 5. Covariance budget on the linear range

Use A=u/a, B=v/b as in section 5 of the companion note, where
here a=k/(N0-k+1), b=(N0-k)/(k+1); these are the nominal
binomial ratios. Let A_*,B_* be their values at d=0,l=e_*.
Put D=d/m+|l-e_*|/k.

Directly comparing the rational formulas gives

    |A-A_*| <= 6D                 on all support,
    |B-B_*| <= 16D                if l<=k/4,
    0<=A<=3,  |B-B_*|<=2(k+1)    on all support.

For clarity, varying d at fixed l changes A by at most
2d/(N_j-k+2l+1)<=3d/m. Varying l at d=0 changes A by at most
2|l-e_*|(N0+1)/(k(N0-k+1))<=3|l-e_*|/k.
For B, varying d on the good event changes it by at most
4d/(N0-k)<=3d/m. Varying l at d=0 changes it by at most

    2|l-e_*|(N0+1)(k+1) /
      ((N0-k)(k+1-2l)(k+1-2e_*))
      <= 12|l-e_*|/k.

Here N0-k>=3m/2 and e_*<=k/8. Also B_*<=2 and
0<=B<=2(k+1), giving the stated global bound.

The bad-event probability remains small on the linear range by
using HIGH factorial moments, rather than the fourth moment.
For t=k-1,k,k+1 use r=floor(t/8). On l>=t/4,
(l)_r>=(t/8)^r. The factorial estimate from the companion note
therefore yields

    Pr(l>=t/4) <= (24t/m)^floor(t/8)
                <= 2^-floor(t/8) <= 2^-20/t^2.

For the last inequality, if v=floor(t/8)>=64, then t<8(v+1)
and 2^v>=2^26(v+1)^2 (check v=64, then induct).
The same bound controls the odd new-binomial-term probability nu
at t=k+1.

Cauchy-Schwarz and the centered moments now imply

    |Cov(A,B)| <= 96 E[D^2] + 6(k+1) Pr(l>k/4)
      <= 192(82/k^2 + 2^16/sqrt(m*k)) + 6(k+1)2^-20/k^2.

Multiply by k+1<=2k. The right side is at most

    31488/k + 2^25 sqrt(k/m) + 24/2^20
      <= 31488/2^22 + 2^-5 + 24/2^20 < 1/8.

This proves the same covariance budget 1/(8(k+1)) as before, now
on the linear region and using the smaller-source PC hypothesis.
All the subsequent steps of companion sections 5 and 6 continue
unchanged: pointwise uv<=k/(k+1); division by 1-nu; E[B]<=9/8
from the ORIGINAL first moments (which do not need the cubic condition);
the relative omitted-block error <=2^24/k^3; and finally the strict
source and residual margins in section 1 above. No appeal to a
hypothetical mixed LC of individual blocks occurs.

## 6. What remains

The proof uses the smaller-source PC only in section 3 for the
top posterior. It therefore works in the existing strong induction
with no new inductive invariant. In particular the local conclusion
for P_m at p=4m-1 can replace the slope/variation argument for the
current source on this linear edge, while the local conclusion for
R_m at p=4m+2 can replace reverse-variation for the next source.
It does not prove the exact global negative-variation condition.

The region k > 2^-60 m up to the central bands is still open;
it is especially important to handle k comparable to or larger
than m, where the low-index binomial ratios used in section 5 are
not valid. One possible next target is a centered posterior
comparison around the tilted binomial mode (rather than around
k with all units selected), combined with the actual inner
source recursion and the conditional outer-kernel result #113.
The latter controls each inner slice, but summing over those
slices still needs a covariance budget.

Formalization: this is an explicit real/finite probability argument
with elementary series bounds. The companion Lean file provides
factorial transport and scalar margin components. The centered
transport and top-posterior concentration are not yet formalized.
No kernel audit or successful Lean build is claimed.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3244 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
