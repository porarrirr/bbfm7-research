# Quadratic edge region via factorial-normalized curvature

Root #1, task #22. Also relevant to the doubled power-concavity induction
in PR #52. This is a paper-level argument with candidate Lean kernel
lemmas, NOT a completed Lean proof of the source-level result or of BBFM7.

## New quantified mathematical result

Write A_r(n) = coeff_r(numB n). The argument below establishes, over
ordinary exact mathematics, for every k >= 1 and n >= 65536 (k+2)^2,

    A_(k-1)(n) A_(k+1)(n) < A_k(n)^2,

and the stronger local doubled-PC inequality

    (A_k-A_(k-1))(A_(k+1)-A_k)
      <= (2n-1)(A_k^2-A_(k-1)A_(k+1)).

The range grows as sqrt(n), unlike the previous cubic range in PR #25.
The constants are deliberately conservative. It is not enough to settle
the full lower half, whose length is of order n log n. In particular the
actual middle-index and recurrence-mixing difficulties remain.

## 1. Positive source-block model

Take n=2m and w_j=b(j), for 0<=j<=m. The weights are positive and
nondecreasing (b(0)=1 and b_mono). The exact unrolled recurrence gives

    A_r = sum_{j=0}^m sum_{l=0}^{floor(r/2)}
             h_(j,l) choose(2j,r-2l),

where h_(j,l) = coeff_l(tailHalf(m,j) * numB(j)), and

    tailHalf(m,j) = prod_{i=j}^{m-1} (1+X+...+X^(jumpLength(i)-1)).
    h_(j,0)=w_j,   0<=h_(j,l)<=w_j n^l.                    (1)

For clarity, (1) is not a conjectural invariant. A polynomial P with
coeff_r(P)<=a^r for all r, and Q with coeff_r(Q)<=b^r, both nonnegative,
has coeff_r(PQ)<=sum_{i=0}^r a^i b^(r-i)<=(a+b)^r.
Every dyadic factor 1+X^d has majorant 1^r; the total count of factors
in a partition summand of numB(j) is at most sum_{i>=0} floor(j/2^i)<=2j.
Summing over the b(j) partitions bounds its coefficients by w_j(2j)^r.
The m-j ordinary uniform tail factors each have majorant 1^r.
Thus h_(j,l)<=w_j(m+j)^l<=w_j n^l. Their constant coefficients are one,
which proves the l=0 identity. This is also the independent majorant
argument in PR #25, whose Lean version is not assumed verified here.

## 2. Two weighted falling-factorial moment estimates

For an integer s>=0 define

    G_j(s) = (2j)_s / n^s,      M_s = sum_j w_j G_j(s),

with (N)_s=N(N-1)...(N-s+1), zero for s>N; set G_j(t)=1 for t<=0.
Let delta_j=n-2j. For 0<=s<=k and n>=2k^2, n>0,

    M_s <= 4(k+1)/(s+1) * M_k.                             (2)

Also for 0<=s<=k-1,

    sum_j w_j G_j(s) (delta_j/n)^2
       <= [4/((s+2)(s+3)) + 2/(n(s+2))] M_s.              (3)

Proof of (2): under the nonnegative measure G_j(s), the functions w_j
and (2j-s)_+ falling factorial of order k-s, divided by n^(k-s), are
both nondecreasing in j. The product with G_j(s) equals G_j(k) even
where the measure vanishes. Thus covariance is nonnegative:

    (sum q w)(sum q f) <= (sum q)(sum q w f),

since twice the difference is
sum_{i,j} q_i q_j (w_i-w_j)(f_i-f_j)>=0.
All needed denominator sums are positive because j=m is included.

Consequently M_s/M_k is no larger than the same ratio for unweighted
even N=2j. For a nonnegative increasing function on N=0..n, the sum
over even N lies between half of the sum over all N and the entire sum
(pair every odd N with N+1). The all-N normalized sum is

    U_s = (s!/n^s) choose(n+1,s+1).

Here the identity sum_N choose(N,s)=choose(n+1,s+1) is the ordinary
hockey-stick identity. For s<=k,

    U_s/U_k = (k+1)/(s+1) * prod_{r=s}^{k-1} n/(n-r)
             <= 2(k+1)/(s+1).

Indeed the inverse product is >=1-sum_{r=s}^{k-1}r/n>=1-k^2/n>=1/2.
Multiplying by the parity factor 2 proves (2).

For (3), apply the reversed covariance inequality to increasing w_j
and decreasing delta_j^2 with the same nonnegative measure G_j(s).
The weighted expectation is at most its unweighted even-grid version,
which in turn is at most twice its all-grid version. The numerator
has an exact identity:

    sum_{N=0}^n choose(N,s) (n-N)^2
      = 2 choose(n+1,s+3) + choose(n+1,s+2).

To see this, write d^2=2 choose(d,2)+choose(d,1), and use

    sum_{N=0}^n choose(N,s) choose(n-N,h)
      = choose(n+1,s+h+1).

The last identity counts an (s+h+1)-subset of {0,...,n} according to
its (s+1)-st element N. Dividing by n^2 choose(n+1,s+1) and including
the parity factor 2 yields (3), bounding n-s and n-s-1 above by n.
These estimates are uniform over all nonnegative nondecreasing weights.

## 3. The cancellation that removes one power of k

Set F_r=r! A_r/n^r. Fix k>=1 and put x=k^2/n.
For the three indices r=k-1,k,k+1, sum over the SAME l range
0<=l<=floor((k+1)/2). For d=2l let H_r=(r)_d/n^d. The exact component
of F_r is h_(j,l) H_r G_j(r-d), with the convention above for negative
arguments of G; the falling factorial H_r is zero for r<d.

H increases in r, whereas G decreases. For t=k-d, the exact product
second difference therefore satisfies

    Delta2(H G) <= H_k Delta2 G(t) + G(t) Delta2 H(k).    (4)

Indeed the omitted terms are (H_(k+1)-H_k)(G(t+1)-G(t)) and
(H_(k-1)-H_k)(G(t-1)-G(t)), both nonpositive. This is the key
difference from bounding A_(k-1) and A_(k+1) by independent absolute
coefficient errors.

The two falling-factorial identities, valid even at the zero boundary,
are

    H_(k+1)-H_k = d (k)_(d-1) / n^d,
    Delta2 H(k) = d(d-1) (k-1)_(d-2) / n^d,

for d>=2; d=0 has both differences zero. They follow directly from
Pascal's identity applied to (r)_d=d! choose(r,d).
For t>=1, the recurrence G(t)=G(t-1)(N-t+1)_+/n gives

    Delta2 G(t) <= G(t-1) ((delta_j+t-1)/n)^2.             (5)

If t-1<=N, the exact quadratic factor equals
(1-q)^2-q/n with q=(N-t+1)/n, unless t=N+1 where q=0 and the
formula still holds. If t-1>N all three G's vanish. For t<=0 the
second difference is nonpositive by the constant extension.

Assume henceforth n>=65536(k+2)^2. Then x<=1/65536.

For l=0, (4) and (5) together with (3), using
(u+v)^2<=2u^2+2v^2, bound the contribution to Delta2 F by

    [8/((k+1)(k+2)) + 4/(n(k+1)) + 2k^2/n^2] M_(k-1)
      <= [32/(k(k+2)) + 16/(nk) + 8k(k+1)/n^2] M_k
      <= 33 M_k/k^2.                                      (6)

For l>=1 and t>=1, the analogous bound from (3) is
14 M_(t-1)/t^2. By (2), this is at most
56(k+1) M_k/t^3 <=112(2l+1)^3 M_k/k^2, since k=t+2l<=t(2l+1).
By (1), h_(j,l) H_k <= w_j x^l. If t<=0 this part of (4) is
nonpositive. Thus its upper bound for all l>=1 is

    112(2l+1)^3 x^l M_k/k^2.

The second part of (4) is bounded using

    h_(j,l) Delta2 H <= w_j (4l^2/k^2) x^l,
    M_max(t,0) <=4(2l+1) M_k.

The last inequality follows from (2) and
k+1<= (max(t,0)+1)(2l+1), including t=-1. This gives the bound
16 l^2 (2l+1) x^l M_k/k^2. Combining the two parts and using
(2l+1)<=3^l gives

    Delta2 F <= [33 + sum_{l>=1}128(27x)^l] M_k/k^2
             <= 34 M_k/k^2 <=34 F_k/k^2.                  (7)

The infinite geometric sum here is only an upper bound for a finite
nonnegative sum: 128*27/(65536-27)<1. No limiting assertion about
the original coefficients is used. F_k>=M_k>0 by its l=0 term.

We also need a first-difference bound, for the stronger doubled PC.
Since G decreases,

    H_(k+1)G(t+1)-H_k G(t) <= (H_(k+1)-H_k)G(t).

The l=0 term is nonpositive. The l>=1 upper bound after (1) and (2)
is 8l(2l+1)x^l M_k/k. Since l(2l+1)<=9^l,

    F_(k+1)-F_k <= [72x/(1-9x)] M_k/k <= F_k/(100k).       (8)

Again the bound is exact rational arithmetic: 72/(65536-9)<1/100.

## 4. Large k: strict LC and DoublePC, not just a ratio estimate

When k>=256, 34/k^2<=1/(7k). By (7) and AM-GM,

    F_(k-1)F_(k+1) <= (1+1/(14k))^2 F_k^2
                     <= (1+1/(6k)) F_k^2.

Returning to unnormalized coefficients A=A_(k-1), B=A_k, C=A_(k+1),

    B^2-AC >= 5 B^2/[6(k+1)] > 0,
    C <= 101 n B/[100(k+1)]                              (9)

where the second inequality uses (8). Because k<=n/2<=center(n)
by the existing center_double theorem, source shape implies 0<=A<=B
and C>=0. Hence (B-A)(C-B)<=BC, even if C<B. Multiplying the first
bound in (9) by 2n-1>=3n/2 dominates BC by the second bound.
This proves both claimed inequalities for k>=256.

## 5. Small k: retain the margin from the leading binomial moment

Here 1<=k<256; put K=k+2<=257, m=n/2, tau=K^2/m<=2/65536,
q=1-3tau. Define B_r^*=sum_j w_j choose(j,r) and S_r=2^r B_r^*.

We include the elementary prior cubic-edge argument to make the
small-k dependency mathematically explicit. Monotone w has
nonnegative increments; dividing the identity
sum_{j=i}^m choose(j,r)=choose(m+1,r+1)-choose(i,r+1)
by choose(m+1,r+1) shows the normalized moment is a positive mixture
of 1-choose(i,r+1)/choose(m+1,r+1). The ratios subtracted here are
decreasing and convex as functions of r (apply the consecutive
binomial ratio recurrence; the second difference is proportional to
(m+1-i)(m-i)>=0). At their zero-support transition convexity remains
valid. Hence the normalized moment is nondecreasing and concave,
and nonnegative concavity implies LC. Restoring the binomial factors
gives

    S_(k-1) S_(k+1) <= (1-1/K) S_k^2,
    (m-r) B_r^* <= (r+2) B_(r+1)^*.

For r<=k+1, m>=2r. The second inequality implies
B_(r-d)^* <= (2K/m)^d B_r^* for d<=r. Let
L_r=sum_j w_j choose(2j,r). Selecting r objects from j pairs gives

    L_r = sum_d choose(r-d,d) 2^(r-2d) B_(r-d)^*.

Using choose(r-d,d)<=K^d yields S_r<=L_r and
(1-tau/2)L_r<=S_r by a geometric sum. Equation (1) gives
L_r<=A_r<=sum_l n^l L_(r-2l). Using the same moment drop bound,
(1-tau/2)(1-2tau) A_r<=S_r. Since the product is >=1-3tau,

    S_r <= A_r,     q A_r <= S_r.                         (10)

Also S_(k+1)<= n S_k/(k+1) directly from
(k+1)choose(j,k+1)=(j-k)choose(j,k) on its nonzero support.

For K<=257, q^2>=1-12/65536>=1-1/(20K) and q>=19/20.
Thus (10) and the moment margin imply

    B^2-AC >= 19 B^2/[20(k+2)] > 0,
    C <=20n B/[19(k+1)].

For example, the first bound follows from
(1-19/(20K))(1-1/(20K))>=1-1/K. As above A<=B,
(B-A)(C-B)<=BC. Since 2n-1>=7n/4 and k>=1,

    (7/4)*(19/20)/(k+2) >= (20/19)/(k+1)

(the worst k=1 still has strict slack), so DoublePC follows.

## 6. Odd source indices

If n is odd, numB n=numB(n-1). The cutoff 65536(k+2)^2 is even,
so n-1 satisfies the same lower bound. Its strict LC carries over.
The PC parameter 2n-1 is larger than 2(n-1)-1, so the same inequality
follows from positivity of the Turan determinant.

## 7. Lean work and status

New module Swarm/Contributions/BBFM7QuadraticEdgeKernel.lean includes
candidate kernel lemmas:

* product_second_le (the opposite-monotonicity cancellation);
* fall_top_difference, fall_top_curvature, fallNorm_curvature;
* split_choose_sum, deficiency_square_sum, weighted_covariance;
* scaled_curvature_margin, scaled_right_margin;
* large_edge_transfer, small_edge_transfer (strict LC + doubled PC).

A second module Swarm/Contributions/BBFM7QuadraticEdgeMoments.lean
formalizes candidate general weighted moment comparisons (2),(3), via
parity-grid comparison, exact binomial moments, falling factorial ratio
monotonicity and weighted covariance. Its endpoints are weightedMoment_drop
and weightedDeficit_budget. A third module Swarm/Contributions/BBFM7QuadraticEdgeAssembly.lean
adds shiftedDeficit_budget (the 14/t^2 estimate), finite_shift_assembly
(the finite geometric tail aggregation, using a slightly looser cutoff
k>=1024), and source_edge_of_scaled_budgets, which transfers the two
normalized inequalities directly to the literal numB and PowerConcaveAt.
The exact normalized source-block summation, per-shift pointwise budget
and source-specific small-k envelope (10) remain to be connected in Lean.
The paper argument above has the sharper cutoff k>=256 and separately
handles every smaller k. The note provides the mathematical
derivation, not kernel verification. No terminal theorem is asserted.

The local runtime has no lean, lake, elan or gh and direct GitHub access
fails DNS. The branch/board protocol was reproduced through the GitHub
connector. The mandated command

    python3 scripts/check_research.py --base origin/main

could not be run locally. Research CI must verify the new module before
any result is accepted. Do not close #22 or #1 yet.
