# Literal signed deficit transport to the unmodified directed finite dominator

Root #1, task #314, claim 7303565609.
Pinned #422 head 1cb6923a12538215182ddb238f26d8b8b42baf75;
pinned #423 head e49df68ff093d1d1e0e82d4c8ed601c4e0f6813c;
#416 exact successful parent 7d2e5826cb262819aa1f253c3faf90ecfef01390
(Research 46590379697). The common analytic base #410 passed.
This branch adds the missing finite-count probabilistic/statistical
semantics, not another curvature threshold or imported margin table.
The original margin evaluator is unchanged. All files are additions
relative to the current main, with no protected paths modified.

## A. Distinct laws must not be identified

The normalized truncated comparator used by #416/#423 has weights
r^i / sum_{j=0}^K r^j for 0<=i<=K. The clipped infinite geometric
used by #422 has weights (1-r)r^i for i<K and r^K for i=K.
For r in [0,1), the second law dominates the first for every
increasing payoff, by the exact likelihood-ratio comparison:
use a_i=r^i and b_i=r^i*((1-r) if i<K else 1).
The multiplier is nondecreasing, so a_j b_i <= a_i b_j for i<=j.
The b weights have total one over i=0..K. This uses the already
verified weighted_lr_compare from #416.

For all K, the clipped law satisfies the recurrence
E_{K+1} f = (1-r) f(0) + r E_K f(i+1).
This proves normalization, linearity, monotonicity, and directly
identifies its first and second moments with the actual
DirectedExp.clippedMean and clippedSecond definitions.
Independent comparator products may be formed after domination;
the actual source lags and excesses have NOT been made independent.

BBFM7ClippedGeometricLaw: truncated_le_clipped, clip_first,
clip_second, truncated_joint_le_clipped, actual_decoded_clipped_le,
affine_first, affine_shifted_second. The last two compute exact mean
and variance for Z=C0+sum_i c_i G_i under the clipped product.
The exact decoded source comparison uses #423's literal endpoint.

## B. No new numerical statistics or signed-moment premise

BBFM7DirectedDeficitArithmetic proves candidates for powLoop_encl,
powBox_encl, geom_sound on #422's unmodified definitions. The fuel
invariant is k<2^fuel; Nat.lt_log2_self supplies the actual fuel bound.
The lower and upper power accumulators are kept nonnegative and
rounded outwards after every multiplication. The actual geom triple
bounds the clipped law's lower mean, upper mean, and variance.
No infinite-mean substitution is used for a finite K.

For shift four, set
  F2(x)=max(16,(x-4)^2), H1(x)=(x-4)_+, H2(x)=H1(x)^2.
All three are monotone on x>=0, whereas (x-4)^2 is not.
For any nonnegative affine score Z with mean mu in [ml,mh] and
variance v0<=v,
  E Z^2 <= v+mh^2,
  E (Z-8)^2 <= v+max((ml-8)^2,(mh-8)^2),
  E Z(Z-8) <= v+max((ml-4)^2,(mh-4)^2)-16.
The endpoints bound the squared distance by convexity. The identity
  F2(Z)=16+(Z(Z-8)+abs(Z(Z-8)))/2
and Cauchy--Schwarz yield exactly the A2 formula in #422.
Similarly H1=(Z-4+abs(Z-4))/2 and H2<=(Z-4)^2 yield An and Ap.
This is a proof of the actual rounded scalar payment, not a
postulated comparison-law signed-square budget.

BBFM7ClippedDeficitPayment: roundedPay_sound. Its outward square
roots and arithmetic are those of #422. BBFM7DirectedFiniteDominator:
fold_stats_sound, finite_dominator_eq, finite_dominator_payoffs.
These unfold the actual row list and fold and reserve the original
1/40 residual. Only the SELECTED rows require rho<1; some unused
coarse rows have a rounded rho=1, so a guard on every row is false.
No computation divides by 1-rho on those unused coarse rows.

## C. Relative window under the actual measure, including absent rows

For physical pivot index j0 with u=lambda*2^j0 in (1/2,1],
the table row q=0..18 corresponds to physical i=j0+q-12.
Let s=max(0,j0-12), p=max(0,12-j0). For a cut h in 1..4,
the selected relative window has length h+13, of which p initial
rows may be absent. The present physical window has length h+13-p.
All actual excesses after any history are compared conditionally
using #416 actual_excess_product_le with the actual prefix state.
The comparison result is constant in the preceding history, hence
averaging over it preserves the bound. Unused suffix levels are
marginalized exactly. Absent relative rows are padded by zero and
then dominated by adding the corresponding nonnegative independent
comparison coordinates.

BBFM7SourceDeficitWindow: actual_excess_trim, actual_block_truncated_le,
pad_clip_le, source_window_clipped_le, source_window_score_le.
This avoids bounding the actual depth by 19 or assuming that every
relative fine row is physically present.

## D. Deterministic carry and the SAME-law residual

Let X=lambda*meanLoss, and use the exact actual conditional excess e.
At every actual level (including arbitrary lag inputs for the inequality),
L_i <= ceil(L_(i-1)/2)+e_i. Root L_0=e_0.
Let P be the preceding lag for the selected window (zero if absent).
Induction gives the padded-window estimate
  L_q <= 1 + sum_{j<=q} 2^{-(q-j)} e_j + P*2^{-(q+1)}.
The constant 1 pays the geometric sum of all half-unit carries.
For outward nonnegative coefficient A_q, finite sum interchange yields
  sum_{q selected} A_q L_q
    <= sum A_q + sum_{j selected} c_j e_j + Cprev*P,
  c_j=sum_{q>=j} A_q/2^{q-j}, Cprev=sum_q A_q/2^{q+1}.
These are exactly the coefficients of the finite branch of #422.

For U<=400, omitted coarse rows within the table are bounded by
sum up(A_q*U/t_lower), since L_i<=floor(m/2^i)<=U/t_i.
All physical t>64 are bounded by 2U exp(-t) per level, with dyadic
sum <=4U exp(-64)<10^-8. This is the constant in initial.

The remainder R is the omitted fine contribution plus Cprev*P,
under the actual law, not a new independent error variable.
The verified #292 actual scaled lag second moment is <=3.
For all fine t<=1/8192, p(t)>=1/3 and therefore ||L_i||_2<=sqrt(27)<8.
The same is true for the predecessor. Since
a(t)=2t(p(t)-p(2t))<=t^2/2 (|p'|<=1/4),
the omitted fine contribution has norm <=4/(3*4096^2).
Also the actual row ac is <= t_upper^2/2+1/Q, where Q=10^20
because the min in row includes tu/4 and rounding up costs <=1/Q.
For q<=16 and t_upper<=2^q/4096,
  Cprev <= (2^17-1)/(4*4096^2)+(1-2^-17)/Q
         <1/512+1/Q.
Hence ||R||_2 <=4/(3*4096^2)+8*Cprev <1/40 uniformly.
No new numerical threshold or probabilistic assumption is needed.

It is important not to compare X and the comparison score by an
assumed coupling. Under the actual law let Z be the affine score
of the ACTUAL window excesses and Y=min(X,Z). The carry bound gives
0<=X-Y<=R. Then (Y-4)^2<=F2(Z), and H1(X)<=H1(Z)+R.
Minkowski and E R<=||R||_2 under jointExpect give all three payments
from the clipped comparison of the monotone payoffs. This is
BBFM7SourceDeficitPayment.actual_residual_payment and the endpoint
actual_finite_dominator_budget, directly on literal meanLoss.

BBFM7FiniteCarryResidual: actual_lag_step, actual_fine_lag_norm,
fine_sum_norm, finite_residual_norm. The geometric scalar sums
and concrete index/row alignment are proved mathematically above;
they still require the final Lean substitution into actual_finite_dominator_budget.
In particular do not claim the endpoint's hdom/hres have already
been eliminated on the concrete cells.

## E. Independent exact diagnostics performed

Python Fraction/integer tests (no float acceptance):
- 175 single-coordinate law cases (7 ratios, 25 caps),
  2,450 survival inequalities, exact PMF mean/second moment and
  directed geom bounds all pass.
- 64 small three-coordinate product cases, 2,784 enumerated paths:
  exact affine first/second moment and rounded A/An/Ap checks pass.
- 384 finite cells, 7,296 row guards, 1,536 cut budgets,
  23,808 individual folded moment computations. These are
  actual executable rational formula evaluations and residual
  guards, NOT a full cell curvature replay or kernel acceptance.
- Maximum of the actual coefficient-based residual upper bound:
  1204654998686684982277/1228800000000000000000000
  <1/40 (about 0.000980350748), at N band [128,144],
  pivot index 127, cut 4. This is an upper envelope, not a measured
  actual source residual.

To reproduce the cell residual check, use #422's patched exact
Fraction reproducer, specifically rows, lo/hi, geom, and sqrt.
Here rows uses relative indices -12..6, not the Lean indices 0..18.
The two elementary law/product tests can be reproduced independently
by finite PMF enumeration.

~~~python
from fractions import Fraction as F
from itertools import product
def pmf(r,K,clip):
 if clip:
  return [(1-r)*r**i if i<K else r**K for i in range(K+1)]
 w=[r**i for i in range(K+1)]
 return [x/sum(w) for x in w]
for r in map(F,[0,F(1,7),F(1,2),F(8,15),F(3,4),F(19,20),F(999,1000)]):
 for K in range(25):
  a,b=pmf(r,K,False),pmf(r,K,True)
  assert sum(a)==sum(b)==1
  for n in range(K+2): assert sum(a[n:])<=sum(b[n:])
  M=sum(i*x for i,x in enumerate(b))
  S=sum(i*i*x for i,x in enumerate(b))
  assert M==r*(1-r**K)/(1-r)
  assert S==r*((1+r)-((2*K+1)-(2*K-1)*r)*r**K)/(1-r)**2
# Import rows from the patched #422 reproducer, with main driver guarded.
worst=F(0)
for N,U in [(128,144),(144,208),(208,400)]:
 for i in range(128):
  rs=[dict(x) for x in rows(F(128+i,256),F(129+i,256))]
  for h in range(1,5):
   sel=[r for r in rs if r['j']<=h]
   for r in sel:
    assert 0<=r['r']<1 and 0<=r['ac']<=r['tu']**2/2+F(1,10**20)
   residual=F(4,3*4096**2)+8*sum(r['ac']/F(2)**(r['j']+13) for r in sel)
   assert residual<F(1,40)
   worst=max(worst,residual)
print(worst)
~~~

## F. Unbounded band and verification boundary

For U=none, the original checker uses infinite-geometric mean
r/(1-r), variance r/(1-r)^2, normalized fine and coarseNorm payments.
The finite clipped-law semantics suggests an exact bridge without
infinite probability spaces: enlarge the artificial comparator caps
K to infinity, use monotonicity of clipped payoffs, and take the
limit of the closed finite means and variances (r^K and K*r^K vanish
for r<1). This still requires a Lean limit proof and the normalized
coarseNorm transport. Do not substitute the infinite mean as a lower
bound for any actual finite comparator. The 128 half-line cells
are not covered by the new finite endpoint.

Exact-head #423 Research 46594487839 failed at decoder support
congruence (beta reduction); fixed the reported expression in this
branch. Exact-head #422 Research 46594209207 failed at DirectedExp
(noncomputable real definition, exp tangent elaboration, lint);
attempted the reported repairs in this branch. The scalar algorithm
was not changed. Neither repaired dependency has yet passed CI.
The shared files of #422 and #423 differ only in the two noted
analytic proof modules; use #422 versions, import #416 comparator
and #423 decoder explicitly. No integration into main performed.

Local Lean/Lake/gh absent and git ls-remote DNS fails. Required
local check_research.py and axiom audit cannot run here. All new
Lean files require exact-head Research CI and independent review.
Actual row alignment/floor and tail instantiation, U=none
normalization, #427/#428 signed arc assembly, all concrete cell
kernel acceptance and the final hlow_margin discharge remain.
No claim of unconditional small-tilt LC or Swarm.Results.BBFM7.proof.
Keep #314/#1 open.
