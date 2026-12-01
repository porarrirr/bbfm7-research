# Literal signed low-arc integration by a global variance-shortfall chord

Root #1, task #314, claim 7303529048. Complementary to #421 (high arc),
#422 (scalar replay), #423 (signed deficit decoder), #424 (positive variance
shift). Stacked on #420 head a4d476f8e1fe6d609f82db3e3827911353592876,
whose Research CI is pending at the start of this work. The verified base
is #410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6, run 46587606637.
No claim of a new threshold, completed hlow_margin or terminal proof.

## 1. The actual negative variance shift

Write N=m*lambda, t_i=lambda*2^i, p_i=1/(1+exp(t_i)), v_i=p_i(1-p_i),
M_i=floor(m/2^i), L_i the actual lag, and V the literal reference variance.
The verified actual_variance identity is

    V_L = V + varShift(L),
    lambda^2 varShift(L) = sum_i t_i^2 (4 v_(i+1) - 2 v_i) L_i.

Define the nonnegative deterministic sum (unscaled units)

    Bminus = sum_i 4^i (2 v_i - 4 v_(i+1))_+
                         min(M_i, 3/(2 p_i)).

By max(0,sum x_i)<=sum max(0,x_i) and the *actual* marginal first
moment E[p_i L_i]<=3/2 from #292, plus L_i<=M_i on every supported path,

    E[(-varShift)_+] <= Bminus.                                  (1)

No independent-lag law or new signed-displacement moment is assumed.
For every N>=N0>0, floor capacity M_i<=N/t_i gives

    lambda^2 Bminus/N <= sum_i L(t_i,N0),
    L(t,N0)=t^2 max(0,2v(t)-4v(2t))
                   min(1/t,3/(2N0 p(t))).                         (2)

If t<=1/16, L=0 exactly, using the #416 fine-group inequality
(2v(t)<=4v(2t)). If t>0, L<=2t exp(-t). For any a>=64,

    sum_{i<h} L(a*2^i,N0) <= 4a exp(-a)
       <= 256 exp(-64) <= 256/3^32 < 10^-8.

The finite dyadic weighted exponential sum is already proved in #292.
The middle relative scales j=-3..6 are the only nontrivial rows in (2):
if t in [tl,tu], p(t)>=pl, v(t)<=vh and v(2t)>=v2l, use the exact
scalar upper bound

    tu^2 max(0,2vh-4v2l) min(1/tl,3/(2N0 pl)),

using only 1/tl if pl=0. Thus the new scalar sum matches the existing
outward row format. No Gaussian angle-reserve recovery term is needed.

## 2. Two-point convex envelope for the actual mixture

The global reserve of #420 is V_L/V>=16/25 on the literal support.
Define F(L)=(-varShift(L))_+/((9/25)V). By the reserve, 0<=F(L)<=1.
Put f=min(1,Bminus/((9/25)V)); (1) proves E F<=f<=1.

For every theta, write s=sqrt(V)*theta. Since
V_L/V >= 1-(9/25)F, convexity of the exponential gives

    exp(-V_L theta^2/2)
       <= (1-F) exp(-s^2/2) + F exp(-(8/25)s^2).

Since abs(cos)<=1 and exp(-(8/25)s^2)>=exp(-s^2/2), taking
the SAME jointExpect used in the source Fourier identity proves

    |mixGaussian(theta)| <= W_f(s),
    W_f(s)=(1-f)exp(-s^2/2)+f exp(-(8/25)s^2).                     (3)

The crucial point is to use the negative shift expectation, not
the worst-path minimum variance alone. The latter loses positivity in
the most difficult small-tilt cells. No selected level, product of
marginals, or separate recovered angular coefficient is needed for (3).

## 3. Signed half-line integral to literal low arc

Let a=9lambda/32, s0=sqrt(V)*a and
J_r(d;x)=integral_(x,infty) s^r exp(-d*s^2) ds.
The full signed Gaussian supporting-plane theorem of #354, with
#420's reserve, is

    sqrt(pi/2)*gaussianScore <= integral_0^infty normalizedCurve(s) ds.

By the exact scaling identity normalizedCurve(s)=s^2 mixGaussian(s/sqrt(V))
and (3), its tail beyond s0 is bounded by
(1-f)J_2(1/2;s0)+f J_2(8/25;s0). The lattice inequality

    0 <= theta^2-2(1-cos theta) <= theta^4/12

is valid independently of the sign of the Gaussian mixture. Multiplying
the defect by the absolute bound (3), changing variables exactly, and
extending the nonnegative fourth moment to the half-line costs at most

    [(1-f)J_4(1/2;0)+f J_4(8/25;0)]/(12V).

Call the sum of these two payments Ref(f,s0,V). Then

    V^(3/2) integral_0^a 2(1-cos theta) mixGaussian(theta) dtheta
       >= sqrt(pi/2)*gaussianScore - Ref(f,s0,V).                   (4)

This is the actual signed Gaussian contribution, not an assumption that
the integrand is nonnegative. The two correction integrals are fully
specified positive Gaussian moments.

For an outward lower vl<=lambda^2 V/N, replace vl by
vnew=max(vl,23/18) using #420. Let neg bound lambda^2 Bminus/N using (2).
For N>=N0, outward lower snew=(9/32)*sqrt_down(N0*vnew) and

    fup=min(1, up(neg/((9/25)*vnew))),
    1/(12V) <= 1/(768*N0*vnew)   (lambda<=1/8).

The reference payment is monotone increasing in fup, decreasing in the
lower cutoff. Consequently the exact outward scalar reference payment
in section 4 below bounds (4). Ordinary Gaussian tail upper bounds
and the upper-only recurrence from #418 suffice. The signed low-arc
theorem then combines (4) directly with the verified
actual_source_signed_lower_shift and the actual signedPathErrorS integral:

    sqrt(pi/2)*gaussianScore - Ref
       - V^(3/2) integral_0^a 2(1-cos theta) E[signedPathErrorS] dtheta
    <= V^(3/2) integral_0^a 2(1-cos theta) ExactFourier.phase dtheta.

No hperr_int premise: reuse the finite-path continuity proof from #418
(the exact failed #418 logs did not flag that continuity section).
This is the literal low-arc connection. The signed Taylor error's
outward integrated bound, middle arc, high arc (#421 candidate),
score displacement bounds (#423 candidate), and cell replay still have
to be assembled to conclude unconditional hlow_margin.

## 4. Independent exact replay of the full mathematical candidate

Use the Python reproducer in #415's integrated-quadratic-angular-envelope.md,
with #418's single-layer chord and secant-only changes. Also remove the
K>=4096 shortcut in geom(r,K) and replace its ml with
max(F(0),lo(r*(1-h)/(1-r))), as in the #422 corrected finite clipped
geometric computation. Keep the original rational Taylor exponential
enclosure (not the new #422 integer evaluator).

In verify(), replace ONLY the final ref calculation with:

```python
 vnew=max(vl,F(23,18))
 snew=B*sqrtlo(N*vnew)
 neg=F(1,10**8)
 for row in rs:
  if row['j']<-3:continue
  gap=max(F(0),2*row['vh']-4*row['v2l'])
  cap=1/row['tl']
  if row['pl']>0:cap=min(cap,F(3,2)/(row['pl']*N))
  neg+=hi(row['tu']**2*gap*cap)
 f=min(F(1),hi(neg/(vnew*F(9,25))))
 ref=hi(f*tail(F(8,25),snew,2,True)+(1-f)*tail(F(1,2),snew,2,True)
        +(f*I(F(8,25),4)+(1-f)*I(F(1,2),4))/(768*N*vnew))
```

Retain the existing G, signed low error, and outer-tail formulas and the
existing cell acceptance guards. Executed 16 exact Fraction batches of
32 pivot cells, four bands [128,144], [144,208], [208,400], [400,infty).
All 512 passed, no rejected cells. Exact band minima:

    128..144: 20758236888073539/5000000000000000000
    144..208: 443052270275987619/6250000000000000000
    208..400: 1256783817004700827/4000000000000000000
    400..inf: 18865445068151354621/100000000000000000000

Global minimum >1/250 at pivot cell i=81 ([209/256,210/256]),
N=[128,144]. The smaller margin is intentional: remove the Gaussian
side's selected-level recovery obligations rather than improve margins.

Also executed all 128 cells of [128,144] with #424's D=1 replacement:
minimum 121094641910702311/100000000000000000000 >1/1000, zero failures.
The remaining three bands preserve positivity analytically because their
above minima exceed 0.07, and replacing the nonnegative old D by 1
(or 1/N in the unbounded band) can reduce the old downward-rounded G by
at most (1253/1000)*(3/2)/128 + 10^-20 < 0.015 (vl>1).
No claim that those other three combined bands were independently rerun.
Thus the two changes can be used together at the paper-certificate level.

These exact external computations are evidence for the continuous-box
candidate and not Lean replay or trusted proof inputs. In particular
the unchanged inherited signed-deficit and error bounds still need
their analytic interval semantics proved.

## 5. New Lean modules

- BBFM7VarianceShortfallReference:
  literal_negative_shift_le, literal_gaussian_abs,
  low_arc_gaussian_of_reserve, literal_small_tilt_gaussian_payment.
- BBFM7VarianceShortfallScalar:
  normalized_negative_budget, normalizedLoss_fine_zero,
  normalizedLoss_coarse_tail, normalizedLoss_row,
  referencePayment_outward, shortfall_outward.
- BBFM7VarianceShortfallSignedArc:
  actual_signed_error_integrable, literal_signed_low_arc.

New theorem statements concern the actual source law, not an independent
path model. The last theorem connects the original signed integral to the
unconditional Gaussian lower bound and explicit reference payments, but
does not bound the still-open signed error integral numerically.

Local Lean/Lake/gh absent, direct Git DNS failed. Mandatory
check_research.py and new axiom audit were not run. Require exact-head
Research CI and independent review of this candidate and #420.
All changes relative to #420 are additions. Keep #314/#1 open.
