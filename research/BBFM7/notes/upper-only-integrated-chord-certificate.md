# Upper-only integrated chord certificate for all small tilts

Root #1; task #314; claim 7302926196. This is a successor to #415's
mathematical full-domain checker, not a threshold extension. The goal is
to remove substantial formalization obligations. Verified Lean base:
#410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6, Research 46587606637
success. This base already contains the actual source unbounded theorem
for N>=100000 and the finite-window conditional margin bridge.
#415 pinned 20f976998b0fd66accad5f705a3eeef93f94fa77 supplies the
external checker; the new Lean modules do not import or depend on #415.

## Scope

Original P=numB(2m), q=0, 0<lambda<=1/8, N=m*lambda>=128,
integer k=mu-4/lambda>=1, precisely the #354/#359 reference mean and
variance. Write h_j=exp(-lambda*j)*P[j]/P(exp(-lambda)).

The full mathematical signed-curvature candidate obtained by the new
simplified exact replay is

    pi V^(3/2) (2 h_k-h_(k-1)-h_(k+1))
      >= 933607859909182231/50000000000000000000 > 9/500.

This is an external exact rational certificate conclusion with
the inherited analytic derivation, not a Lean-kernel accepted theorem.
It covers continuous parameter boxes and the entire unbounded band,
not a sample of rows. It makes no claim to improve #415's margin:
the improvement is the reduction in proof obligations.

## 1. Single-layer integrated reserve, directly on the literal bit list

Let M_i=levelRow i m, L_i be the actual lag, t_i=lambda*2^i,
s=theta sqrt(V), beta=theta/lambda. The actual list consists of
2(M_i-L_i) original stride-w bits and L_i merged stride-2w bits.
If o,g are any lower angular group payments (original pair and merged
bit respectively), the exact pointwise algebra is

    (M-L)o+Lg >= M min(o,g)+(M-L)(o-g)_+.

The neglected term is L(g-o)_+, hence nonnegative. Sum over every
level, retaining the extra positive term at any one selected level j.
Apply the existing retained_weight_payment on the *actual* list.
The new actual_group_recovery and actual_retained_recovery express
this directly using actual_bitSum and CapOK, not a separate path law.

For the checker angular coefficient at a selected relative level use
sincLower(x)=1-x^2/6+x^4/120-x^6/5040. It is nonnegative and antitone
on [0,2]. The global sin lower bound follows by successively
integrating the alternating Taylor inequalities, starting from
sin x>=x-x^3/6 for x>=0. Hence if 0<=y/2<=B<=2,

    1-cos y=2 sin(y/2)^2 >= y^2/2*sincLower(B)^2.

The candidate angular_sinc_lower proves this scalar bound with an
outward variance lower input. The uniform omission cap is also direct:
for t>=0, exp(t/2-1)>=t/2 by the exponential tangent; consequently
t^2 v(t)<=t^2 exp(-t)<=4 exp(-2)<9/16. Therefore the angular payment
of EVERY logistic bit is <= (9/32)*(theta/lambda)^2, including
arbitrarily high strides. No cutoff or independence premise is used.
This matches the per-omission subtraction in the checker.

Use the same d and c as #415 (for a single selected level):
    c = round_down(t_lower*(o-g)_+*(1-t_upper/N0)/(2*v_u)).
Here o,g denote the dimensionless group coefficients from #415;
their actual angular payments are beta^2*t_i^2/2 times these
coefficients. The scalar floor bound and beta^2>=s^2/(N v_u)
give the normalized retained bound exp(-d*s^2)*W_j(s), where

    W_j(s)=exp(-c*s^2*(1-F_j)), F_j=L_j/M_j.

The actual joint law satisfies 0<=F_j<=1, and verified #292
actual_scaled_lag_moments and joint_marginal give

    E F_j <= min(1, (3/2)/(p_j M_j)) <= a_j.

The proof actual_fraction_mean is in the new module.
No quadratic angular lag moment or sum of cross-layer moments
is required. Convexity alone gives

    E W_j(s) <= a_j+(1-a_j)*exp(-c*s^2).

For J_r(d;I)=integral_I s^r exp(-d*s^2) ds, integrate this
pointwise inequality BEFORE replacing frequency by interval bounds:

    integral_I s^r exp(-d*s^2) E W_j(s) ds
      <= a_j J_r(d;I)+(1-a_j)J_r(d+c;I).

The actual reward expectation is continuous and in [0,1]; its
integrability follows from Gaussian domination. Take the minimum
of the un-recovered bound and these single-level alternative
bounds. For the square reward use twice c. This bypasses
#415's positive-series quadratic theorem, weighted second
angular moment, cross-level Cauchy--Schwarz, and three-Gaussian
payment. It is not a product of marginal bounds.

## 2. Remove product-measure Cauchy--Schwarz

Keep the actual adverse displacement X=(lambda*meanLoss-4)_+,
and let A be the known L2 upper bound (for N>=400 use normalized
X/sqrt(N), as in #359). For any T>0,

    E[X W] <= E[X^2]/(2T)+(T/2) E[W^2],

by the nonnegative square (X-TW)^2 under the SAME joint law.
Multiply by H(s)=s^6 exp(-d*s^2), integrate and use any rational
upper bounds J>=integral H, K>=integral H E W^2. Then

    integral H E[X W] <= A^2 J/(2T)+TK/2.

The existing checker already has R=round_up_sqrt(J*K), R>0,
R^2>=J*K. For positive A,J choose the rational witness

    T=A*J/R.

The resulting right side is A*R/2+A*J*K/(2R)<=A*R.
This uses EXACTLY the same scalar A*R bound as the previous
Cauchy--Schwarz checker; no new numerical test or product
measure is needed. The alternate first-moment bound An*J
covers a zero interval J; zero A can be handled directly by
zero second moment, or by an arbitrarily small positive upper
bound. The executed checker uses the same positive outward
sqrt and the min of both payments. The new scalar_young_witness,
joint_young and integrated_young formalize the nonnegative-square
route. Integrability of a general mixed reward still needs the
actual application (the signed error itself is already continuous).

## 3. Remove the LOWER Gaussian tail estimate completely

The new exact replay uses only the convex secant for every finite
frequency interval. No subtraction of an upper tail minus a lower
tail. For 0<=a<b let

    v = (b^(r+1)-a^(r+1))/(r+1)
    w = ((b^(r+3)-a^(r+3))/(r+3)-a^2*v)/(b^2-a^2).

Then 0<=w<=v, since w is the integral of s^r*(s^2-a^2)/(b^2-a^2).
Convexity of exp in s^2 gives

    J_r(d;[a,b]) <= E_a*(v-w)+E_b*w,

for any outward upper endpoint exponentials E_a,E_b. Split at
the midpoint and sum. The new GaussianCertificatePrimitives
module proves secant_mass_eq_integral, secant_mass_bounds,
gaussian_secant_upper. The only half-line primitives required
are upper Mills for r=0, exact r=1, and the positive recurrence

    J_(r+2)(d;[a,infty))
      = a^(r+1)*exp(-d*a^2)/(2d)+(r+1)/(2d)*J_r(d;[a,infty)).

These are new candidates using the verified #410 integration
by parts proof with its lower endpoint retained. The lower Mills
proof and tail subtraction rounding are no longer necessary.

## 4. Exact executed replay

All tests use Python Fraction and integer isqrt, never float acceptance.
The fixed normalized frequency slabs and displacement/reference
bounds of #415 are unchanged. Four N bands, 128 closed pivot cells
per band, full 512-cell cover. Executed first-order chord with old
min(upper-lower tail, secant) finite quadrature:

    [128,144]  128/128  2545012535644470973/10^20
    [144,208]  128/128  1214281033811791821/12500000000000000000
    [208,400]  128/128  4215416749530330521/12500000000000000000
    [400,inf]  128/128  5145696496443402857/25000000000000000000

Then executed the simpler SECANT-ONLY finite quadrature, with
single-level first moment only, 16 batches of 32 cells:
    
    [128,144]  128/128  933607859909182231/50000000000000000000
    [144,208]  128/128  7979932948143245607/10^20
    [208,400]  128/128  31492286406021785013/10^20
    [400,inf]  128/128  1886511411218755159/10^19

All 512/512 pass, no failed cells; global min >9/500
at u=[51/64,205/256] on [128,144]. The final band denotes
an entire half-line per pivot box, not a sampled finite range.
All batch area assertions passed. The retained positive margin
(~0.01867) is ample for this simplified envelope. It is
intentionally smaller than #415's ~0.060285.

Reproduction: extract the Python block in
research/BBFM7/notes/integrated-quadratic-angular-envelope.md
at #415 head 20f976998b0fd66accad5f705a3eeef93f94fa77 into
integrated-angular.py. Replace ONLY the following function:

~~~python
@lru_cache(maxsize=250000)
def moment(d,a,b,r):
 return rawint(d,a,b,r)

def integrated_reward(gs,N,a,b,d,r,vu,power=1,mode=0):
 J=moment(d,a,b,r);ans=J
 for row,o,g in gs:
  diff=max(F(0),o-g)
  if not diff:continue
  m0=N/row['tu']-1;assert m0>0
  f=F(1) if row['pl']==0 else min(F(1),hi(F(3,2)/(row['pl']*m0)))
  c=lo(power*row['tl']*diff*(1-row['tu']/N)/(2*vu))
  if c>0 and f<1:
   ans=min(ans,hi(f*J+(1-f)*moment(d+c,a,b,r)))
 return ans
~~~

For the secant-only replay also replace the last line of arc() by

~~~python
 return secant(a,(a+b)/2)+secant((a+b)/2,b)
~~~

Optionally decorate arc with lru_cache(maxsize=250000).
Run python3 integrated-angular.py N U 128 start end 0,
where (N,U)=(128,144),(144,208),(208,400),(400,0) and
(start,end)=(0,32),(32,64),(64,96),(96,128). Mode 0 is only a
label after the above replacement; the integrated_reward no
longer uses it. The unchanged exact sqrt-based cross payment
is justified by the rational Young witness in section 2.

## 5. Formal status and remaining obligations

New Lean candidates on the verified #410 base:

- BBFM7IntegratedChordSource: explicit sine lower polynomial
  and global omission cap; actual group recovery and normalized
  retained inequality; actual first-moment fraction budget;
  integrated_actual_chord derives reward integrability; direct
  joint/integrated Young payment with rational witness;
  actual_signed_error_integrable and actual_finite_window_lc_of_margin
  remove #410's separate hperr_int premise.
- BBFM7GaussianCertificatePrimitives: exact polynomial secant
  integration, positive half-line recurrence and upper-only
  tail primitives.

These modules have not been locally compiled or axiom audited.
Local Lean/Lake/gh are absent and direct Git DNS fails; mandatory
check_research.py could not run. Require exact-head Research CI.

The hlow_margin/hmarg premise remains. Completing the proof
still requires the inherited actual signed-deficit/displacement
budgets (#354/#359 or the alternative #416), outward rational
exp/sqrt and all relative-level/floor/tail comparison soundness,
the actual signed low/mid/high arc integrated scalar assembly,
and kernel replay of all 512 cells. No claim of unconditional
source-level Lean curvature or terminal proof; keep #314/#1
open. This PR explicitly reduces the required proof architecture
rather than announcing another finite threshold.
