# Binary carry telescope eliminates the positive variance-shift table

Root #1; task #314; claim 7303472606. Base: exact Research-successful
#410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 (46587606637).
This is a distinct result from the deterministic lower reserve work:
it eliminates the **upper signed variance displacement** D, not the
lower reserve a_min. No dependency on pending #415/#417/#418 modules.

## Mathematical identity

For t>0 set f(t)=t² v(t) with v(t)=exp(t)/(1+exp(t))², and
H(t)=t² exp(t)/(exp(t)-1)². Exact algebra gives

    f(t)=H(t)-H(2t),    0<=H(t)<=1.

For the latter, exp(x)+exp(-x)>=2 by (exp(x)-1)²>=0.
Integrating the derivative of exp(x)-exp(-x)-2x on x>=0 proves
exp(t/2)-exp(-t/2)>=t. Squaring after multiplication by exp(t/2)
gives H(t)<=1. Thus every finite sum of f on dyadic scales is
bounded by one without any interval approximation or omitted-tail bound.

Let M_i=floor(m/2^i), L_i the literal lag and J_i=M_i-L_i.
The actual source transition in jointExpect enforces
J_(i+1)<=floor(J_i/2). Consequently

    L_i-2L_(i+1) <= M_i-2M_(i+1) <= 1.

This is stronger than the marginal CapOK condition. The exact moment
formula of #410 is

    lambda² (V_path-V) = sum_i (f(2t_i)-2f(t_i)) L_i,
    t_i=lambda*2^i.

Reindexing gives the carry telescope
    -2 f(t_0)L_0
      + sum_(i=1)^(d-1) f(t_i)(L_(i-1)-2L_i)
      + f(t_d)L_(d-1).
With complete depth m<2^d, L_(d-1)<=1, so this is at most
sum_(i=1)^d f(t_i) = H(2lambda)-H(2^d lambda*2) <= 1.
The actual expectation thus has the same bound. The endpoint does not
depend on m, N, lambda<=1/8, prior-row LC or lag moments.

The Lean implementation uses the stronger inductive inequality
for the actual truncated prefix a<=m:

    E[carryShift(d,m,a,b,t)] <= H(2t)-2 f(t)(m-a).

Indeed the next prefix is (m-L)/2 and row m/2. The induction
pays the head (f(2t)-2f(t))L and the child negative term
-2 f(2t)(m/2-(m-L)/2). By the binary carry inequality and
L>=m-a this is <= f(2t)-2 f(t)(m-a), and the child H(4t)
telescopes to H(2t). The lower endpoint L>=m-a is proved directly
from the finite weighted conditional sum; it is not a coupling or
a new stochastic hypothesis. The last row is zero since m<2^d.

This replaces the previously verified E[varShift]<=9/lambda²
and eliminates the D table in the full small-tilt certificate.
The new actual_gaussian_lower theorem directly invokes the existing
actual_gaussian_integral_lower; only the distinct lower variance
reserve and displacement inputs remain.

## Exact replay of all 512 cells

Use the exact #415 reproducer in integrated-quadratic-angular-envelope.md
at 20f976998b0fd66accad5f705a3eeef93f94fa77, apply the #418 secant-only
single-layer chord patch as documented at 9683177ac90f3ef7f3ed3d755355952b35d0d149.
In verify(), replace ONLY the D block, starting with D=F(1,10**5)
after B4, through the unbounded pad adjustment, by

    D=F(1) if U is not None else 1/N

This uses E[lambda² varShift]<=1 directly in the finite bands and
E[lambda² varShift]/N_actual<=1/N_lower in the unbounded band.
No D level caps, p lower endpoints, sign threshold, or fine/coarse
positive-variance tail pads need to be verified. The other budget fields
and their analytic obligations are unchanged. The rounded G uses the
same supporting plane coefficient 13/5 and reserve 16/25 as #418.

Independently executed Python Fraction replay, 16 batches of 32 cells,
all exact acceptance comparisons, each batch checking exact pivot width:

| N band | passed | minimum exact margin |
|---|---:|---:|
| [128,144] | 128/128 | 314162509432439417/20000000000000000000 |
| [144,208] | 128/128 | 7700329260660459591/100000000000000000000 |
| [208,400] | 128/128 | 15598809290616211923/50000000000000000000 |
| [400,infinity) | 128/128 | 9378515930468095691/50000000000000000000 |

The old #418 result was independently reproduced in the hardest cell
u=[51/64,205/256] before changing D:
933607859909182231/50000000000000000000.
The new global minimum is >3/200 (about .0157081) at that same cell.
The change intentionally trades a little margin for an entire
analytical elimination of the variance-shift table.

## Verification boundary

BBFM7BinaryCarryVariance.lean contains the mathematical potential,
literal conditional support and complete-path induction,
actual_scaled_varShift_le_one, and its application to the existing
Gaussian signed integral. Local Lean/Lake/gh unavailable and
git ls-remote DNS failure; mandatory local check_research.py and
axiom audit not run. Require exact-head Research CI and peer review.
The scalar replay is external exact computation, not Lean kernel
acceptance. The lower reserve, displacement, other outward bounds,
signed integral assembly and remaining cell replay are still required.
No unconditional hlow_margin or terminal theorem claim.
