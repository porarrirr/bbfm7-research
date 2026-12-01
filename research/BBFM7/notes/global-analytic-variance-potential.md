# A global analytic dyadic potential discharges the 16/25 reserve

Root #1; task #314; claim 7303313083. Exact verified parent #410
ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 (Research 46587606637 success).
This is an alternative to #398's pivot selection / 32 rational cell checks
and #416's 192 reserve checks, not an extension of a numerical threshold.
The relevant theorem in #354 is actual_gaussian_integral_lower, whose explicit
hreserve premise is (16/25)*V <= varianceReserve.

## Global doubling inequality

Let p(t)=1/(1+exp(t)), v(t)=p(t)(1-p(t)) and define

    P(t) = (4/5)t + (77/2000)t^3 - (1/1000)t^5,
    H(t) = (279/100)p(t) + P(t)v(t).

For every t>=0,

    H(t)-H(2t) <= 2t v(t).                                      (1)

No mesh is required. Set E=exp(t)>0, and define

    F(t)= (2t-P(t))(cosh(2t)+1)
        + P(2t)(cosh(t)+1) - (279/100)sinh(2t).

Direct clearing of the positive denominator yields the exact identity

    [2t v(t)-H(t)+H(2t)] (1+E)^2 (1+E^2)^2 = 2 E^3 F(t).

To prove F>=0, put G=2000F. Write
G^(j)(t)=A_j(t)cosh(2t)+B_j(t)sinh(2t)+C_j(t)cosh(t)
          +D_j(t)sinh(t)+E_j(t).
All coefficients are integers. Initial polynomials:

    A_0=2400t-77t^3+2t^5
    B_0=-5580
    C_0=3200t+616t^3-64t^5
    D_0=0
    E_0=A_0+C_0.

Recurrence from the product rule:
(A,B,C,D,E) -> (A'+2B,B'+2A,C'+D,D'+C,E').
Initial derivative values G^(j)(0), j=0..11:

    0,40,0,228,0,33040,0,112880,0,44352,0,284080.

The 12th derivative has E_12=0 and the following exact coefficients:

    A_12 = 9019392t + 2387968t^3 + 8192t^5
    B_12 = 8417280 + 7839744t^2 + 245760t^4
    A_12+C_12 = 5464928t + 2304104t^3 + 8128t^5
    B_12+D_12 = 3186240 + 7017120t^2 + 241920t^4.

They are all nonnegative on the positive half-line. Thus

    G^(12) = A_12(cosh(2t)-cosh(t))+(A_12+C_12)cosh(t)
           + B_12(sinh(2t)-sinh(t))+(B_12+D_12)sinh(t) >=0.

All hyperbolic factors are nonnegative there by monotonicity.
Successively apply derivative monotonicity from j=11 down to 0,
using the exact initial derivative values above. This proves G>=0
on the entire half-line and hence (1). The Lean candidate explicitly
proves each derivative by ordinary calculus and ring normalization;
there is no executable proof shortcut or numerical oracle.

## Actual reference variance

Let d=Nat.log 2 m+1, t_i=lambda*2^i, N=m*lambda and

    V=2 sum_{i<d} floor(m/2^i) 4^i v(t_i).

As in verified #410 floor_Hpot_reference, the floor loss is bounded
by 2 sum_i t_i^2 exp(-t_i), and (1) telescopes:

    lambda^2 V >= N(H(lambda)-H(lambda*2^d))
                     -2 sum_{i<d} t_i^2 exp(-t_i).

The verified sum_scaled_two bounds the latter payment by 100/27.
For 0<lambda<=1/8, p(lambda)>=15/32 (exp(1/8)<=17/15)
and P(lambda)>=0. Consequently H(lambda)>=837/640.
Since m<2^d and N>=128, t_d>=128. For t>=128,
p(t),v(t)<=exp(-t), P(t)<=t+t^3, so

    H(t) <= (279/100+t+t^3)exp(-t) <= 5t^3 exp(-t)
         <= 5*10^10/t^7 <= 1/4096.

Here exp(t)>= (t/10)^10 follows by the elementary exponential
tangent and taking the tenth power. H(t) itself need not be
nonnegative at large t; only its upper bound is used.
The last scalar comparison is exact, with slack
85389603/549755813888. Therefore

    lambda^2 V >= N(837/640-1/4096)-100/27
                >= (23/18) N.

The final comparison uses N>=128 and has coefficient slack
837/640-1/4096-100/(27*128)-23/18 = 473/552960 >0.

In particular V >= (23/18)m/lambda. The exact #410 positive-variation
argument (before its old weaker V lower bound is substituted) proves

    V-R <= (23/50)m/lambda <= (9/25)V.

Thus R>=16V/25. No pivot, finite mesh, sampled row, independence of
actual lags, previous-row LC/PC or upper bound on N enters the proof.

## Independent exact arithmetic audit

The coefficient recurrence, initial values and combined high-derivative
coefficients were independently evaluated using Python SymPy rational
symbolic differentiation, and checked by a separate integer-coefficient
recurrence used to generate the explicit Lean proof. The following
standard-library-only reproducer checks the complete algebraic data:

```python
from fractions import Fraction as Q
def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]
def mul(a,k): return [k*x for x in a]
def deriv(a): return [(i+1)*x for i,x in enumerate(a[1:])]
a=[0,2400,0,-77,0,2]
b=[-5580]
c=[0,3200,0,616,0,-64]
d=[]
e=add(a,c)
initial=[]
for _ in range(12):
    initial.append(sum(p[0] if p else 0 for p in [a,c,e]))
    a,b,c,d,e=(add(deriv(a),mul(b,2)),add(deriv(b),mul(a,2)),
               add(deriv(c),d),add(deriv(d),c),deriv(e))
assert initial==[0,40,0,228,0,33040,0,112880,0,44352,0,284080]
assert not any(e)
assert all(x>=0 for p in [a,b,add(a,c),add(b,d)] for x in p)
assert Q(1,4096)-5*Q(10**10,128**7)==Q(85389603,549755813888)>0
assert Q(837,640)-Q(1,4096)-Q(100,27*128)-Q(23,18)==Q(473,552960)>0
```

## Lean endpoints and evidence boundary

New module BBFM7GlobalVariancePotential, namespace
Swarm.BBFM7.GlobalVariancePotential:
- potential_drop: global inequality (1)
- variance_lower: (23/18)*m/lambda<=V
- reserve_loss_le: exposed exact #410 variation bound, copied as
  ordinary proofs because its internal auxiliary lemmas are private
- actual_reserve: literal (16/25)*refVariance<=varianceReserve
- actual_gaussian_integral_small: instantiates #354's unchanged
  actual_gaussian_integral_lower at the literal log-depth; no hreserve
  or positive-V assumption remains.

This removes one concrete analytic hypothesis at the mathematical
proof level and submits its Lean candidate; it is not a new threshold
and not full Fourier positivity. The remaining actual signed-deficit
bounds, outward interval/floor/tail soundness, signed integral assembly
and complete kernel replay for the small-tilt certificate remain.
Local Lean/Lake/gh are absent and direct git DNS fails. Mandatory
local check_research.py and new axiom audit cannot be run in this
environment; require exact-head Research CI and independent review.
All changes relative to #410 are additions only. Keep #314/#1 open.
