# Actual source Taylor payments by algebraic dyadic telescopes

Root #1; task #254; claim 7300323212. Based on #304 pinned
2becad06dd680283c5e33758c78d9d60201bf30c (Research run 46568728691 success).
This is a mathematical proof of the deterministic moment component and a
source-level Lean candidate, not a kernel-verified curvature theorem.
It replaces the failed derivative/telescope proof of #259 and pays
each original/merged group once, instead of twice. No independent lags.

## 1. Derivative-free telescope

Let u>=0, P(u)=1+u+u^2/2+u^3/6. The finite exponential Taylor lower
bound gives P(u)<=exp(u), with P(u)>0. If a,b>=0 and
b<=(a P(2u)-c)P(u), then a P(2u)-c>=0. Multiplying successively
by the upper exponential and exp(-u) yields
c<=a exp(2u)-b exp(-u).

The two exact polynomial identities needed are

    36[((1+3u)P(2u)-(27/2)u^2)P(u)-(1+6u)]
      = 162u^3+339u^4+243u^5+116u^6+24u^7

    36[((2+6u+9u^2)P(2u)-63u^3)P(u)-(2+12u+36u^2)]
      = 354u^4+972u^5+718u^6+372u^7+72u^8.

Both right sides have nonnegative coefficients. Define H2(x)=(1+x)exp(-x)
and H3(x)=(2+2x+x^2)exp(-x). Multiply the two inequalities by exp(-5u)
and set t=5u. This proves respectively

    (27/50)t^2 exp(-t) <= H2(3t/5)-H2(6t/5)
    (63/125)t^3 exp(-t) <= H3(3t/5)-H3(6t/5).

The bounds H2(x)<=1 and H3(x)<=2 for x>=0 follow from linear and quadratic
Taylor lower bounds for exp(x). The H's are nonnegative.
For any finite depth d the right sides telescope at t_i=2^i t, giving

    sum_{i<d} t_i^2 exp(-t_i) <= 50/27
    sum_{i<d} t_i^3 exp(-t_i) <= 250/63.

No derivative, numerical grid, integration, or infinite limit.

## 2. Pay the two-or-one group exactly

At level i write n_i=floor(m/2^i), l_i=lag_i, w_i=2^i,
z_i=z^(2^i), p_i=z_i/(1+z_i). The actual list in the verified
#310/#304 module has 2(n_i-l_i)-q_i original bits and l_i
merged bits, where only the root can have q_i>0. For any nonnegative
payoff f on these bits,

    (2(n_i-l_i)-q_i) f(p_i,w_i) + l_i f(p_{i+1},2w_i)
        <= n_i max(2 f(p_i,w_i), f(p_{i+1},2w_i)).

This is the convex combination of the two mutually exclusive choices
for each group, with deletion only reducing cost. Define
U,T by this finite sum of maxima with f=Factor.realCost, Factor.imagCost,
respectively. These are explicit reference functions of (m,d,z,theta),
not upper-bound hypotheses on a supplied list. Also #304's group
angular reserve is independent of l_i and q_i, with the already proved
deletion/omission charge (q+2)B. Let its exponential be D.
The existing shifted retained-two estimate therefore gives, for every
literal supported path, phase phi and valid root deletion q,

    | Re(exp(i phi) prod centered bits)
        - cos(phi) prod Gaussian bits |
      <= D (U + T^2/2 + |phi| T).

The proof uses pairI<=sumI^2/2; no independence of paths or lags and
no damping premise remains. It provides the concrete D,U,T for #325's
joint mixture theorem. The phase expectation still needs #305/#347
and actual source-law/mean transport. The present candidate uses
the verified conservative #307 factor costs, not the sharper
one-sided replacements of #329.

## 3. Sharper uniform small-tilt moments

For z=exp(-t), t>0, set g_i=(t w_i)^a exp(-t w_i). Since p_i<=z_i,
n_i w_i<=m, and w_(i+1)=2w_i, the group bound on the (a+1)-moment gives

    t^a B_(a+1) <= 2m sum_{i<=d} max(g_i,g_(i+1)).

The ratio g_(i+1)/g_i = 2^a exp(-t w_i) is nonincreasing. Hence
positive successive increments of g form one initial increasing
segment; their sum is at most max g. Equivalently for any finite depth,

    sum max(g_i,g_(i+1)) = sum g_i + sum (g_(i+1)-g_i)_+
                         <= sum g_i + sup g_i.

At t=0 both scaled sums are zero. For x>=0,
x/a<=exp(x/a-1) by the linear Taylor inequality, so
x^a exp(-x)<=a^a exp(-a) (a=2 or 3).
The positive finite Taylor sums at 2 and 3 give exp(2)>=7
and exp(3)>=135/7. Thus the peaks are bounded by 4/7 and 7/5.
Combine with section 1 to obtain

    sum max(g_i,g_(i+1)) <= 458/189  (a=2)
    sum max(g_i,g_(i+1)) <= 1691/315 (a=3)

and for every actual supported path (all finite depths, all valid q)

    B3 <= (916/189) m/t^2
    B4 <= (3382/315) m/t^3.

Compared to #259's constants 200/27 and 1000/63 this is a
substantial improvement, with no new hypothesis. In particular for
N=m t and V>=m/(2t),

    N B3^2 <= 188 V^3,  N B4 <= 43 V^2

because 8(916/189)^2=6712448/35721<188 and
4(3382/315)=13528/315<43. This is strictly stronger than the
old normalized (J) constants 576 and 72. The separate reference
variance bound is not a premise of the unnormalized moments.
The exact same inequalities for the actual Taylor cost budgets are
proved with multipliers |theta|^3/6 and theta^4/24, respectively.

## 4. Evidence and scope

Independent exact integer arithmetic checks:
- Both positive polynomial identities, coefficient by coefficient.
- 166500 exact group maximum comparisons: cap 0..24, every lag,
  every root deletion q=0..min(2,2(cap-lag)), z=a/b with
  b=1..12 and a=0..b, moment powers 3 and 4. All passed.
  Common denominator (a+b)(a^2+b^2); the original numerator is
  a(a^2+b^2), merged numerator 2^r a^2(a+b).
- Both normalized scalar payments above.

Modules: BBFM7SourceTaylor and BBFM7SourceTaylorTelescope;
endpoints literal_costs, literal_shifted_error, small_tilt_costs,
small_tilt_moments. These replace deterministic hypotheses with
actual finite reference sums and explicit constants, not a new
conditional Fourier comparison. Large-tilt numerical constants,
exact joint averaging, reference variance, Gaussian integration,
continuous interval replay and terminal curvature are still separate.
Local lean/lake/gh absent, direct Git DNS failed, so local pinned
check_research.py cannot be executed. These are Lean candidates
pending exact-head Research verification and peer audit. No root
or task closure requested.
