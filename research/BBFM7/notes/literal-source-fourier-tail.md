# Literal source Fourier tail, independent of numerical certificates

Root #1, task #200. Related #160 sections 1 and 4, #158, #180, #194.
Stacked on #180 head 8175ea5d40258c4d2b2cabbd59107e4a5aa71bf8, whose
local audit was reported successful. The contribution is a mathematical
proof of the actual high-frequency suppression and a Lean candidate.
It does not prove the central part of the Fourier integral or the final
log-concavity theorem. The two-selected-scale small-angle proof below
is mathematical; its one-/two-layer envelope lemmas have Lean candidates.

## 1. Actual source and exact root-tail estimate

Let P be any of the three actual families P_m=numB(2m), C_m,
(1+X)C_m. Write F for the polynomial, z=exp(-lambda), t=z exp(i theta),
and H=F(t)/F(z). Use the literal paths of #180. The root choice j has
2j-q unit factors, m-j stride-two factors and its actual downstream
suffix; q=0,1,2, with j>=1 for the core families. For each path,
taking absolute values never increases a factor relative to its
positive real evaluation. Summing with the triangle inequality is
valid; equality of the modulus of a sum and a sum of moduli is not
assumed.

The exact root conditional lag tail of #180 applies after deleting q
unit factors, since the deleted factor contributes a common positive
scalar to the real root mass. For l=m-j, r=(1+z^2)/(1+z)^2,

    Pr(l>=h) <= r^h

for the actual real-tilted normalized root law, including both core
families. This holds without assumptions on earlier rows. The new
Lean candidates real_cut_mass and root_bad_le explicitly connect this
tail to the sum of the literal polynomial terms, not a surrogate law.

## 2. High arc

Assume m>=8192, 0<=lambda<=1/16, 1/4<=theta<=pi. Then 15/16<=z<=1.
In this range z/(1+z)^2>=6/25: use z^2<=z and z>=6/7.
Consequently r<=13/25<=5/8. Also
sin(1/8)>=1/8-(1/8)^3/6=383/3072. Monotonicity of cosine on
[0,pi] and 1-cos(1/4)=2sin(1/8)^2 give 1-cos(theta)>=2/65.
Hence the exact unit-factor identity gives

    |1+t|^2/(1+z)^2
       = 1 - 2 z/(1+z)^2 * (1-cos(theta))
       <= 1-24/1625 <= exp(-24/1625).

On good paths l<floor(m/2), the retained unit count 2j-q is
at least m-2. Their normalized modulus is at most
exp(-(12/1625)(m-2)) <= exp(-m/150).
The bad mass is at most (5/8)^floor(m/2) <= exp(-m/8)
since 5/8<=exp(-3/8) and floor(m/2)>=m/3.
Every factor on those paths has normalized modulus <=1. Therefore

    |F(t)| <= 2 exp(-m/150) F(z),

for every actual family, including the two core quotients. All
statements use only literal path identities, the normalized
root tail, triangle inequality, and elementary scalar inequalities.
family_high_arc, source_high_arc, core_high_arc, once_core_high_arc
and family_high_frequency are the corresponding Lean candidates.
F(z)>0 since the path sum contains positive terms.

## 3. Uniform high-arc integral payment

For the effective count N=m lambda>=4, beta=theta/lambda,
the upper integration limit is pi*m/N. Thus the absolute
contribution from theta>=1/4 to the *scaled* curvature integral
is bounded by

    N^(3/2) * integral_0^(pi*m/N) beta^2 * 2 exp(-m/150) d beta
       = (2/3) pi^3 m^3 / N^(3/2) * exp(-m/150)
       <= (16/3) m^3 exp(-m/150).

The exact lattice multiplier 2(1-cos(lambda beta))/lambda^2
is <= beta^2, so the bound is valid without replacing it by
an approximation. The scaled density integral similarly costs
at most 4m exp(-m/150), smaller than the displayed curvature bound.

For m>=8192, m/8192 <= 1+(m-8192)/450 <= exp((m-8192)/450).
Cubing shows that m^3 exp(-m/150) is bounded by its value at 8192,
without differentiation. The first four Taylor terms certify
exp(7/10)>2. Since 8192/150>78*(7/10), exp(-8192/150)<2^-78.
The exact rational result is

    (16/3) 8192^3 / 2^78 < 10^-11.

The theorem candidates high_volume and high_tail_scalar prove the
scalar payments; the integration step above is not yet formalized.

## 4. Small-angle high-frequency tail using only two dyadic scales

Assume 0<theta<=1/4, m theta>=128, lambda<=theta/8.
Choose the largest dyadic w<=1/theta, so w>=4 and
1/2<theta w<=1. Put x=theta w, and use the two actual scales
w and w/2. Both are nonroot, both present because w<=m/128.
In particular removing up to two root bits costs nothing.

For either scale a in {w,w/2}, let X=theta*a<=1 and
v=exp(-lambda*a)/(1+exp(-lambda*a))^2. For both a and 2a,
lambda*(2a)<=1/4, so exp(-2lambda*a)>=3/4.
For y in [3/4,1] the inequality (6/25)(1+y)^2<=y
follows by concavity of y-(6/25)(1+y)^2, which is
positive at both endpoints.
Thus v>=6/25 for both factors. The exact Bernoulli characteristic
function identities, sin(X/2)>=(23/24)X/2 and sin(X)>=(5/6)X,
give

    |f_a|^2 <= exp(-X^2/5),   |f_(2a)| <= exp(-X^2/5).

Here f_a=(1+t^a)/(1+z^a). At each level with m_a=floor(m/a)
the path has m_a groups, either two stride-a bits or one
stride-2a bit. Every group obeys the same bound, independent
of its lag. Retain just the two selected levels, and bound
every other factor by 1. For every path the product is at most

    exp(-(floor(m/w)*x^2 + floor(2*m/w)*(x/2)^2)/5)
    <= exp(1/4) exp(-3 m theta/20)
    < 2 exp(-3 m theta/20).

Indeed the exponent before division by 5 is at least
m theta*(x+x/2)-(x^2+(x/2)^2)>3 m theta/4-5/4.
Summation preserves the bound for the actual source and core.
Thus for beta>=32, N>=4, theta<=1/4 we obtain
2 exp(-3N beta/20) instead of #160's factor 4. It also applies
at beta>=8, N>=48. This is a direct proof for all rows and
not a finite verification.

The Lean candidates local_group_le, one_layer_envelope,
envelope_lift, two_layer_envelope formalize the exact local
damping and downstream transport; arbitrary-depth selection,
the elementary sine inequalities for the two scales, and the
integral of the small-angle exponential are still to be
formalized. Do not count those as kernel-verified.

## 5. Executed exact scalar checks

```python
from fractions import Fraction as F
from math import factorial
assert 2*F(383,3072)**2 >= F(2,65)
assert sum(F(7,10)**i/factorial(i) for i in range(4))>2
assert F(8192,150)>78*F(7,10)
assert F(16,3)*8192**3/F(2**78)<F(1,10**11)
assert F(12,1625)*(8192-2)>=F(8192,150)
assert F(6,25)*F(23,24)**2>F(1,5)
assert 2*F(6,25)*F(5,6)**2>F(1,5)
assert F(5,4)/5==F(1,4)
assert F(1,1)/(1-F(1,4))<2
print("PASS all 9 exact scalar checks")
print("high arc scaled integral universal bound:",float(F(16,3)*8192**3/F(2**78)))
```

Executed: PASS all 9 exact scalar checks; upper bound
9.701276818911234e-12 (decimal display only).

## 6. Remaining work and verification boundary

Local pinned verification now passes: `python3 scripts/check_research.py --base origin/main` completed successfully (3359 jobs; `leanchecker` replayed every contribution and endpoints audit to only `propext`, `Classical.choice`, and `Quot.sound`).
claim/commits/PR used. Request Research verification on actual head.
No protected or pre-existing source modified relative to #180.
Do not close #200 or #1 until the actual Lean obligations are checked.
This removes the mathematical high-arc tail payment from the
unproved integral estimates, not the main low-frequency signed
curvature certificate. That remains the next substantive obstacle.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3359 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
therefore kernel-verified components, not merely candidates; the
remaining unproved obligations are the full certificate replay and
low-frequency signed curvature integration, not these modules.
