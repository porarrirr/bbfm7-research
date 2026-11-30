# Finite adaptive domination of the actual Fourier phase

Root #1; task #201; depends on #180 (8175ea5), distinct from #194/#199
characteristic-product and #200 high-frequency tails. This is not a
terminal proof, and the new Lean candidates have not been compiled locally.

## 1. No coupling construction needed

For a conditional excess E supported on 0..K let T(e)=Pr(E>=e).
Its exact masses are T(e)-T(e+1). For every f on 0..K,

    sum_e (T(e)-T(e+1)) f(e)
      = f(0)+sum_{e<K} T(e+1)(f(e+1)-f(e)).

This holds by ordinary finite summation by parts, including the endpoint
T(K+1)=0. If f is increasing and T(e)<=R^e, compare term by term with
the capped geometric tail U(e)=R^e (e<=K), U(e)=0 otherwise.
R=1 is the constant K, not an undefined geometric law.

For an adaptive sequence E_i (conditional tails may depend on the
whole past), let c_i>=0 be deterministic and x the initial offset.
For any increasing payoff f, replace the last conditional distribution
by its independent capped-geometric reference, then work backwards.
The reference value function at each stage is increasing in its
partial sum, since the stage distribution is independent of this sum.
Induction gives

    E f(x+sum c_i E_i) <= E f(x+sum c_i G_i),

where G_i are independent capped geometric variables. This is exact
and does not require an inverse-CDF coupling, probability-space extension,
or independence of the actual lags.

The literal source transition is not hypothetical: for current cutoff
a, minimum j=lo, reference capacity m, and actual excess e=a-j,
#180's eventMass(e)-eventMass(e+1) equals exactly

    r^(m-(a-e))*mass_next(floor((a-e)/2))

on 0<=e<=a-lo, and zero elsewhere. Divide by layerMass and move the
cutoff to floor((a-e)/2). That is the conditional transition on each
positive-mass history in the normalized dyadic path law of #180.
At the root use lo=0 for P_m, lo=1 for the root-deleted core; use lo=0
at subsequent stages. A real or complex modulus ratio r is permitted.
Take R>=r in [0,1] when such a bound is available; otherwise take R=1
and a deterministic cap K>=m. No assumed LC/PC or independence.

## 2. Shifted-square payoff

Do NOT apply stochastic order directly to (h-z)^2, which is not
increasing on the positive half-line. Define

    F_h(z)=max(h^2,(max(0,z)-h)^2).

It is increasing: for 0<=z<=2h the maximum is h^2; beyond that
the quadratic increases, and for h<0 it increases everywhere on
the positive half-line. For 0<=Y<=Z,

    (h-Y)^2 <= F_h(Z) <= h^2+(Z-h)^2.

For Z=x+sum c_i G_i with x>=0, the exact reference expectation on the
right is h^2+Var(Z)+(EZ-h)^2, by independent finite summation.
The reference means and variances add with coefficients c_i and c_i^2.
The finite geometric moments are exactly

    EG = sum_{e=1..K} R^e
       = R(1-R^K)/(1-R),
    EG^2 = sum_{e=1..K} (2e-1)R^e
       = R[(1+R)-((2K+1)-(2K-1)R)R^K]/(1-R)^2.

For R=1 use K,K^2. For R<1 the optional untruncated dominator
in #158/#160 follows mathematically by monotone comparison with
increasing finite caps and taking their limit; its mean and
variance are R/(1-R), R/(1-R)^2. The limit step is not in these
Lean files. The finite-cap route needs no such step.

The exact lag recurrence is l_i<= (l_(i-1)+1)/2+e_i
with l_0=e_0. For nonnegative phase coefficients b_i set
c_i=b_i+c_(i+1)/2 backwards. Multiplying each lag bound by c_i
and summing (the intermediate lag terms cancel) gives

    sum b_i l_i <= sum c_i e_i + (1/2) sum_{i>0} c_i.

With a preceding lag p instead of a root, add c_0 p/2 and include
the root half-unit. The new Lean lag theorem proves this inequality
on each individual finite path, not just in expectation. For the
mixed cutoffs in #160 treat above-cutoff terms by their deterministic
caps and absorb the corresponding constants in x. In #158 use the
nonnegative mean-deficit coefficients. The extra omitted fine/high
phase errors still need the actual analytic Minkowski/tail bounds;
they are not hidden in the finite phase comparison.

## 3. Lean candidate declarations and scope

- BBFM7PhaseDomination.lean: summation_parts, adaptive_le_independent,
  phaseEnvelope_mono, shifted_square_le_envelope, geoMean_tail,
  geoSecond_tail, independent_square, independent_envelope_bound.
- BBFM7SourcePhaseDomination.lean: event_mass_difference,
  normalized_weight, source_weight, source_next, source_phase_payment.
  The exact weight theorem identifies the literal normalized conditional
  law on positive-mass admissible histories; source_phase_payment is
  the finite weighted excess envelope specialized to that law. The
  stage parameters must be the literal dyadic schedule. At impossible
  states only, the totalized kernel can be clamped or use the reference
  distribution. A full theorem identifying the accumulated physical
  characteristic phase with this adaptive expectation, including omitted
  levels and the certificate's stage choice, remains to be integrated.
- BBFM7PhaseLagCharges.lean: capped_mean_formula, capped_second_formula,
  dyadic_lag_step, weighted_lag_payment, root_weighted_lag_payment.

## 4. Executed independent exact diagnostic

The following test is independent of Lean. It enumerates the actual
conditional mass and independent finite reference; all arithmetic is
Fraction. It checks adaptive domination, exact single-transition
weights, and geometric moments for arbitrary positive ratios including
ratios >1 (the reference cap is then deterministic).

```python
from fractions import Fraction as F
from functools import lru_cache
from random import Random
rng=Random(201)
count=0; tails=0; weights=0; moments=0
for m in range(1,25):
  d=m.bit_length()
  caps=[m>>i for i in range(d)]
  for _ in range(12):
    r=[F(rng.randrange(1,15),10) for i in range(d)]
    R=[min(F(1),v+F(rng.randrange(0,4),10)) for v in r]
    c=[F(rng.randrange(0,15),8) for i in range(d)]
    x=F(rng.randrange(0,15),8); h=F(rng.randrange(-10,60),8)
    @lru_cache(None)
    def mass(i,a,lo):
      if i==d:return F(1)
      return sum((r[i]**(caps[i]-j)*mass(i+1,j//2,0) for j in range(lo,a+1)),F(0))
    def check(i,a,lo):
      global tails,weights
      M=mass(i,a,lo)
      for e in range(caps[i]+1):
        T=mass(i,a-e,lo)/M if e<=a-lo else F(0)
        U=mass(i,a-e-1,lo)/M if e+1<=a-lo else F(0)
        w=r[i]**(caps[i]-(a-e))*mass(i+1,(a-e)//2,0)/M if e<=a-lo else F(0)
        assert T-U==w; weights+=1
        assert 0<=T<=R[i]**e; tails+=1
    for i in range(d):
      for a in range(caps[i]+1):check(i,a,0)
    check(0,m,1)
    def env(z):return max(h*h,(z-h)**2)
    def actual(i,a,lo,z):
      if i==d:return env(z)
      return sum((r[i]**(caps[i]-j)*mass(i+1,j//2,0)*actual(i+1,j//2,0,z+c[i]*(a-j)) for j in range(lo,a+1)),F(0))/mass(i,a,lo)
    def ref(i,z,fn):
      if i==d:return fn(z)
      return sum(((R[i]**e-(R[i]**(e+1) if e<caps[i] else 0))*ref(i+1,z+c[i]*e,fn) for e in range(caps[i]+1)),F(0))
    mu=F(0);var=F(0)
    for K,rr,cc in zip(caps,R,c):
      u=sum((rr**e for e in range(1,K+1)),F(0)); v=sum(((2*e-1)*rr**e for e in range(1,K+1)),F(0))
      if rr==1:assert u==K and v==K*K
      else:
        assert u==rr*(1-rr**K)/(1-rr)
        assert v==rr*((1+rr)-((2*K+1)-(2*K-1)*rr)*rr**K)/(1-rr)**2
      mu+=cc*u;var+=cc*cc*(v-u*u);moments+=1
    bound=h*h+var+(x+mu-h)**2
    assert ref(0,x,lambda z:h*h+(z-h)**2)==bound
    re=ref(0,x,env)
    for lo in [0,1]:
      assert actual(0,m,lo,x)<=re<=bound;count+=1
print(f'PASS: {count} adaptive phase comparisons; {tails} conditional tails; {weights} exact transition weights; {moments} geometric moment identities')
```

Executed output:
```
PASS: 576 adaptive phase comparisons; 94560 conditional tails; 94560 exact transition weights; 1128 geometric moment identities
```

## 5. Verification and next action

No local Lean/Lake/elan/gh found; git ls-remote failed to resolve
github.com. Therefore the required local pinned check could not be
run. Board claim/branch/commits/PR are through the GitHub connector.
Stacked on #180 to avoid modifying or duplicating its source path
proof. All three new proof modules and this note are additions;
protected sources, registry, verification script and original target
are untouched. No new axiom, placeholder or native proof shortcut
is intended. Request pinned Research verification for the precise
PR head/base. Next: run python3 scripts/check_research.py --base
origin/main after syncing the dependency, then integrate the
actual accumulated phase, its signed/omitted components and the
certificate parameters. Keep #201 and #1 open until the acceptance
criteria have actually been verified. External rational diagnostics
do not constitute kernel evidence.
