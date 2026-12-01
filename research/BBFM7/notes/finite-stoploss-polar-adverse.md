# Exact finite stop-loss for the literal adverse polar payment

Root #1, task #228, claim 7307557477. Distinct from #467's two-moment
recursion and the concurrent signed-square Bellman/breakpoint work.
Stacked on #467's pinned head 426aeecad5a9f73e62a47fbde782f9d9157572f3,
which itself builds on Research-successful #410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6.
The new modules do not import the failed #462 modules.

## 1. Finite shifted-test mechanism

For nonnegative finite weights with w(i+1) <= R*w(i), 0<=R<1,
write W=sum w(i), and T_t=sum w(i)*(i-t)_+, for integer t>=0.
Apply the verified finite affine-test inequality from #410 to
f(i)=(i-t-1)_+. It vanishes at zero and f(i+1)=(i-t)_+, hence

    T_(t+1) <= R*T_t,    T_0 <= R/(1-R)*W.

Consequently T_t <= R^t*R/(1-R)*W. On the integer lattice, for
0<=u<=1, the following is an exact identity, not an approximation:

    (i-t-u)_+ = (1-u)*(i-t)_+ + u*(i-t-1)_+.

Thus a nonnegative a with a*(t+u)<=1 satisfies

    sum w(i)*(a*i-1)_+
      <= a*R/(1-R)*R^t*(1-u*(1-R))*W.

The threshold can be shared across a whole continuous cell; no
floor function of a real stochastic variable, infinite sums,
normalization by an unknown probability, or independent model is
introduced. The complementary pointwise inequality
(a*i-1)_+ <= (a*i)^2/4 gives a bound that is uniform at the z=0
limit. The first two Lean modules are mathematical proof candidates
for these finite identities and their literal source transport.

## 2. Actual signed mixed moment on every dyadic depth

Use the exact root polar weight q^L0, q=1/(1-v_0/16), and its mass S.
The literal reweighted root has step ratio <= R=rho(z)*q<1. Let
p_i=probability(z^(2^i)), w_i=2^i, a_i=2*w_i*(p_i-p_(i+1)), and
M_i=floor(m/w_i). The actual meanLoss is sum_i a_i L_i, where all
a_i>=0. At the shift-one saddle, the adverse phase uses exactly
(meanLoss-1)_+. Pointwise,

    (sum_i a_i L_i - 1)_+
      <= (a_0 L_0 - 1)_+ + sum_(i>=1) a_i L_i.

Apply Section 1 to the root, with W the actual reweighted root
mass (before division by the original source normalizer). Apply
#467's literal first-budget recursion P_i to each child, retaining
the deterministic capacity bound M_i. No stochastic independence
or centered-square premise is needed. The endpoint
actual_weighted_adverse, and its literal shift-one version
actual_adverse_at_saddle, give

    E[q^L0 (meanLoss-1)_+] <= S * B,
    B = min(a_0^2 geomSecond(R)/4,
            a_0 R/(1-R) R^t*(1-u*(1-R)))
        + sum_(i>=1) a_i min(P_i,M_i).

The endpoint is on jointExpect itself, for every d,m and 0<z<=1/3.
The explicit threshold condition a_0*(t+u)<=1 is a scalar domain
condition, automatically satisfiable (t=u=0 already works), not
an assumed moment or previous-row LC. The new argument eliminates
the need to pay the adverse mixed term with a centered L2 norm.
The root-centered *second* moment in the quadratic Fourier term
is a distinct obligation and is not claimed closed here.

## 3. Full continuous large-tilt scalar diagnostic

For a cell [l,Z], choose aU=2*(p(Z)-p(l^2)) >= a_0 and
t=floor(1/aU), u=1/aU-t. Put pL=p(l), t0=1-2p(z),
D=1-v_0/16 and rho_0=(1+t0^2)/2. The exact identity

    a_0 R/(1-R) = (32/31)*t0

follows from a_0*rho_0/(1-rho_0)=t0. Also

    a_0^2 geomSecond(R)
      = (32/31)^2*t0^2*(D+rho_0)/rho_0
      <= 2*(32/31)^2,

using t0^2<=rho_0, D<=1, rho_0<=1. Thus the root quadratic
alternative is <=512/961. The ratio R is decreasing on this
domain: v=z/(1+z)^2 increases and (1-2v)/(1-v/16) decreases.
Use its directed upper value at l (clipped at 1) in the
fractional stop-loss envelope.

For each nonroot level, let A_i be the directed upper bound on
p_i P_i from #467. With ratiolo a lower bound on p_(i+1)/p_i,

    a_i min(P_i,M_i)/N
       <= 2*(1-ratiolo)*min(w_i*A_i/N,Z^(w_i-1)),
       N=m*z.

The RHS is nonincreasing on the entire half-line N>=N0, where
N0=max(49,2048*l). Hence its maximum is at N0: unlike the
centered-square cost, there is no breakpoint search whatsoever
for the mixed first moment. The dyadic tail w>=64 is bounded
by 4*Z^63 < 10^-12 using capacity only.

In the exact polar scalar budget of #462, replace the old
mixed coefficient S*Dnorm*J3/(6*sqrt(N0)*vl^2) by
S*J3/(6*vl^2)*min(Dnorm/sqrt(N0), D1), where D1 is the
new bound on B/N. Keep every other bound and all 32 cells
unchanged; use #467's two-moment recursion for Dnorm in both
baseline and replacement. Directed exact Fraction results:

    baseline  32/32  381078843641977/10000000000000000
    stop-loss 32/32  1036909726726427/10000000000000000

The worst cell is index 2 in both; all parameters in the same
unbounded half-lines are covered by the mathematical scalar
envelopes. This is not an assertion that the Lean cell checker
has accepted or that the full source LC theorem is complete.

### Reproduction

Start with the exact #462 script at pinned
e373e942a71bffeca8f4473d61c535be0d1d96e4,
research/BBFM7/notes/exact-polar-large-tilt.md section 5.
Apply the two-moment recurrence replacement from #467's
polar-root-weighted-quadratic-recursion.md. Define prob(x)=x/(1+x).
Before the terms loop, add:

```python
 first=[]
 R=min(F(1),hi(rho(l)/(1-pL*(1-pL)/16)))
 au=2*(pU-prob(l*l))
 t=int(1/au);u=1/au-t
 root=hi(min(F(512,961),S*(1-2*pL)*R**t*(1-u*(1-R))))
```

After terms.append in the loop (with A the new scaled first
budget from #467), add:

```python
  first.append((2*(1-rat),w*A,Z**(w-1)))
```

After the existing computation of D, add:

```python
 D1=hi(root/n+sum(A*min(b/n,c) for A,b,c in first)+pad)
```

Replace only c4 by:

```python
 c4=hi(S*J3/(6*vl**2)*min(D/sl(n),D1))
```

The exact script was executed twice (baseline and replacement)
with the same directed arithmetic. Additional exact finite-weight
diagnostic: r in {1/4,1/2,3/4,9/10,31/32}, n=1..6, w0=1,
each next weight is r times previous times one of {0,1/2,1};
t=0..3, u in {0,1/3,2/3,1}. All 87,360 cases satisfied the
fractional stop-loss inequality. This is diagnostic only.

## 4. Verification boundary and next obligation

Two new Lean modules and this note relative to #467. The
literal adverse first-moment proof candidates no longer take
an adverse moment or L2 bound as input. The remaining real-to-
rational interval soundness for D1 (including the explicit root
ratio algebra), centered-square bound, scalar replay and full
polar integration / high-arc closure remain. No terminal theorem
or unconditional full large-tilt LC is asserted.

Local Lean/Lake/gh were absent and git ls-remote failed DNS;
the mandatory check_research.py --base origin/main and kernel
and axiom audit have NOT been run. #467 is an unverified
dependency. Draft requires exact-head Research CI and independent
review. Do not merge or close #228/#1 until verified. No protected
source or preexisting module is edited.
