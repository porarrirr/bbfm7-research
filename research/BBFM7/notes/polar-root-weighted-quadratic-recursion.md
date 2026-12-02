# Exact two-moment recursion for the literal polar root-weighted law

Root #1; related #228, #410, #453, #462; claim 7307412404.
Base: exact Research-successful #410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6
(runs 46587606637 and 46608039804). The latest main at selection and
pre-submission was 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
#462's exact-head run 46618385666 failed; no #462 module is imported.

## 1. New mathematical mechanism

The remaining large-tilt polar payment needs moments under exactly
W=q^(L_0), not an independent geometric approximation. Set
S=E[W], p_i=z_i/(1+z_i), r_i=1-2p_i(1-p_i), z_i=z^(2^i).
At the root use q=(1-p_0(1-p_0)/16)^(-1) and R=r_0*q<1.
Write E_q[f]=E[W*f]/S, where E is literal jointExpect.

For a conditional excess e at any child, the verified finite
source ratio gives w_(j+1)<=r_i w_j. The affine tests j and j^2
give, with zero padding and no infinite distribution,

    E[e | L_(i-1)] <= g_i=r_i/(1-r_i),
    E[e^2 | L_(i-1)] <= h_i=r_i*(1+r_i)/(1-r_i)^2.

The actual floor offset c=floor(M/2)-floor((M-L_(i-1))/2)
satisfies 0<=c<=(L_(i-1)+1)/2. Expanding (c+e)^2 BEFORE
averaging, retaining the first moment in the mixed term, gives

    E[L_i | L_(i-1)] <= L_(i-1)/2 + 1/2 + g_i,
    E[L_i^2 | L_(i-1)] <= L_(i-1)^2/4
         +(1/2+g_i)*L_(i-1)+(1/4+g_i+h_i).

Root reweighting changes only the first marginal. The conditional
child weights and capacities remain identical to the verified source.
Thus the exact same inequalities hold after multiplying by W and
averaging. With P_0=R/(1-R), Q_0=R*(1+R)/(1-R)^2,

    P_i = P_(i-1)/2 + 1/2 + g_i,
    Q_i = Q_(i-1)/4 + (1/2+g_i)*P_(i-1)+(1/4+g_i+h_i)

give E_q[L_i]<=P_i, E_q[L_i^2]<=Q_i, for every retained i.
This is not the Minkowski recurrence from #453/#462:
the cross term uses P_(i-1), not sqrt(Q_(i-1)).
It is a direct all-depth quadratic recursion on the literal law.
No bound on a previous actual moment is a theorem hypothesis.

The Lean implementation avoids normalizing by S altogether:
rootMarginal_eq_joint identifies each weighted marginal with the
literal jointExpect, rootMarginal_append gives the exact conditional
step, root_weighted_all_depth inducts on both moments, and
actual_joint_root_weighted_moments exposes the result on jointExpect.

## 2. Scale-invariant tail closure

Define A_i=p_i P_i, B_i=p_i^2 Q_i. With
t=p_i/(2p_(i-1)), e=p_i*g_i, E=p_i^2*h_i, s=p_i/2+e,

    A_i=t*A_(i-1)+s,
    B_i=t^2*B_(i-1)+2*t*s*A_(i-1)+p_i^2/4+p_i*e+E.

This gives a rational two-state recurrence without small-tilt
singularities. For z<=1/3, at every nonroot level p_i<=1/10,
0<=t<=1/5 (t=x(1+x)/(2(1+x^2)), x=z_(i-1)<=1/3), and

    e=r_i/(2*(1-p_i))<=5/9,
    E=r_i*(1+r_i)/(4*(1-p_i)^2)<=50/81.

At the root write D=1-p_0(1-p_0)/16. Exact cancellation gives

    A_0=r_0/((31/16)*(1-p_0)),
    B_0=r_0*(D+r_0)/((31/16)^2*(1-p_0)^2).

As p_0<=1/4, D<=1 and r_0<=1, both are <=1
(the squared denominator is >=(93/64)^2>2).
If A,B<=1 and both are nonnegative, the next values satisfy

    A' <= 1/5+109/180 < 1,
    B' <= 1/25+2*(1/5)*(109/180)+1/400+1/18+50/81 < 1.

Thus both normalized scaled moment budgets are at most 1 at EVERY
depth. In particular the actual E[W*(p_i L_i)^2] <= S, replacing the
coarser tail constant C_i<=2 used in #462. The source-level endpoint
candidate actual_polar_scaled_moments has only the domain conditions
0<z<=1/3, i<d, and no supplied moment or angular hypothesis.

The same argument yields the sharper cell-specific second budget,
using the root and child formulas rather than only the invariant.

## 3. Exact scalar diagnostic, full unbounded 32-cell domain

Keep the exact #462 evaluator and every geometric cell, tail pad,
arc estimate and original root centered budget unchanged. Replace
only the recurrence producing C_i for nonroot levels by the two-state
recursion, using outward bounds for A_i,B_i and C_i=sqrt(B_i).
For each z-cell [l,Z], p_i<=p(Z^w) and r_i<=rho(l^w)
since rho decreases on [0,1]. Use D<=1 at the root, so the
root B enclosure is conservative. All subsequent coefficients are
nonnegative and monotone in their respective enclosures. Keep
the existing capacity bound min(w*C_i,N*Z^(w-1)) and the
existing exact breakpoint maximum over every N>=max(49,2048*l).
The bound C_i<=1 also justifies keeping the previous, larger tail pad.

The exact directed Fraction calculation was executed independently
with Q=10^16, the same 32 uniform cells, 32 directed squarings,
and integer square-root enclosures as #462. Results:

    baseline 32 12598204239977/625000000000000 0.0201571267839632 31 32
    new      32 381078843641977/10000000000000000 0.0381078843641977 2 32

The last columns are the worst cell index and number accepted.
The minimum exact positive margin improves by approximately 89%.
No new parameter coverage is claimed: both runs cover the same
paper-level full unbounded large-tilt domain. This diagnostic is
not an acceptance theorem in the Lean kernel.

### Reproduce

Take the full standalone script in pinned
e373e942a71bffeca8f4473d61c535be0d1d96e4:
research/BBFM7/notes/exact-polar-large-tilt.md, section 5.
Insert the following code immediately before the existing cell's
terms loop (after the Cprev assertion):

```python
 def rho(x): return (1+x*x)/(1+x)**2
 ru=rho(l)
 A=hi(ru/((1-pU)*(2-a*a)))
 B=hi(ru*(1+ru)/((1-pU)**2*(2-a*a)**2))
 assert 0<=A<=1 and 0<=B<=1
```

Replace the two statements computing C and updating Cprev in the
nonroot terms loop by:

```python
  t=x*(1+x)/(2*(1+x*x))
  p=y/(1+y)
  ru=rho(l**w)
  e1=ru/(2*(1-p))
  e2=ru*(1+ru)/(4*(1-p)**2)
  s=p/2+e1
  h=p*p/4+p*e1+e2
  A,B=hi(t*A+s),hi(t*t*B+2*t*s*A+h)
  assert 0<=A<=1 and 0<=B<=1
  C=su(B)
```

Keep the existing rat and terms.append, Dsq, G, d, dh, scalar
integration and tail statements verbatim. At the end use
assert min(vals)>F(3,100). No floating-point arithmetic enters
a certificate value; the printed decimal is only for readability.

## 4. Verification boundary

Two new Lean modules, additions only relative to #410. They
formalize candidates for the literal weighted moment transport,
exact conditional two-moment induction, scaled excess/root algebra,
and uniform all-depth scaled invariant. No prior existing module,
protected source, registry, or verification code was changed.

Local lean/lake/gh unavailable; git ls-remote failed DNS. Therefore
the mandatory local check_research.py --base origin/main, elaboration,
kernel and axiom audit have NOT run here. No declaration is claimed
kernel-verified. Exact-head Research CI and review are required.
The full real-to-rational cell soundness, root-centered signed
moment closure, complete angular integration, and actual large-tilt
source LC endpoint still remain. This PR neither asserts a terminal
theorem nor removes all of the large-tilt obligations. Keep #228/#1
open; do not merge until reviewed and verified.
