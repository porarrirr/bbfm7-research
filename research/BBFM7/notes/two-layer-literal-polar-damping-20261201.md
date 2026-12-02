# Two-layer literal large-tilt polar damping

Root #1; task #228; claim 7309859950. Related #397, #410, #442, #462,
#476, #479, #480, #483, #506, #507. Candidate stacked on the exact
Research-successful #410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6.
Main checked at 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

## Mathematical reduction: no third layer or improved root weight

For x>=0 write v(x)=x/(1+x)^2 and A(x,t)=v(x)*(1-cos(t)).
On a supported literal path of depth >=2, the i-th layer has capacity
M_i=floor(m/2^i), tilt x_i=z^(2^i), lag l_i<=M_i and local product
of 2*(M_i-l_i) normalized original factors and l_i normalized merged
factors, exactly as in the verified #410 charProduct.

The verified centered-Bernoulli damping gives each normalized raw factor
modulus <= exp(-A(x,t)). This avoids re-deriving its real/imaginary
expansion. For 0<=x<=1/3,

    2*v(x^2) <= v(x),

since (1+x^2)^2-2*x*(1+x)^2 >= 1/27 by bounding x,x^2,x^3 at 1/3.
As 1-cos(2*t)<=4*(1-cos(t)), the merged angular cost satisfies
A(x^2,2*t)<=2*A(x,t) at *every* angle. Every local modulus is <=1.

Keep only original root factors and the first child's full minimum cost.
Discard the root merged cost and every subsequent layer, all nonnegative.
For every supported path and every real theta,

    |charProduct| <= exp(-2*(m-l_0)*A(z,theta)
                         -floor(m/2)*A(z^4,4*theta)).

The child inequality uses x=z^2, so is uniform over the actual child lag.
For 0<=theta<=1/4, the global fourth cosine bound implies

    2*(1-cos theta) >= (191/192)*theta^2,
    1-cos(4*theta) >= (22/3)*theta^2,
    2*(1-cos theta) <= 1/16.

Thus with the original #480 weight q=(1-v(z)/16)^(-1),

    |charProduct| <= exp(-R2(m,z)*theta^2)*q^l_0,
    R2(m,z)=(191/192)*m*v(z)
             +(22/3)*floor(m/2)*v(z^4).

The root exponential comparison follows from 1-a<=exp(-a),
a=v(z)/16<1. No improved q, no independent lag law, no third-layer
or unbounded-depth reserve sum. Under jointExpect, multiply by any
nonnegative actual phase payment F(l), use joint_mono_cap and joint_scale,
and get the same literal weighted estimate with E[q^l_0 F(l)].
The capacity premises are exactly those of the verified source identity.

For a continuous cell [l,Z] containing z>0 and m>=2048, put N=m*z.
The same floor inequality floor(m/2)>=m/2-1 gives

    R2/N >= (191/192)/(1+Z)^2
            +(11/3)*(1-2/2048)*l^3/(1+Z^4)^2.

Use the downward-rounded ratios from #480, so G/2 in its ledger
is replaced by this (rounded) one-child contribution. Every real N
in the unbounded physical count domain is still covered by the
original #480 count envelope; no new sampled count or depth bound.

## Executed exact independent rational replay

Replayed the exact Fraction reproducer from
[the #480 note](https://github.com/porarrirr/bbfm7-research/blob/7934cf3f6f6001b815e8219e175878c690860d9b/research/BBFM7/notes/bellman-unbounded-polar-cells-20261201.md).
Kept the original D witnesses, monotone 20-interval count mesh,
six head strides in the deterministic angular coefficients, directed
arithmetic, old q, conservative high-tail charge, and quartic cost.
Only change the damping G expression.

1. Baseline 32/32: minimum 130374580397483/625000000000000.
2. In the cell function, replace rs[1:3] by rs[1:2].
   32/32 positive, minimum 41719865724723/200000000000000
   = 0.208599328623615 (cell 2); all margins >1/5.
3. In this single child row, replace
   min(2*r['Vlo']*(1-(w*a)**2/12),4*r['Wlo']*(1-(2*w*a)**2/12))
   by 4*r['Wlo']*(1-(2*w*a)**2/12).
   The exact minimum and all 32 positive checks remain the same.
4. Negative control: replace rs[1:3] by rs[1:1] (root alone).
   Only 28/32 positive; minimum -3928947223616653/10000000000000000,
   at cell 31. Root-only is not a valid simplification with this ledger.

The one-child version gives a simpler alternative to the #483 recovered
root and recursive reserve transport. It does NOT eliminate the need
for the signed polar factor/source comparison of #462, the actual
Bellman moments, the deterministic variance/cubic/quartic transports,
or the #479 integral and high-arc endpoint.

## Verification boundary

New Lean module BBFM7TwoLayerPolarDamping, candidate endpoints
literal_two_layer, literal_two_layer_oldQ, actual_weighted_two_layer.
No existing or protected files edited; no replacement probability law
or external acceptance introduced. No new LC theorem or proof completion.

Local lean, lake, elan, gh absent; git ls-remote and curl for the Lean
distribution failed GitHub DNS. Required local check_research.py
and kernel/axiom audit cannot be run here. All new Lean declarations
are uncompiled proof candidates pending exact-head Research CI and
review. Keep #228, #442 and #1 open. Do not merge without verification.
