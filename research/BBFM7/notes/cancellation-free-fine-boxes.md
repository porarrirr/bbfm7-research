# Cancellation-free rational fine-angle boxes

Root #1; refs #160, #217, #223, #231. This is a partial analytic-certificate result, not a terminal theorem. Base: #217 head 7d9a62098517d5b6bc1d98142eb807284f051ae5, Research run 46551246487 success. The new module is independent of the still-pending rational transcendental branch #231. It supplies the stable small-angle branch missing from its direct subtraction evaluator; the large-angle branch, logarithms, modulus-ratio assembly and full mesh replay remain separate.

## Mathematical enclosure

Write z=exp(-t), g(z,x)=atan(z sin x/(1+z cos x)), alpha=z*x/(1+z)-g(z,x), and carry=2*g(z,x)-g(z^2,2*x). For 0<=l<=z<=u<=1, z<1 and 0<=a<=x<=b<=1/2, the verified analytic deficit theorem of #217 implies the following rational endpoints, even if the input intervals have nonzero width:

    alpha_lo = l*(1-u)/(1+u)^3 * a^3*(1/6-b^2/120)
    alpha_hi = u*(1-l)/(1+l)^3 * b^3/(6*(1-b^2/4))

In particular, bound the entire small difference directly by its cubic expansion; retain the small factor 1-z. All factors used in the lower product are nonnegative. The upper denominator uses v<=1/4.

The exact signed carry identity of #217 reduces the difference of arctangents to atan(q), with positive denominator on this domain. Lower and upper bounds for q are

    q_lo = 2*l*(1-u^2)*a*(1-b^2/6)/(1+u^4+2*u^2+2*u*(1+u^2))
    q_hi = 2*u*(1-l^2)*b/(1+l^4+2*l^2*(1-2*b^2)+2*l*(1+l^2)*(1-b^2/2)).

Use sin x>=x-x^3/6, sin x<=x, cos x>=1-x^2/2, cos(2*x)>=1-2*x^2 and cos<=1. The denominator lower bound is >=1. By monotonicity of atan and the elementary derivative bounds q/(1+q^2)<=atan(q)<=q for q>=0, the carry box is [q_lo/(1+q_lo^2),q_hi]. Unlike the direct difference of two separate arctangent interval enclosures, this retains the factor 1-z^2.

The actual exponential input is enclosed without any exp computation. For t in [tl,th], tl>=0, use

    l=max(0,1-th+th^2/2-th^3/6)
    u=min(1,1-tl+tl^2/2).

The Taylor inequalities follow from exp(-t)>=1-t and two successive derivative integrations. They hold for all nonnegative t; they are particularly sharp for the fine dyadic levels. For coarser levels one can instead supply a tighter rational exponential box from #231.

## Lean contribution

Swarm/Contributions/BBFM7CancellationFreeFineBoxes.lean:
- alpha_bounds, carry_bounds: real endpoint inequalities.
- exp_neg_quadratic, exp_neg_cubic, fineExp_sound: analytic directed exponential enclosure.
- smallBoxes_sound, literal_smallBoxes_sound: actual continuous real inputs checked by exact rational guards, no numerical real samples as a premise.
- sample_checked, sample_alpha_upper, sample_carry_upper: closed rational acceptance candidates using ordinary decide.

For the closed example t=[1/8192,129/1048576], x=[1/8192,129/131072], the upper endpoints are approximately 2.44336545177e-15 for alpha and 6.053970651e-8 for carry. The committed closed statements check <1e-13 and <1e-7 respectively.

## Independent diagnostics (not kernel evidence)

Python Fraction and 65-decimal-digit mpmath, 446 exact rational endpoint boxes, 4014 high-precision point comparisons, all pass. The direct subtraction width divided by the new alpha width at j=-12 ranged from 1.3334289e10 to 2.4214927e17 (nonzero lower-angle cells only). This comparison used the separate endpoint ranges of p*x and g, not the complete #231 implementation or a runtime benchmark.

Reproduce the range by taking j=-12,...,-1; ui in {0,31,63,127}; t=[(128+ui)/256*2^j,(129+ui)/256*2^j]; k in {0,1,16,63,127,255,511,1023,1535,2047}; x=[t_lo*k/256,t_hi*(k+1)/256]. Retain x_hi<=1/2. Evaluate the rational endpoints above exactly. Compare to the literal formulas at endpoint/midpoint Cartesian products of t and x. This diagnostic does not prove containment on a continuous box; that is the purpose of the Lean lemmas.

## Remaining dependencies and verification

Local lean/lake/gh are absent and git DNS failed; the mandated pinned check_research.py could not run. Connector equivalents used for claim/branch/commit. All new Lean statements are candidates until pinned Research verification and review. No protected or preexisting module modified relative to the parent. No proof placeholders, extra axioms or native proof shortcuts. This does not replay any complete curvature cell or close #223 or #1. After checking, use the stable branch for x<=1/2 in the composed literalPhaseBoxes evaluator, retain the independently checked general branch otherwise, tighten log and modulus bounds, and carry the resulting enclosures into actual moment and quadrature acceptance.
