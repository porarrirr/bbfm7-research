# Deterministic actual path moments by finite exponential tangent telescopes

Root #1, task #254. This discharges the mathematical deterministic third/fourth-moment component (J) in #143 §§3,6, rather than postulating a moment bound for the Fourier comparison. It also supplies valid upper bounds on the sharper variance-weighted moments in #158. New Lean module: BBFM7DyadicMomentTelescope.lean. Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Distinct from #234 reference variance, #237/#238 lag loss, #244 retained damping, #225 Gaussian integration, #203 root-centered moments, and #252 coarse certificate inputs.

## Finite dyadic sums: no integration or sampled parameter

For t>=0, write H2(x)=(1+x)exp(-x), H3(x)=(2+2x+x²)exp(-x). Their derivatives are -x exp(-x) and -x² exp(-x). The tangent inequality
exp(-x)>=exp(-t)(1+t-x) follows by exp(t-x)>=1+t-x. Put A=3t/5, B=6t/5. For a=2,3 define P_a(t,x)=(1+t)x^a/a-x^(a+1)/(a+1). Then the derivative of -H_a(x)-exp(-t)P_a(t,x) is x^(a-1)[exp(-x)-exp(-t)(1+t-x)]>=0 on [A,B]. Consequently

    H2(A)-H2(B) >= exp(-t)*[(27/50)t²+(9/250)t³]
    H3(A)-H3(B) >= exp(-t)*[(63/125)t³+(9/500)t⁴].

The coefficients result from exact expansion of P_a(t,B)-P_a(t,A), not a numerical integration. At t=0 both inequalities hold with equality. Apply to every t_i=t*2^i: B_i=A_(i+1) exactly. For any finite depth d, telescope and use 0<=H2(x)<=1 and 0<=H3(x)<=2 on x>=0 (both follow directly from their derivatives and initial values). Thus

    sum_(i<d) (t*2^i)^2 exp(-t*2^i) <= 50/27
    sum_(i<d) (t*2^i)^3 exp(-t*2^i) <= 250/63.

This works for every t>=0 and includes t tending to zero and unbounded d, without taking an infinite limit. It is sharper than #143's 33/16 and 35/8.

## Actual path counts

Take w_i=2^i, n_i=floor(m/w_i), z_i=z^w_i, p_i=z_i/(1+z_i). Every literal path from #105/#180 comprises 2(n_i-l_i) unit-at-stride-w_i Bernoulli factors and l_i factors at stride 2w_i. Deleting q root unit factors for the core family only decreases the first count. For any 0<=l_i<=n_i, 0<=z, and integer a>=0, each level contributes to B_(a+1) at most

    2m * [w_i^a z_i + w_(i+1)^a z_(i+1)].

Indeed n_i*w_i<=m, each retained original count*w_i<=2m, the merged count*(2w_i)<=2m, and p_i<=z_i. The module defines the exact sum of these multiplicities (not an arbitrary postulated B_r), proves its identity with the moment sum of the actual replicated original/merged bit list, and bounds the two shifted sums by twice the complete finite range through the extra merged stride. For z=exp(-lambda), lambda>0:

    B3 <= (200/27) m/lambda² = (200/27) N L³
    B4 <= (1000/63) m/lambda³ = (1000/63) N L⁴

with N=m*lambda and L=1/lambda. These are stronger than 33NL³/4 and 35NL⁴/2 in #143.

For 0<=z<=3/8, beyond w=4, successive terms w^a z^w decrease with ratio 2^a z^w<=1/9 for a=2, <=1/5 for a=3. A finite telescoping geometric bound gives the tails <=18 z^4 and <=80 z^4 respectively. Add w=1,2:

    D2 <= z+4z²+18z⁴ <= (7/2)z
    D3 <= z+8z²+80z⁴ <= 9z.

For lambda>=1 the existing elementary bound z=exp(-lambda)<=3/8 applies. The actual path moments satisfy B3<=14 m z and B4<=36 m z.

No previous-row LC/PC, independent lag law, numerical integral, truncation of high strides, or assumption of bounded depth enters these inequalities.

## Normalized Taylor error

For small tilt, N=m*lambda, V>=m/(2lambda)=N L²/2, the proved moment bounds yield

    N B3² <= (40000/729) N³ L⁶ <= 576 V³
    N B4 <= (1000/63) N² L⁴ <= 72 V².

The rational payments are 40000/729<=72 and 1000/63<=18. For large tilt, N=mz, V>=N, 196<=576 and 36<=72 give the same inequalities. When V,N>0 these are precisely the squared and cross-multiplied versions of (J), B3/(6V^(3/2))<=4/sqrt(N) and B4/(6V²)<=12/N. The usual centered Bernoulli Taylor budgets from #199 can only improve this result because variance p(1-p)<=p and 1-2variance<=1.

The module exports literal_small, literal_large, literal_list_moment, literal_small_normalized, and literal_large_normalized. The reference variance hypotheses of the normalized versions belong to #234 (the unnormalized literal moment bounds require none). The result addresses the deterministic moments, not the entire Fourier comparison, integration, or any terminal result.

## Verification boundary

Source check uses the forbidden-token expression in scripts/check_research.py. No protected or existing main source changes. Local lean/lake/elan/gh absent and direct git ls-remote failed DNS, hence no local check_research.py or Lean kernel verification. Connector-equivalent claim and separate branch/PR. Require pinned Research verification, then identify the literal replicated list with the #246 construction after dependency integration and combine with #199's error sum. Keep #254 and root #1 open until actual kernel evidence.
