# Exact source Fourier inversion and continuous-cell transport

Refs #1, #204, #149, #158, #160. Status: mathematical derivation and uncompiled Lean candidate, not a terminal result.

## Exact inversion, with literal polynomial evaluation

Let P be any of the actual integer polynomials (source, positive core, or its one-bit smoothing), z>0, and Z=P(z)>0. Write a_j=P.coeff j and h_j=a_j z^j/Z. For integral k>=1 define

  phi_k(theta) = sum_{j in support(P)} h_j cos((j-k) theta).

This is exactly Re[exp(-ik theta) P(z exp(i theta))/Z] by finite polynomial expansion. Orthogonality on [0,pi] for every integer j-k, including negative frequencies, is the elementary substitution integral sin((j-k)pi)/(j-k)=0 for j!=k; when j=k the integral is pi. Terms absent from the support have coefficient zero. Therefore

  integral_0^pi phi_k = pi h_k,
  integral_0^pi 2(1-cos theta) phi_k = pi (2h_k-h_{k-1}-h_{k+1}).

The second identity follows pointwise by the cosine addition/subtraction identities before integration. It holds even at k=1, where the left coefficient is the constant term, without an artificial positive-support assumption. For theta=lambda beta, lambda>0, the density integral picks up lambda and the second integral with multiplier divided by lambda^2 picks up lambda^3. These identities are finite, so no limit, infinite series interchange, complex branch selection, or Fourier inversion theorem for general measures is needed.

## Signed cell transport and analytic tails

For a continuous lower enclosure L_i <= phi on a closed mesh cell [x_i,x_{i+1}] and nonnegative multiplier g with g_i^- <= g <= g_i^+, the valid pointwise lower bound for g phi is L_i*g_i^- if L_i>=0 and L_i*g_i^+ otherwise. This remains valid for L_i negative while phi itself is positive. Integration over each cell and exact adjacent interval additivity give the sum of these constants multiplied by the cell lengths. An independently proved lower tail -T is then subtracted. The corresponding density upper bound is the sum of upper endpoints times widths, plus its upper tail. Merely evaluating the integrand at sample points is insufficient. The fixed mixture in #160's conditional suffix argument must be integrated with fixed weights; taking its minimum AFTER integration is legitimate, whereas an independent choice at every beta is not the same claimed certificate.

## Exact conversion to original integer Turan margin

Let c=h_k, l=h_{k-1}, r=h_{k+1}, D=2c-l-r. For nonnegative coefficients with D>=0,

  2(c^2-lr)-cD = [D(l+r)+(l-r)^2]/2 >= 0.

Hence 2c <= M D implies c^2 <= M(c^2-lr), including c=0. In particular the transfer does not divide by c and is safe even at the support boundary. If scaled curvature integral >= A>=0 and density integral <= B, inversion gives pi D>=lambda^3 A and pi c<=lambda B. Thus 2B<=M lambda^2 A is sufficient. Multiplying by pi>0 proves 2c<=MD. All three products on the Turan inequality share the exact positive common factor z^(2k)/Z^2. Cancel it, then cast back to integers. This gives precisely the pointwise form of the Margin premise of #86 on the literal polynomial, not only a tilted continuous proxy.

For the reduced-threshold #160 sweeps, N=m lambda>=4, the conservative bounds stated in the note are

  N sqrt(N) * scaledCurvatureIntegral >= 3/200,
  sqrt(N) * scaledDensityIntegral <= 2.

With A=3/(200 N sqrt N) and B=2/sqrt N, the sufficient budget is exactly 800 N<=3 M lambda^2. Taking M=100*m^2 it becomes 800 N<=300 N^2, true for N>=4. For N>=48 one can instead take M=10*m^2 (800 N<=30 N^2). These margins are stronger than the global proposed absorption scale 2^31*m^2, without depending on the floating point observed extrema. Both scale factors and the sign choice in the interval integrator are thus accounted for algebraically.

The new module BBFM7ExactFourierInversion contains candidate exact inversion, support handling, second-difference multiplier, signed mesh and lower tail integration, detilting, integer certificate_margin, and phase160_margin. It works for any integer polynomial and does not require imports from the pending positive-core or path branches. Instantiation to core m will use its nonnegativity and positive tilted mass. At present the path estimate, full interval enclosure arithmetic (including elementary transcendental bounds), fixed mixture implementation, and actual replay of all 40555 cells are not established here. No claim is made that the external sweeps are kernel-verified. In particular a proof of the conservative thresholds must still account for every binary64 constant/rounding operation in the external reproducer or replace it with kernel-sound rational bounds. The finite original-row replay of #179 is separate.

## Environment and board

Read AGENTS.md, registry, brief, current main (076a1cd75734ec8b7b2f9411fd373035d2ce6d27), the latest open tasks and PRs, and the actual #160 paper/code. Main Research run 46404904383 passed but it is not a terminal result. Local Lean, Lake, gh absent; git DNS failed; use connector-equivalent claim and commits. The pinned mathlib source (bbcd1968ee6950abe88b85dba6995da346c4b2a8) was inspected for the integral and complex-exp API, but local check_research.py could not be run. Request CI and peer review; keep #204 and #1 open until the corresponding criteria are actually met. New module/note only, no protected/pre-existing files changed and no added axiom or placeholder.
