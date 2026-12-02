# Literal first-deficiency curvature and peak payment

Root #1, task #271; extends the kernel-verified normalized convolution bound #185 (head 60e1065c2b3592e42f025926043d42c20137de2f, Research CI 46471381191). This addresses the actual source factor at the first deficient scale in #162 section 4, not the scalar exponential tail estimate of #209 or the 131-mask classification in #264/#270.

## Mathematical derivation

Let s_r=2 j_r-q 1_{r=0} (natural subtraction), l_r=m_r-j_r, T=zX and let F be the actual positive tilted fine-path product times a coefficientwise nonnegative coarse suffix Q. For any i<=n, require only 6<=m_r, j_r<=m_r and l_r<=floor(m_r/2) for r<i, and q<=2. Then s_r>=3 for r<i. There is no condition at r=i or afterwards. Consequently

    F = (prod_{r<i}(1+T^(2^r)))^3 H
      = (sum_{a<2^i} T^a)^3 H

for an explicit nonnegative residual H, obtained by subtracting three singleton factors at each r<i. The remaining fine factors and Q stay in H. This also works for i=0 (the mask is the constant one).

Write J=2^i, A=sum_{a<J} z^a>0, D=sum_{a<J}(z^a/A) X^a, R=A^3 H. Thus F=D^3 R and mass(R)=mass(F), since D(1)=1. Zero-extend coefficients to signed integer indices. For every signed k,

    F[k] = sum_{a in supp R} R[a] (D^3)[k-a].

The exact polynomial-to-sequence identity identifies the D^3 coefficients with #185's tripleTilt, including negative indices. By its curvature theorem and the positive mixture inequality,

    |2F[k]-F[k-1]-F[k+1]| <= 4 mass(F)/(J z^J)^3.

The normalized single tilted mask has sup norm at most 1/(J z^J); taking two probability convolutions does not increase this, and convolution with R multiplies it by mass(R). Hence

    F[k] <= mass(F)/(J z^J).

This uses no independence, no positive residual mass assumption, no assumed source convolution identity and no previous-row concavity. For first deficiency at i=n-u, W=2^n and y=z^W<=z^J, these inequalities give dimensionless curvature <=4 mass(F) 2^(3u)/y^3 and peak <=mass(F) 2^u/y. In particular the earlier normal prefix, rather than the deficient or later scales, supplies all smoothing.

## Lean candidate

Swarm/Contributions/BBFM7LiteralDeficiency.lean:
- coeffZ_mul_residual, coeffZ_mul_tilt, coeffZ_cube: actual finite polynomial coefficients equal the signed convolutions.
- polynomial_payment: both mass-scaled curvature and peak.
- prefix_factor, normalized_prefix_factor: arbitrary-depth prefix extraction, arbitrary nonnegative suffix.
- literal_first_deficiency: literal exponents, root deletions and scale-dependent coefficient bounds.

Independent exact rational diagnostic: 180 randomly generated literal-factor/mass identities, 22,889 signed-index curvature and peak comparisons, including i=0, q=0..2, zero extension and unrestricted later counts; all passed. These are diagnostics, not a kernel certificate.

Local Lean/Lake/gh unavailable, direct GitHub DNS failed, so required local check_research.py could not be run. Only the dependency #185 has confirmed pinned CI. New module requires pinned Research verification; no terminal claim. Remaining: instantiate these bounds in the actual finite path weight sum, use #209's cutoff/first-deficiency exponential tails, and combine the good-component transport and full central certificate. No protected definitions modified.
