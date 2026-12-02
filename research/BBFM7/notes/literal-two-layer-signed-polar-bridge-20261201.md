# Literal two-layer signed polar bridge

Root #1; tasks #228, #442; claim 7310151849. Dependencies #410, #462,
#476, #479, #480, #507, #508, #511. The new branch is stacked on
#511 head b54e2fd39ad1387ee9693e4c329032ea21c88715. The #508 damping
module is ported from a980447b592bcb231278303d9065d8d6a5008c25;
#462 polar modules are ported from e373e942a71bffeca8f4473d61c535be0d1d96e4,
excluding the superseded memory-failing scalar replay. No new scalar
certificate, count mesh or stochastic law.

## Exact source-to-moment bridge

Let n=log_2(m)+6, L=refMean n m z-meanLoss n z lag-k, V the
actual reference variance, C the cubicBudget at a=1/4, Q the
quarticBudget at a=1/4, and T=C theta^3/6. Write A for the actual
supported path amplitude and e for its signed phase error. The
#462 factor estimate gives -T<=e<=0 and the literal reference
amplitude lower bound B=exp(-V theta^2/2-Q theta^4)<=A.
The cosine bound and sign give

    A cos(L theta+e)
      >= A - A*(L^2 theta^2/2+theta*T*max(0,-L)+T^2/2)
      >= B - exp(-R theta^2)*W(lag)*
                  (L^2 theta^2/2+theta*T*max(0,-L)+T^2/2),

where R is #508's reserveCoeff and W is the original #480 old-q
weight. The first inequality uses the signed cross-term rather
than an absolute value of the mean loss. The second inequality
uses nonnegativity of the payment and the equality of polar
amplitude and literal complex norm. These inequalities remain
valid when the lower bound on the cosine is negative.

By linearity and supported-path monotonicity of actual jointExpect,
the source Fourier phase is at least

    B - exp(-R theta^2)*
          (theta^2*M2/2 + theta*T*M1 + T^2*M0/2),

where M2=E[W L^2], M1=E[W max(0,-L)], M0=E[W].
Use #511's actual_large_shift_moments, not an abstract independent
law or hypothesized moments. The coefficient caps for the physical
cell j, N=m*z, are

    M2 <= (32/31) D_j^2 N,
    M1 <= (32/31) D_j sqrt(N),
    M0 <= 32/31.

The new candidates literal_two_layer_weighted_polar_lower and
actual_large_shift_low_phase encode these statements. In particular,
the latter uses the literal largeShift equation and quantifies
over every theta in the low arc for one common cell j.

The new normalize_signed_payment candidate is an algebraic identity
with s=sqrt(V)*theta, V>0:

    q=Q/V^2, d=R/V,
    c2=M2/(2V), c4=C*M1/(6V^2), c6=C^2*M0/(72V^3).

These are exactly the coefficients of #479 lowComparison.
The next step is deterministic coefficient domination on the same
ten cells, including the lower damping and cutoff, and verified
scalar-to-integral closure. This branch does not assert the
hscalar guard or the final LC theorem.

## CI evidence and scope

Main checked at 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Exact #462 Research run 46618385666 failed in ExactPolarFactors
(syntax, redundant tactics, explicit variable use, negative
division normalization, and rewrite before unfolding angularCost)
and ExactPolarReplay (interpreter memory exception).
This port attempts repairs to the reported factor diagnostics;
it does not inherit the failed replay. Other #462 modules remain
unverified and may expose subsequent errors.

#480 run 46624859599 failed in SignedCarryBellman and CountMesh.
#511 ports the actual moment law separately from that mesh.
#479 run 46624503893 failed in LiteralRootArc. #476 run
46623763306 failed in PolarDyadicBudget. The #410 dependency
passed Research 46608039804. #507 and #508 had exact-head Research
in progress when inspected; #511's head was also in progress.
Local lean/lake/elan/gh unavailable; git ls-remote failed DNS.
The required local check_research.py, kernel replay and axiom
audit were not run. The new Lean declarations are proof candidates,
not verified mathematical theorems. Do not merge or close issues
until exact-head and base Research verification and review.
