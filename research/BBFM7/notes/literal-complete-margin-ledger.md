# Literal 512-cell soundness and small-tilt endpoint candidate

## Scope and status

This draft targets the shift-four saddle of the actual numerator `numB (2*m)`,
for every real `0 < lam <= 1/8` and `128 <= m*lam`. It does not establish
the entire RevisedConjecture7 and is not a claim of completed Lean verification.

The exact #422 evaluator, including its four count bands, 128 pivot cells,
fixed integer precision, and strict 9/500 acceptance test, is unchanged.
The endpoint imports the actual closed replay theorems; no external numerical
result is taken as an axiom.

Dependency snapshots: #434 ea184f02de11c62ccf7b7690369e9135aaf9f411
(base), #435 8cbb8e58b366978b44584014a0cdedc0f24b0ca3,
#432 697a11526b4613230f7f5fc6d5c54ab4baf2b63b,
#437 c8769266625bc1a49fe0bbc9d26c84b727afe36c,
and the exact signed-normalization identities from #427
46596174141 (failed run). Existing files were copied as pinned blobs where
absent on the base. The #434 DirectedExp version is retained, not replaced
by a different executable evaluator. No main merge or protected file edit.

## Mathematical soundness argument to be kernel-checked

Write n=m*lambda, W=lambda^2 V, v=vl, and N for the cell's lower count.
The physical row estimates give n*v <= W <= n*vu. For the actual
deterministic max-group costs C_j=lambda^j Q_j they give C_3<=n B3 and
C_4<=n B4. This is stronger than an estimate of just one realized path.
The exact dependent carry law supplies the normalized displacement moments:
signed second moment, adverse first moment and adverse second moment.
No independence of the actual path coordinates is assumed.

The normalization is kappa=1 in a bounded count band and kappa=sqrt(n)
in the unbounded count band. Write normN=N or 1 and countDen=N or
sqrtDown(N), respectively. Then kappa^2 normN <= n and
kappa countDen <= n. In particular the exact error coefficients are
bounded by B4/(24*v^2*N), B3^2/(72*v^3*N), and
B3/(6*v^2*countDen). The signed variance and displacement payments use
D/(v*normN) and A^2/(v*normN), with the precise actual-law scaling.

For the normalized frequency s=sqrt(V)*theta, the low arc is partitioned
into the nine literal checker slabs; its last endpoint is the actual
9*lambda*sqrt(V)/32. In each slab the angular witness is selected from the
physical dyadic rows, with the missing lower and upper rows handled as
in #437. The doubled exponent reward is rounded separately: one must not
replace down(2*x)/2 by down(x). The three actual normalized integrals
are bounded independently by the outward e6, e8, ep sums, including the
mixed moment Cauchy-Schwarz payment under the same actual joint law.
Each also has a whole-arc estimate. Taking the minimum of two upper
bounds for the *same* integral is sound; taking the same angular witness
for all three payments is not necessary. Thus the literal rounded err
bounds the actual low-arc signed error.

For the middle arc, use the 29 literal slab pairs, clipping each endpoint
to the moving physical interval. Empty slabs are paid using nonnegativity
of the rounded moment, not an incorrect containment claim. The final
(2,2) pair has the moving upper endpoint, including the unbounded band.
The high arc uses the actual exponential tail estimates transported
through the checker expBox, so middle plus high is bounded by t2.

The signed Gaussian reference has full-line (positive half-axis)
supporting-plane lower bound (1253/1000)*base. Two independent Gaussian
witnesses pay the truncated tail and multiplier defect. Since lambda<=1/8
and W>=n*v>=N*v, one has 1/(12*V)<=1/(768*N*v). Thus the literal ref
deduction bounds those two costs, and down((1253/1000)*base)-ref is a
lower bound for the actual truncated reference.

For a containing accepted cell, its guard is true and
9/500 < G-err-t2-ref. Combining the three physical comparisons yields

  9/500 < V^(3/2) * (actual Gaussian integral
                      - actual signed error integral
                      - actual absolute tail integral).

Dividing by the positive normalization gives the exact hlow_margin.
The existing source theorem then supplies coefficient log-concavity.

## Implementation

- BBFM7LiteralMarginLedger: expose the unchanged evaluator and its guard.
- BBFM7CellMarginMoments: deterministic max-group bounds and scaling.
- BBFM7CellMarginFold: exact low and middle folds and independent minima.
- BBFM7CellArcTransport: literal physical interval envelopes and arc payments.
- BBFM7ActualCellRates: derive all moment and rate inputs from the actual
  dependent law and a containing accepted cell.
- BBFM7ActualCellMargin: final reference, low, and tail payments;
  actual_small_tilt_gap, hlow_margin_small_tilt,
  actual_small_tilt_log_concavity. The last theorem has no supplied margin,
  moment, angular, or quadrature assumption. It retains the shift-four
  saddle equality and the domain conditions.

## Verification

Local lean, lake, and gh executables are unavailable in this environment,
and direct git access failed due to DNS. Connector-based commits are
therefore **uncompiled proof candidates**, not checked declarations.
The #422 replay proof scripts are imported, but its earlier CI failed;
their successful elaboration and kernel evaluation of all 512 cells
are not established here. Inherited transport candidates also need
successful CI and dependency review. The previous independent rational
replay reported a positive minimum; this is neither a new calculation
by this session nor a substitute for kernel replay. No new oracle,
sorry, admit, added axiom, or native_decide is intentionally used in
the authored modules.

Reproduction in the repository's pinned environment:
1. Check out this exact PR head and fetch origin/main.
2. Run `lake build Swarm.Contributions.BBFM7ActualCellMargin`.
3. Run `python3 scripts/check_research.py --base origin/main` as required
   by AGENTS.md.
4. Inspect the printed axiom dependencies of the replay and final
   theorem and run the repository's kernel replay/audit.

Do not merge or close #314 until all steps actually pass. A failed
elaboration, timeout, or unacceptable axiom is a blocker, not evidence
of a proved theorem.
