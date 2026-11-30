# Residual terminal reduction for BBFM7

This branch adds two verified ingredients toward `BBFM.RevisedConjecture7`:

- `Swarm.BBFM7.FiniteLCKernel.through99`: kernel-checked coefficient
  log-concavity for every `6 ≤ n ≤ 99`. The checker proof follows the public
  draft attempt in PR #10, with the import narrowed to the binary certificate
  modules and the final audit name corrected.
- `Swarm.BBFM7Residual.numB_logconcave_of_residual_even`: if
  `residual (2*m)` is coefficient log-concave for `m ≥ 49`, then so is
  `numB (2*m)`. Away from the center this uses uniform convolution by `1+X`;
  at the two adjacent center positions it uses the existing unconditional
  central theorem; at the center it uses symmetry and unimodality.

These are assembled in
`Swarm.BBFM7TerminalReduction.corrected_of_residualLCFrom98`, reducing the
proposition `BinaryResearch.CorrectedBinaryLogConcavity` (the definitional
body of `BBFM.RevisedConjecture7`) exactly to:

```text
∀ m ≥ 49, CoeffLogConcave (residual (2*m))
```

Thus the remaining research problem is the infinite residual induction step.
No terminal proof is claimed on this branch.

Local module checks used:

```sh
lake env lean -M6144 -DwarningAsError=true Swarm/Contributions/BBFM7FiniteLCKernel.lean
lake env lean -M6144 -DwarningAsError=true Swarm/Contributions/BBFM7ResidualReduction.lean
lake build +Swarm.Contributions.BBFM7TerminalReduction
```

## Empirical synchronization lead (not part of the verified reduction)

Exact integer experiments for small recurrence indices suggest a sharper
structural invariant. For the residual recurrence's two nonnegative summands

```text
U_m = jump m * residual (2m)
V_m = (1+X)^(2m+1) * (numB (m+1)).comp (X^2)
```

both are coefficient log-concave and partially synchronized for `6 ≤ m ≤ 29`
in the exact scan. Directional synchronization fails for many odd `m`, but the
two directional defects compensate in every tested case. This motivates
proving a moving-average/shift synchronization lemma for the dyadic refinement
of the half-size source. It is only a hypothesis; no completeness or proof is
claimed.
