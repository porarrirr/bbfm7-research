# Geometric residual through the second residual

Root #1. This note accompanies `Swarm/Contributions/BBFM7GeometricSecondResidual.lean`.

The module is based on the public draft direction of PR #44, with local Lean errors repaired in this session. Its verified content is conditional, not a terminal proof:

- `secondResidual n` is the exact quotient `residual n / (X+1)`, with positivity, reflection symmetry, degree bounds, and support control.
- `geomResidual m` has unconditional symmetric nonnegative unimodal shape for `m ≥ 49`.
- `geometric_pc_of_secondResidual` proves the geometric-residual power-concavity obligation from explicit power-concavity, shape, and central-slope hypotheses on the second residual.
- `secondResidual_shape_of_PC` derives second-residual shape from second-residual power-concavity.

Thus the second-residual power-concavity invariant and the mixed residual defect remain open. No original-proposition terminal theorem is claimed here.

Local verification in this session:

```sh
lake env lean -M12288 /tmp/geomfix.lean  # exit 0 before installation under Swarm/Contributions
lake build +Swarm.Contributions.BBFM7GeometricSecondResidual  # exit 0 after installation
python3 scripts/check_research.py --base origin/main  # exit 0 after rebase onto the verification-maintenance merge; audit result BBFM7: open
```

The file was then copied unchanged into `Swarm/Contributions/BBFM7GeometricSecondResidual.lean`.
