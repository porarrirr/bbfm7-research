# Filled ordinary-uniform jump: verified repair

Related: #1, #65, #34, #35, and draft PR #66. This is a conditional route, not the terminal theorem.

This branch independently verifies and repairs the filled-jump candidate from PR #66. The Lean module is `Swarm/Contributions/BBFM7FilledJumpVerified.lean` in namespace `Swarm.BBFM7.FilledJumpVerified`. The only compile error found in the candidate was an invalid rewrite using the polynomial value `sourceBlock (m+1) (m+1)` instead of unfolding `sourceBlock`; after that repair the module compiles with the repository toolchain under the normal memory limit.

Write `P_m = numB(2m)`, `L = jumpLength(m)`, `J_m = sum_{j<L} X^(2j)`, and `S_m = (1+X)^(2m+2) numB(m+1)(X^2)`. The even source recurrence is

```text
P_(m+1) = J_m P_m + S_m.
```

The filled geometric term is `F_m = uniform(2L-1) P_m`, and the remainder is `T_m = P_(m+1)-F_m`. Because `uniform(2L-1)` is an ordinary uniform polynomial rather than the sparse jump, existing convolution closure gives `CoeffLogConcave F_m` from `CoeffLogConcave P_m`. Consequently the reduction does not need the sparse geometric residual LC invariant. The remaining mathematical inputs are exactly `LC(T_m)` and the adjacent mixed inequality `MixedLC(F_m,T_m)` for large `m`.

## Kernel-checked part

The module proves:

- the exact factorization `jump j = (1+X^2) * jumpHalf j`;
- every block advance minus its first filled term is coefficientwise nonnegative;
- the summed core identity and the coefficientwise nonnegativity of the first remainder;
- the identity `numB(2m+2) = (1+X)^2 jumpHalf(m) numB(2m) + firstRemainder m`;
- the conditional target reduction `target_of_filled_remainder`, assuming the finite base and the open large-index facts `LC(filledRemainder m)` and `MixedLC(filledGeom m) (filledRemainder m)`.

## Unformalized mathematical evidence carried forward

The original candidate note gives a hand proof that filling all gaps leaves a coefficientwise nonnegative remainder for `m >= 24`. Its central parity-residual argument is not yet formalized here. It also reports exact carry-free screening for even `n = 18..256`: all 50,260 tested lower-half triples passed positivity and monotonicity of the remainder, its power-concavity test, mixed power-concavity, and three mass-weighted budgets. These are finite computations, not Lean certificates.

## Remaining obligation

Formalize the parity-residual positivity argument, then prove the still-open large-index facts:

```text
CoeffLogConcave (filledRemainder m)
MixedLC (filledGeom m) (filledRemainder m)
```

for `m >= 49`, together with the finite base needed by `target_of_filled_remainder`. No terminal proof or refutation is claimed.
