# Central Guard and Factors: #555 diagnostic repair

Refs #1, #178, #367, #555; claim 7317203785.

Pinned predecessor: 5a7f093b721804ef7158f9baa666f914fb3ea63b. Exact Research run [46677893738](https://github.com/porarrirr/bbfm7-research/actions/runs/46677893738), job 142750741675. CommonScaleCarry and SparseCarry built. Guard failed on mismatched normalization of 2^60 and an unused simp argument. Factors failed on a nonexistent cast lemma, unused simp arguments, rational-square normalization, deprecated conditional rules, two polyMass/eval mismatches, a redundant ring call, and an unused parameter name.

Repair Guard's floor inequality by multiplying by the positive denominator and casting Nat.div_mul_le_self, rather than mixing a numeral-normalized hypothesis with a power in the target. In Factors, prove the mapped integer polynomial is the real tri polynomial before comparing coefficients; rewrite the square using pow_two/div_pow without simultaneous expansion; use the current ite lemmas; express the mass inequality explicitly as eval before both linarith calls; remove the redundant ring and prefix the retained unused hypothesis with an underscore. The mathematical statements and the executable checker are unchanged.

No changes to SparseCarrySource, RollingClosure, 32 block files, the 1270 group decisions or schedule equality, rollingFull_true, fullReplay_true or actual_numB_central_lc. All remain proof obligations until the actual repository builds and passes kernel replay and audit. No native shortcuts or altered acceptance conditions.

Local Lean/Lake/gh absent and git DNS unavailable; the mandatory local check could not be run. Independent queue batch 7d950ed4-2a6f-4b7d-87b0-6b4d0e68ce3e: core conditional and Nat.div_mul_le_self test passed on Lean 4.36.0; the Mathlib test is separate and repository toolchain is 4.34.0-rc2. Exact-head Research CI is required. Keep #178 open.
