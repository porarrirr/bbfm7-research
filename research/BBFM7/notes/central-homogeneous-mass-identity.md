# Exact source homogeneous integer normalizers

Refs #1, #178, #345, #363, #370, #372, #375, #376. The protected numerator
P_m=numB(2m) has exact support degree D_m=2 center(2m). The central packed
recurrence uses E_m=q^{D_m} P_m(n/q).

From center_step and the carry factor length t=1+v_2(m+1),
D_(m+1)=D_m+sum_{i<t} 2^{i+1}. From center_double and center_odd,
D_(m+1)=2(m+1)+2 D_floor((m+1)/2). These are identities for every m,
not finite enumerations. The two protected numerator summands therefore
have common homogeneous degree.

The carry product from jump_carry_product gives the exact homogeneous
scalar J=prod_{i<t}(n^{2^{i+1}}+q^{2^{i+1}}). Consequently

  E_(m+1)(n,q) = J E_m(n,q)
    +(n+q)^{2(m+1)} E_floor((m+1)/2)(n^2,q^2).

Both summands are strictly positive for q>0, n>=0. Division by E_(m+1)
gives exactly their literal tilted mass ratios, since the positive
common q^{D_(m+1)} cancels. In normalized_source_step the normalized
polynomial itself is identified with the positive mixture of the
normalized jump times previous row and normalized Bernoulli block
times the doubled-stride child. normalized_prefix_step identifies
every literal prefix tail update. This is the source-specific algebra
needed by the packed lower-invariant proofs in #370/#375; no
source mass equality is accepted as an external assumption.

Independent exact arithmetic diagnostic:
* 1022 degree-alignment comparisons, every m=1..511, both identities.
* Generate all polynomial coefficients from the protected recurrence
  through m=128 (literal geometric jump and binomial child convolution).
  Six rational tilts (1/1,3/8,2445/4096,4094/4096,3163/4096,7/3):
  774 homogeneous evaluation comparisons against the integer recurrence,
  including the zero row. All equal.

The diagnostic is evidence only. The new Lean module is uncompiled
locally because Lean/Lake/gh are unavailable and direct Git DNS fails.
Parent #345 da05c19 passed Research 46572460832. Require exact-head CI
and independent review. Remaining: transfer the scalar and normalized
identities to the actual shared table fold and packed Lower invariant,
compose #375 with the #372 reference completeness, and certify all
concrete kernel checks (#376). No protected changes. Keep #178/#1 open.
