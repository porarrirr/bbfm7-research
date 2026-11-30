# Central offset two

Root #1; task #28. Let Q be symmetric unimodal around an integer center c and
q_i its zero-extended coefficient at c-i, so q_0≥q_1≥...≥q_10≥0.
The curvature of (1+X)^14 Q at c+5 (two below its new center) equals

    208 q_1 + 494 q_2 + 376 q_3 - 64 q_4 - 376 q_5
      - 365 q_6 - 196 q_7 - 64 q_8 - 12 q_9 - q_10.

The prefix sums of these multipliers are
208, 702, 1078, 1014, 638, 273, 77, 13, 1, 0.
Hence the expression is a nonnegative linear combination of q_i-q_(i+1).
This proves unconditional curvature at that offset. Reserve 14 factors from
the source smoothing summand; the remaining factor has the required shape.
For the geometric summand, if jumpLength(m)≥3 the point is in the existing
central curvature window. If jumpLength(m)=2 it is exactly the lower
boundary, and geometric_core_lower_boundary_curvature with the amplitude
estimate gives nonnegative curvature. Add the two inequalities and use
concavity_implies_turan. Reflection gives the upper offset.

Candidate theorem Swarm.BBFM7.CentralOffsetTwo.second_beside_center for
every n≥100. The formula and prefix sums were computed exactly; the Lean
script is unverified because the local toolchain is unavailable and main
CI fails in protected denominator modules (#17). No terminal claim.

A generalization is to use mask r=4d²−2 for offset d. Computation confirms
the same prefix-sum test for d=1,...,8, with minimal even masks
2,14,34,62,98,142,194,254. A general proof of the mask property and an
extended geometric window would cover more central positions.
