# Third edge via the half-range mass and two ratio bounds

Related to #20 and #1. Let A_k(m)=[X^k]numB(2m), b_j=[X^0]numB(j),
j=m+1, S=sum_{i<j} b_i, T=sum_{i<j}(j-i)b_i, M2=sum_{i<j}i^2 b_i.
The checked identities are A1(m)=2 sum i b_i, A2(m)=2 M2,
and [X]numB(j)=j b_j-S. The recurrence gives exactly

    ΔA2 = 2 j^2 b_j
    3 ΔA3 = (4j^3+2j)b_j - 6 T
    ΔA4 = A2(m) + δ S + choose(2j,4)b_j
          + choose(2j,2)[X]numB(j) + [X^2]numB(j),

where δ=[X^4]jump(m) lies in [0,1]. The last term is at most j^2 b_j/2 by the second-moment formula at floor(j/2).

## Lower ratio

For j≥7, put V_i=i^2+2(j-i). The partition counts satisfy b_i≤b_j for i<j, and b_i≤b_j/2 for i≤floor(j/2). The latter follows from
b_j=b_{2 floor(j/2)-2}+b_{floor(j/2)} and monotonicity.
Thus

    2 sum_{i<j} V_i b_i ≤ b_j(2 sum_{i<j}V_i - sum_{i≤floor(j/2)}V_i).

The full sum satisfies 6 sum V_i=2j^3+3j^2+7j.
The half sum is ≥j^2+j: subtracting j^2+j gives
r(2r^2-3r+7)/6 for j=2r, and r(r+1)(2r-5)/6 for j=2r+1.
Therefore 6 sum V_i b_i ≤ (2j^3+4j)b_j. Substitution in the cubic increment yields

    2 ΔA3 ≥ j ΔA2 + A2(m).

## Upper ratio

For j≥5, define W_i=2j^2-2j-2-4i^2+2ji.
For 0≤i≤j-1, W_i≥0 since
W_i=(j-1-i)(4i+2j-4)+4j-6.
For i≤floor(j/2), W_i≥2j^2-2j-2; the sum of b_i over that half is EXACTLY b_j.
The index j-1 is outside the half and W_{j-1}=4j-6.
Also b_{j-1}≥b_j/2 by the same count recurrence. Consequently

    sum W_i b_i ≥ (2j^2-5)b_j ≥ (2j^2-j)b_j.

Expanding the fourth and third increments, using δ≤1, gives

    2ΔA4 - jΔA3 ≤ (2j^2-j)b_j - sum W_i b_i ≤ 0.

## Conclusion

The base coefficient vectors at m=4,5,6 start with
(10,54,182,406,738), (14,94,382,1040,2228),
(20,166,814,2718,7100). They satisfy
m A2 ≤ 2 A3 and 2 A4 ≤ m A3.
The two increment inequalities imply both bounds at every m≥4 by induction
(using nonnegativity of A3 for the upper bound).
Multiplication yields A2 A4≤A3². At m=3, the triple is (54,80,100),
so 5400≤6400. Odd n follows from numB_even_part.

The Lean module now compiles locally with
`lake env lean -M6144 -DwarningAsError=true Swarm/Contributions/BBFM7ThirdEdgeMoments.lean`.
The theorem `Swarm.BBFM7.ThirdEdgeMoments.third_edge` proves
`(numB n).coeff 2 * (numB n).coeff 4 ≤ ((numB n).coeff 3)^2` for every `6 ≤ n`.
Together with the first and second edge theorems this removes the first three
nontrivial coefficient edges from the interior obstruction. This is still not
a terminal proof. Full verification command:
`python3 scripts/check_research.py --base origin/main`.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3277 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
