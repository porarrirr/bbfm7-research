# Second residual and geometric residual reduction

Root #1; task #34. This is a candidate formal development. The Lean module has now been compiled locally with `lake env lean -M6144 -DwarningAsError=true`; full research verification is still pending on this branch.

Let R_n be the existing odd-degree residual, and T_n=R_n/(1+X). The reflection symmetry of R_n implies R_n(-1)=0 (pair coefficient j with degree-j). Thus the division is exact; T_n has even-degree reflection and support. For even n=2m, m>=5, T_n has strictly positive coefficients throughout its support: T_0=b(n)>0; T_1=coeff_1(numB n)-2b(n)>0 by the existing first-moment inequality; the stride relation T_{k+2}-T_k=R_{k+2}-R_{k+1} gives the two lower-half parity subsequences increasing, and reflection handles the upper half. This does NOT imply adjacent unimodality or PC of T_n.

## Unconditional geometric residual shape

Write C=center(2m), q=jumpLength(m), P=R_{2m}, E=signedCorrection(m), F=jump(m)*P+E. For m>=49, use the existing quantitative source slopes for P. Its first difference delta has reflection delta(2C-z)=-delta(z). For C<=k<=C+q-2, the sum of delta(k-2j) over j=0..q-1 has its initial segment 0..k-C cancel under reflection; all remaining terms are nonnegative, and the first remaining index is 2C-k-2 in [C-q,C-2]. Therefore the geometric core slope is at least 3^(2m)+2*2^(2m). The correction can reduce it by at most 2 amplitude(2m+2)<=8*2^(2m), so the corrected slope is at least 2*2^(2m)>0. Below the correction use existing geometric shape closure. Exact subtraction from the full residual and smoothing gives symmetry and support, and the positive constant coefficient yields positivity everywhere in support. In particular the two middle triples of F satisfy PC for any nonnegative parameter.

## Conditional full geometric PC

The exact identity F=uniform(2q)*T_{2m}+E turns the even-step convolution into an ordinary interval convolution. If T_{2m} has HasShape and PC parameter 2m-1, the existing uniform closure gives PC parameter 2m for the core. Every triple strictly below the correction is unchanged. For k from C-1 through C+q-2 (lower middle), the uniform curvature is delta_T(k-2q+1)+delta_T(2C-2-k), by reflection. The first term is nonnegative by shape; the reflected slope lies in [C-q,C-1]. If slopes in that band are at least 4 amplitude(2m+2), this absorbs the signed correction curvature. Ordinary nonnegative concavity implies PC for p>=1, and reflection handles the upper half. Hence geometric_pc_of_secondResidual gives the entire geometric PC condition of PR #30 from explicit stronger hypotheses on T.

## Exact screening and caveat

The local Python integer recurrence with carry-free multiplication checked 231675 lower-half residual triples (even n=20..512) and 2238 central second-residual slopes (even new n=100..512). No violations of T shape, PC with the stronger parameter n-3, or the central slope hypothesis were found. The run aimed at n=640 but hit its time limit after printing the completed n=512 checkpoint. In the same scan, the stronger one-sided mixed margin condition (D_F L_G^2 >= p^2(p-1)(aB-Ab)^2, notation in PR #30) had no failures, whereas the version using D_G alone already failed at n=64,k=1. These are exact computations, not kernel certificates. For n>=20 the naive MLR condition G/F nondecreasing does fail, first at n=22,k=32, and the stronger universal-ratio extremes fail; do not assume them.

The algorithm follows the packed scan in the residual-pc-bridge note, forms T by exact successive subtraction from R, and evaluates all the polynomial inequalities as Python integers. Reproduction:
- after obtaining the two source arrays f,g, subtract the central alternating amplitude from f, then divide both by 1+X, giving F and G;
- R=F+G and T is its quotient by 1+X;
- for each lower-half index k=0..center(n)-1, check T[k-1]<=T[k] (zero left padding) and (T[k]-T[k-1])*(T[k+1]-T[k]) <= (n-3)*(T[k]^2-T[k-1]*T[k+1]);
- for each new n=2m+2>=100, use the previous T and check T[j]-T[j-1]>=4*amplitude(n) for C-q<=j<C;
- with triples (a,b,c),(A,B,C) of F,G, set p=n-2, D_F=p*(b*b-a*c)-(b-a)*(c-b), L_G=B+(p-1)*A, and check the stated one-sided margin.

Candidate module Swarm/Contributions/BBFM7GeometricSecondResidual.lean. The source and verifier are unchanged. This branch fixes the small Lean elaboration errors in the original candidate and compiles the module locally; full `scripts/check_research.py` evidence is reported separately. Maintenance PR #39 separated numerator verification from the protected denominator certificates.

Next: prove the stronger second-residual invariant (adjacent shape, PC and central slope) or find a direct geometric PC proof. The one-sided mixed bound is still unproved.

## Further reduction and parallel work

A strictly positive, symmetric, log-concave coefficient sequence must be unimodal: any strict lower-half decrease propagates to its reflected coefficient, contradicting symmetry. Since positivity and support of T are proved independently, PC implies its adjacent shape via secondResidual_shape_of_PC. PR #43 independently gives a stronger conditional geometric-PC bridge using PC slope-growth and a separate boundary case; its shape hypothesis can be discharged by the new positivity/shape result (after identifying the identical quotient). Our unconditional geometric shape and middle triples are separate from that conditional theorem. No duplicate completion claim.

The earlier candidate was based on PR #44. PR #30's module compiled in run 46393923595; PR #16's module compiled in run 46393765074, but full audit failed on protected denominator builds before maintenance PR #39. No protected files are changed here.
