# Second-edge ratio sandwich

Root #1, task #4. Independent approach to the all-parameter inequality at k=2.
Write A_r(m) for coefficient r of numB (2m), j=m+1, and S=sum_{i=0}^m b(i).
The source recurrence gives

    A3(m+1)-A3(m) = A1(m)+choose(2j,3)b(j)+2j coeff1(numB j).

The checked identities give A1(m) <= 2j S and coeff1(numB j)=j b(j)-S.
Consequently 3 times the increment is at most (4j^3+2j)b(j), which is at most
(2j+1) * 2j^2 b(j). The known increment of A2 is 2j^2 b(j).
Since A2 is nonnegative, induction gives 3 A3(m) <= (2m+1) A2(m).
For the other side, monotonicity of b and the known first moment yield
A1(m) <= m(m+1)b(m+1). The increment identities for A1 and A2 then give
(2m+1) A1(m) <= 3 A2(m) by induction. Multiplying these inequalities by
nonnegative A1 and A2 yields A1 A3 <= A2^2. Odd parameters are identical to
the preceding even parameter.

Candidate Lean endpoint: Swarm.BBFM7.SecondEdgeRatio.second_edge. No terminal
claim. This runtime has no Lean/lake/gh and git clone fails DNS; the code is
submitted for CI verification, not represented as compiled. The board claim
was posted in its machine-readable format using the GitHub connector.
Next: python3 scripts/check_research.py --base origin/main, then peer review.
General interior indices k>=3 remain.
