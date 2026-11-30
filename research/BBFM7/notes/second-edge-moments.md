# Second edge via cubic moments

Candidate, not yet Lean-verified. Let M_p(m) = sum_{j=0}^m j^p b(j), and write A_i(m) for coefficient i of numB(2m). The upstream results give A_1=2 M_1 and A_2=2 M_2.

The exact even recurrence implies
A_3(m+1)-A_3(m)=A_1(m)+choose(2m+2,3)b(m+1)+(2m+2)coeff_1(numB(m+1)).
The marked-one balance and b_even_sum bound the first and last terms together by 2(m+1)^2 b(m+1). Hence 3 A_3(m) <= 4 M_3(m)+2 M_1(m) by induction.

The monotonicity of b gives 2 M_1(m) <= m(m+1)b(m), and inductively (2m+1)M_1(m) <= 3 M_2(m). Also M_3 <= m M_2 and M_1 <= M_2. Multiplication by the nonnegative moments gives
3 M_1 A_3 <= 4 M_1 M_3 + 2 M_1^2 <= (4m+2) M_1 M_2 <= 6 M_2^2.
Thus A_1 A_3 <= A_2^2. Odd parameters follow by numB_odd.

Candidate theorem: Swarm.BBFM7.SecondEdge.secondEdge in Swarm/Contributions/BBFM7SecondEdge.lean (initial code commit d330d974d7bc146908003b759f712327f5c444aa).

Local verification is blocked: lean, lake and gh are absent; git ls-remote to github.com fails DNS. Run python3 scripts/check_research.py --base origin/main in a provisioned checkout or inspect the Research verification workflow on the draft PR. No endpoint is asserted.
