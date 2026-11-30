# Third edge via reflected moment bound

Status: mathematical derivation and candidate Lean code, not yet CI-verified.

Put A_i(m) = coeff_i(numB(2m)), M_p(m) = sum_{j=0}^m j^p b(j), and t=m+1. The partition counts b are nonnegative and nondecreasing. Upstream proves A_2=2 M_2, first_balance(t): c_1(t)=t b(t)-b(2m), and the exact recurrence. Here c_i(t)=coeff_i(numB(t)).

1. Cubic lower bound. The cubic increment is A_1(m)+choose(2t,3)b(t)+2t c_1(t). The first and last terms are nonnegative. Hence 3 A_3(m) >= 4 M_3(m)-6 M_2(m) by induction, since 3 choose(2t,3)=4t^3-6t^2+2t.

2. Quartic upper bound. The increment is A_2(m)+J_4 b(2m)+choose(2t,4)b(t)+choose(2t,2)c_1(t)+c_2(t), with 0<=J_4<=1. From the exact second moment A_2(m)<=2m^2 b(2m), and c_2(t)<=t^2 b(t) by even-part reduction. As 2m^2+1<=t(2t-1)=choose(2t,2), the first two terms are canceled by the negative term in first_balance(t). Thus the increment is <= [choose(2t,4)+2t^3] b(t). The bracket is (2/3)t^4+(11/6)t^2-(1/2)t <= (2/3)t^4+2t^2. Sum to obtain 3 A_4(m)<=2 M_4(m)+6 M_2(m).

3. Reflection. For any nondecreasing w and g satisfying g(m-j)=-g(j) with g(j)>=0 for 2j>=m and g(j)<=0 for 2j<=m, pair j with m-j. Then sum g(j)w(j)>=0. Apply this to g(j)=2j-m, w(j)=j^2 b(j) to obtain m M_2<=2 M_3. Apply it to g(j)=j(m-j)(2j-m), w(j)=j b(j) to obtain 2 M_4<=3m M_3-m^2 M_2. Multiply by 4 M_2 and complete the square: 8 M_2 M_4<=9 M_3^2, since (3 M_3-2m M_2)^2>=0.

4. For m>=48, M_3>=24 M_2, so 4 A_3>=5 M_3 and 64 M_2^2<=M_3^2. Combine the bounds:
48 A_2 A_4 <= 64 M_2 M_4+192 M_2^2 <=75 M_3^2 <=48 A_3^2.
Thus the third edge holds for even n>=96, and odd n follow from numB_even_part. An independently checked bounded certificate through n=97 would complete this fixed-index case for all n>=6. The theorem does not establish the conjecture's unrestricted interior.

Candidate: Swarm.BBFM7.ThirdEdge.thirdEdgeLarge, commit 7fc4ea4a86337a6440fc256fb9283edb72d6be90. Local Lean/lake/gh absent; DNS to github.com fails. Baseline main Research verification failure is tracked in #17. No protected files changed. Run python3 scripts/check_research.py --base origin/main in a provisioned environment and inspect Research verification.
