# Third edge: exact tail polynomial and fourth increment

Root #1; tasks #19/#20. Independent mathematical proof route, with partial unverified Lean formalization in `Swarm/Contributions/BBFM7ThirdEdgeTail.lean`.

Write A_i(n) = coeff_i(numB n), b(n)=A_0(n), and S_j(m)=sum_{r=0}^m r^j b(r). SourceEdge gives A_1(2m)=2S_1, A_2(2m)=2S_2, b(t)=sum_{r<=floor(t/2)}b(r), and A_1(t)=t b(t)-sum_{r<t}b(r). The recurrence gives, with t>=1 and D_i=A_i(2t)-A_i(2t-2),

D_3 = (4t^3/3+2t/3)b(t)-2 sum_{j<t}(t-j)b(j).

Summation yields 3 A_3(2m) = sum_{j<=m} [4j^3+2j-3(m-j)(m-j+1)] b(j).

## Lower ratio: m A_2(2m) <= 2 A_3(2m), m>=4

Multiply the desired difference by 3. Its exact expression is sum_{j<=m} F(m,j)b(j), where

F(m,j)=8j^3-6(m+1)j^2+(12m+10)j-6m(m+1).

Let G(m,q)=2q^3-4q^2+5qm+6q-m^2-2m and T(m,q)=(m+1-q)G(m,q).
Direct expansion gives T(m,q)-T(m,q+1)=F(m,q), and T(m,m+1)=0.
Using b(2r+1)=b(2r) and b(2r)-b(2r-2)=b(r), discrete summation by parts gives sum F(m,j)b(j)=sum_{r<=floor(m/2)} T(m,2r)b(r).

On the latter index interval the factor m+1-2r is positive. G(m,q+2)-G(m,q)=12q^2+8q+10m+12 >=0 for nonnegative q,m, so T(m,2r) has a single sign crossing from nonpositive to nonnegative. Moreover its unweighted sum, with m=2h or 2h+1, is respectively

- 2h(h-1)(h+1)(4h^2+10h+9)/5;
- (h+1)(h+2)(8h^3+16h^2-14h-15)/5.

Both are nonnegative for h>=2: the odd cubic equals 8(h-2)^3+64(h-2)^2+146(h-2)+85. The Lean candidate uses an explicit integer polynomial antiderivative scaled by 15, avoiding division. Choose a crossing index c; if all terms are negative choose c=floor(m/2)+1. By monotonicity of b, T(m,2r)b(r)>=T(m,2r)b(c) at each r, so the weighted sum is nonnegative. The module implements this algebraic subgoal, including summation by parts. Still needed: source identity 3(2A3-mA2)=sum F b.

## Upper ratio: 2 A_4(2m) <= m A_3(2m), m>=4

Let e be 1 for even t, 0 otherwise. The source jump is geometric in X^2 with coefficient e at degree 4, and has degree-2 coefficient 1 and no odd coefficients. The exact recurrence gives

D_4=A_2(2t-2)+e b(2t-2)+choose(2t,4)b(t)+choose(2t,2)A_1(t)+A_2(t).

Substitute the moment identities and expand the binomial coefficients:
D_4-(t/2)D_3 = (t^2/2-t/2)b(t)+A_2(t)+sum_{j<t} Q(t,j)b(j),
where Q(t,j)=-(t-j)(2j+t)+t+e.

For t>=5, Q<=0 on 0<=j<t, since the concave quadratic (t-j)(2j+t) is at least min(t^2,3t-2) there. On j<=floor(t/2), it is at least t^2. The index j=t-1 is outside that prefix, and Q(t,t-1)=-2t+2+e. Thus the sum is at most -(t^2-t-e)b(t)-(2t-2-e)b(t-1), using the exact prefix mass. Also A_2(t)=2 sum_{j<=floor(t/2)} j^2 b(j)<=t^2 b(t)/2. Finally b(t)<=2b(t-1): for odd t equality b(t)=b(t-1), and for even t>=2, b(t)=b(t-2)+b(t/2)<=2b(t-1) by monotonicity. Consequently

D_4-(t/2)D_3 <= (t/2+e)b(t)-(2t-2-e)b(t-1)
 <= (1-t/2+3e/2)b(t) <= 0

for odd t>=5 and even t>=6. At m=4, A_3(8)=406 and A_4(8)=738, giving 2A4<=4A3. Induct using D4<=t D3/2 and A3>=0. Multiplication of the two ratios gives A2*A4<=A3^2 for all m>=4. At m=3, 54*100<=80^2, from existing packed list p006; odd parameters copy the prior even numerator.

## Independent integer check

Iterate n=2..10000, with odd n copying prior row, even n=2t using b[n]=b[n-2]+b[t], A1[n]=A1[n-2]+n*b[t], A2[n]=A2[n-2]+2t^2*b[t], A3[n]=A3[n-2]+A1[n-2]+choose(n,3)b[t]+n A1[t], A4[n]=A4[n-2]+A2[n-2]+e*b[n-2]+choose(n,4)b[t]+choose(n,2)A1[t]+A2[t]. Start b[0]=1, other coefficients zero. All sandwich tests passed at 4997 even n=8..10000, increment tests at 4996 even n=10..10000, third LC at 4998 even n=6..10000. This checks arithmetic, not Lean.

## Handoff

Lean candidate `Swarm.BBFM7.ThirdEdgeTail.weighted_cubic_nonneg` and generic auxiliary lemmas. Next formalize the source coefficient-3 identity and fourth recurrence/increment proof above. Local Lean/lake/gh absent, git DNS failure; baseline CI blocked in protected denominator module (#17). No terminal claim. Run `python3 scripts/check_research.py --base origin/main` after baseline repair and review diagnostics.
