# First interior coefficient, all even n >= 6 (mathematical derivation, not Lean certified)

Root: #1. Write n=2m, m>=3. For each binary partition of 2m let e=2m-count(1), b=m-count(2). From the product summand, its coefficients at 0,1,2 are 1,e,choose(e,2)+b. Thus with uniform expectation over binary partitions and mu=E[e], the desired strict inequality at k=1 follows from mu^2 > E[choose(e,2)+b].

Since 0<=e<=2m and 0<=b<=m, the right hand side is at most ((2m-1)/2)*mu+m. It suffices that mu>=m+1/2: then mu*(mu-m+1/2)-m >= 1/2.

To establish the mean bound, let p(j) be the number of binary partitions of j, including p(0)=1. The multiplicity of e=2j for 0<=j<=m equals p(j): remove all ones and halve all remaining parts. The sequence p(j) is nondecreasing by adjoining one, and p(0)=p(1)=1, p(2)=2.

Use reference weights w(0)=w(1)=1, w(j)=2 for 2<=j<=m. The ratio p(j)/w(j) is nondecreasing: it equals 1 at 0,1,2 and is nondecreasing thereafter. The weighted mean under p is at least the weighted mean under w. Indeed the difference after multiplication by the positive totals is the sum over i<j of (j-i)*(w(i)*p(j)-w(j)*p(i)), with each term nonnegative.

The reference total is 2m and weighted sum of j is m*(m+1)-1. Consequently mu>=m+1-1/m>=m+1/2. This proves strict LC at k=1 mathematically. The analogous odd n follows from numB_even_part.

Remaining formalization: use numerator_eq_sum, coefficient identities at degrees 0,1,2, a partition bijection for fixed count(1), and a finite-sum weighted mean comparison. Local Lean and gh are unavailable; no claim of kernel validation. This is not a terminal result. The next command after implementing these lemmas is python3 scripts/check_research.py --base origin/main.
