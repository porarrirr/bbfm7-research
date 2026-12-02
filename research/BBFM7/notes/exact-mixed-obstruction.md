# Exact obstruction to the residual mixed step

This is **not** a counterexample to RevisedConjecture7. It rules out two stronger sufficient conditions investigated in #35 / PR #47. In particular the individual power-concavity defects and their sum can stay nonnegative even when the mixed term is negative.

Let n=2m and let F,G denote the geometric and smoothing summands of numB(n). For indices strictly below the center the residual summands have coefficients f_k=F_k-f_{k-1}, g_k=G_k-g_{k-1}, with f_{-1}=g_{-1}=0. Here the right-hand sides use the *previous residual coefficient*, not the previous source coefficient. This follows by multiplication by 1+X; the central correction affects no coefficient in this range.

For triples (a,b,c),(A,B,C), write
D_F=p(b²-ac)-(b-a)(c-b), D_G=p(B²-AC)-(B-A)(C-B),
l_F=b+(p-1)a, l_G=B+(p-1)A.
The mixed defect is
p(2bB-aC-Ac)-(b-a)(C-B)-(B-A)(c-b).
The geometric-only sufficient condition from PR #47 is
D_F*l_G² >= p²(p-1)(aB-Ab)².
For positive middle coefficients the sign of the mixed defect is the sign of
D_F*l_G²+D_G*l_F²-p²(p-1)(aB-Ab)².

Exact Python integer computation finds:
* Residual geometric-only bound fails at n=1592, k=11, p=1590.
* Residual mixed defect fails at n=4916, k=14, p=4914.
* Source mixed defect also fails at n=4916, k=14, p=4915.
* The individual defects and the full-sum defect are positive at the residual mixed witness. Thus this does not negate the desired coefficient inequality.
* In the scanned rectangle (even n=100..20000 and k=1..39, 388089 positions each for source and residual), the original parameter produces 252515 residual geometric-only failures and 171310 residual mixed failures, and 252486 source geometric-only failures and 171290 source mixed failures. At doubled parameters 2n-2 and 2n-1 respectively, there were no failures of these tests. This is only a bounded computation, not a proof of the doubled-parameter step.

## Reproduce

```python
from math import comb
M,R=10000,40
rows=[[1]+[0]*R]
first={}; counts={}
for m in range(1,M+1):
    n=2*m; q=2*(m&-m); prev,half=rows[-1],rows[m//2]
    Bn=[comb(n,k) for k in range(R+1)]
    F=[sum(prev[k-2*i] for i in range(min(q,k//2+1))) for k in range(R+1)]
    G=[sum(Bn[k-2*i]*half[i] for i in range(k//2+1)) for k in range(R+1)]
    rows.append([x+y for x,y in zip(F,G)])
    if m<50: continue
    f=[];g=[];a=A=0
    for v,w in zip(F,G):
        a=v-a; A=w-A; f.append(a); g.append(A)
    for tag,X,Y in [('source',F,G),('residual',f,g)]:
        for k in range(1,R):
            a,b,c=X[k-1:k+2]; A,B,C=Y[k-1:k+2]
            LC=b*b-a*c; LC2=B*B-A*C
            for label,p in [('base',n-(1 if tag=='source' else 2)),
                            ('double',2*n-(1 if tag=='source' else 2))]:
                DF=p*LC-(b-a)*(c-b); DG=p*LC2-(B-A)*(C-B)
                lf=b+(p-1)*a; lg=B+(p-1)*A
                spread=p*p*(p-1)*(a*B-A*b)**2
                for sub,fail in [('mixed',DF*lg*lg+DG*lf*lf<spread),
                                 ('geometric_only',DF*lg*lg<spread),
                                 ('sum',p*((b+B)**2-(a+A)*(c+C))<((b+B)-(a+A))*((c+C)-(b+B)))]:
                    key=(tag,label,sub)
                    if fail:
                        counts[key]=counts.get(key,0)+1
                        first.setdefault(key,(n,k))
            if tag=='residual' and (n,k) in [(1592,11),(4916,14)]:
                p=n-2
                print(n,k,(a,b,c,A,B,C),
                      p*(2*b*B-a*C-A*c)-(b-a)*(C-B)-(B-A)*(c-b))
print(counts,first)
```

The accompanying draft Lean modules formalize the truncated recurrence, its connection to the source coefficients, arithmetic on the explicit triples, and conditional source-level witnesses. The two finite table equalities are **not yet kernel-certified**, and the draft modules themselves await CI. Do not treat this PR as a complete formal refutation. A next step is to certify the table entries by efficient chunked reflection, or to use the exact obstruction to replace the invalid mixed hypothesis by a weaker, mass-weighted or doubled-parameter one.
