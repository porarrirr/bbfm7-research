# One-sided mixed residual margin

Refs #35, #27, #1. Write F,G for the corrected geometric and smoothing residual terms in PR #30. At a triple write (a,b,c), (A,B,C), p=n-2, D_F=p(b²-ac)-(b-a)(c-b) and similarly D_G. The identity in PR #30 shows that, with positive middle coefficients and nonnegative left coefficients, D_G>=0 and

    (B+(p-1)A)^2 D_F >= p^2(p-1)(aB-Ab)^2

suffice for the mixed term. This removes the need for a quantitative smoothing margin, but the displayed inequality is still unproved for all n. Candidate Lean lemma cross_of_left_margin is standalone and uses only ring arithmetic.

Exact independent Python screening over even n=100..400, all lower-half residual positions including zero and the center-adjacent position, found 132299 triples, no failures of the geometric-only condition, and 636 failures of the reversed smoothing-only condition. Both component PC defects were nonnegative throughout. The first reversed failure is n=100,k=1, F=(9042,699328,28430756), G=(786,77814,3843144). The candidate Lean theorem smoothing_only_fails certifies the arithmetic inequality for those constants only, not their source identification.

Reproduce with Python 3:

```python
from math import comb
rows=[[1]]
count=badF=badG=0
for m in range(1,201):
    n=2*m
    q=2*(m&-m)
    prev,half=rows[-1],rows[m//2]
    G=[0]*(2*len(half)-1+n)
    mask=[comb(n,k) for k in range(n+1)]
    for j,v in enumerate(half):
        for k,w in enumerate(mask):
            G[2*j+k]+=v*w
    F=[0]*len(G)
    for j,v in enumerate(prev):
        for k in range(q):
            F[j+2*k]+=v
    rows.append([f+g for f,g in zip(F,G)])
    if m<50: continue
    def lower_residual(row):
        out=[]
        r=0
        for v in row[:len(row)//2]:
            r=v-r
            out.append(r)
        return [0]+out+[out[-1]]
    f,g=lower_residual(F),lower_residual(G)
    p=n-2
    for k in range(len(f)-2):
        a,b,c=f[k:k+3]
        A,B,C=g[k:k+3]
        assert b>0 and B>0 and a>=0 and A>=0
        Df=p*(b*b-a*c)-(b-a)*(c-b)
        Dg=p*(B*B-A*C)-(B-A)*(C-B)
        assert Df>=0 and Dg>=0
        LF=b+(p-1)*a
        LG=B+(p-1)*A
        spread=p*p*(p-1)*(a*B-A*b)**2
        count+=1
        badF+=Df*LG*LG<spread
        badG+=Dg*LF*LF<spread
print(count,badF,badG)
# 132299 0 636
```

No terminal proof. Local lean/lake/gh unavailable and git DNS fails; baseline issue #17 is separate. Next: prove the displayed geometric-only bound or find a counterexample at larger n, and run the prescribed research verification after baseline repair. The criterion is stronger than the original mixed condition and must not be assumed.
