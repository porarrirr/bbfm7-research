# Exact reproducer for bit-sensitive switching and the literal determinant

Run the Python 3 code below. No floating-point value enters a pass/fail
comparison. These are diagnostics, not a proof of the infinite claims.

```python
from fractions import Fraction as F
from math import comb
from itertools import product

def psi(a):
    return F(1) if a<=2 else F(2,3) if a==3 else F(1,2) if a==4 else F(1,3)
rho=F(8,9)
def tail(t):
    return {1:F(85,96),2:F(37,96),3:F(13,96),4:F(5,96)}.get(t,F(1,3)*F(1,2)**(t-1))
for t in range(1,100):
    assert tail(t)-tail(t+1)==F(1,2)**t*psi(t)
for a,b in product(range(1,101),range(2)):
    assert tail(max(1,(a-b+1)//2))<=rho*F(3,2)**b*psi(a),(a,b)
print('exact potential rows: 200; tail differences: 99')

def paths(m):
    ms=[]
    while m: ms.append(m);m//=2
    def rec(i,upper,ls):
        if i==len(ms):
            yield tuple(ls);return
        for l in range(ms[i]-min(ms[i],upper),ms[i]+1):
            yield from rec(i+1,(ms[i]-l)//2,ls+[l])
    return ms,list(rec(0,ms[0],[]))
counts=terms=0
for m in range(1,33):
    ms,ls=paths(m);s=sum(ms); ws=[1<<(s-sum(l)) for l in ls];W=sum(ws); B=sum(w for w,l in zip(ws,ls) if l[0]==0)
    for i in range(len(ms)):
        mass=sum(w for w,l in zip(ws,ls) if min(l[:i+1])>0)
        mom=sum(w*l[i] for w,l in zip(ws,ls) if min(l[:i+1])>0)
        assert F(mass,W)<=3*rho**i and F(mom,W)<=7*rho**i,(m,i)
        counts+=2
    if m>16:continue
    for x in [F(0),F(1,2),F(2,3),F(3,5),F(-1,2),F(1)]:
        xs=[x]
        for i in range(len(ms)):xs.append(2*xs[-1]**2-1)
        R=[xs[i]**(2*a) for i,a in enumerate(ms)]
        vals=[];tbl=[]
        for l in ls:
            H=[xs[i]**(2*(a-t))*xs[i+1]**t for i,(a,t) in enumerate(zip(ms,l))]
            p=F(1)
            for h in H:p*=h
            vals.append(p)
            T=[];pr=F(1)
            for i,h in enumerate(H):
                suf=F(1)
                for g in H[i+1:]:suf*=g
                T.append(pr*(h-R[i])*suf);pr*=R[i]
            assert sum(T)==p-pr
            tbl.append(T)
        for i in range(len(ms)):
            z=sum(w*t[i] for w,t in zip(ws,tbl))/W-sum(w*t[i] for w,t,l in zip(ws,tbl,ls) if l[0]==0)/B
            assert abs(z)<=14*rho**i*(1-xs[i]**2),(m,x,i)
            terms+=1
        assert abs(sum(w*v for w,v in zip(ws,vals))/W-sum(w*v for w,v,l in zip(ws,vals,ls) if l[0]==0)/B)<=sum(14*rho**i*(1-xs[i]**2) for i in range(len(ms)))
print('exact positive-prefix bounds:',counts,'weighted characteristic telescoping terms:',terms)

def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]

def trunc_step(P,Q,m,K):
    b=[0]*(K+1);a=[0]*(K+1)
    for j in range(K+1):
        a[j]=sum(P[j-2*t] for t in range(min(2*(m&-m),j//2+1)) if j-2*t<len(P))
        b[j]=sum(comb(2*m,j-2*t)*Q[t] for t in range(min(j//2+1,len(Q))) if j-2*t<=2*m)
    return a,b
rows=[[1]]
for m in range(1,2459):
    A,B=trunc_step(rows[-1],rows[m//2],m,15);rows.append(add(A,B))
a,b,c=A[13:16];d,e,f=B[13:16]
lhs=2*(a*e-d*b)*(f*b-c*e);rhs=b*b*(e*e-d*f)
assert 0<18*lhs<rhs<19*lhs
p=4*m-1;L=b+(p-1)*a;M=b+e+(p-1)*(a+d);N=(p+1)*b-a
cap=L*((b+e)*((p+1)*(b+e)-(a+d))-f*M)-M*b*N
assert cap>0
print('m,k=2458,14 exact literal slope: 18*lhs < rhs < 19*lhs; PC total-cap positive; ratio',float(F(lhs,rhs)))
print('A',A[13:16]);print('B',B[13:16])
```

Executed output:

```
exact potential rows: 200; tail differences: 99
exact positive-prefix bounds: 270 weighted characteristic telescoping terms: 324
m,k=2458,14 exact literal slope: 18*lhs < rhs < 19*lhs; PC total-cap positive; ratio 0.05508344952559519
A [22513811748772562561547813329505219978936422961123904, 7552942514821750292485701164005827192012617165995934464, 2369539492361702197239419932988071106173622466827170475552]
B [199614302133868086066383393138126238788905754497440, 70072106000995977060361020777701120227472498619046208, 22957559412573394486953560305876032296892265554847641952]
```

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
