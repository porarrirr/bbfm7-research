# Exact polynomial and rational reproduction

Copy the Python 3 code below to a file and run it. This is diagnostic evidence over m=0..32, not a Lean or unbounded proof. The additional final scalar saving assertion was checked separately with Fraction arithmetic. No external dependencies.

```python
from fractions import Fraction as F
from functools import lru_cache
from math import comb

def add(p,q):
    r=[0]*max(len(p),len(q))
    for i,v in enumerate(p):r[i]+=v
    for i,v in enumerate(q):r[i]+=v
    return tuple(r)
def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        if a:
            for j,b in enumerate(q):
                if b:r[i+j]+=a*b
    return tuple(r)
def expand2(p):
    r=[0]*(2*len(p)-1);r[::2]=p;return tuple(r)
@lru_cache(None)
def bn(n):return tuple(comb(n,k) for k in range(n+1))
@lru_cache(None)
def jump(m):
    L=2*(m&-m);return tuple(1 if k%2==0 else 0 for k in range(2*L-1))
@lru_cache(None)
def P(m):
    if m==0:return (1,)
    return add(mul(jump(m),P(m-1)),mul(bn(2*m),expand2(P(m//2))))
@lru_cache(None)
def tail(m,a):
    if m==a:return (1,)
    return mul(jump(m),tail(m-1,a))
@lru_cache(None)
def Q(m,a):return mul(tail(m,a),P(a))
@lru_cache(None)
def block(m,j):return mul(mul(tail(m,j),bn(2*j)),expand2(P(j//2)))
@lru_cache(None)
def two(m,j):return mul(mul(bn(2*j),expand2(bn(m-j))),expand2(Q(m//2,j//2)))
@lru_cache(None)
def core(m):
    if m==0:return (0,)
    return add(mul(jump(m),core(m-1)),mul(bn(2*m-2),expand2(P(m//2))))
def strip(p):
    while len(p)>1 and p[-1]==0:p=p[:-1]
    return p
@lru_cache(None)
def ev(p,z):
    v=F(0)
    for x in p[::-1]:v=v*z+x
    return v
@lru_cache(None)
def multi(z,h):
    q=F(1)
    while h:
        q*=((1+z*z)/(1+z)**2)**h
        z=z*z;h//=2
    return q

def go(M=32):
    counts=dict(path=0,prefix=0,core=0,conditional=0,tail=0,ratios=0,moments=0,mgf=0,step=0)
    for m in range(M+1):
        for a in range(m+1):
            assert block(m,a)==two(m,a);counts['path']+=1
            s=(0,)
            for j in range(a+1):s=add(s,two(m,j))
            assert s==Q(m,a);counts['prefix']+=1
        assert strip(add(tail(m,0),mul((1,2,1),core(m))))==P(m);counts['core']+=1
        for z in (F(1,32),F(1,8),F(1,2),F(1),F(2),F(5)):
            r=(1+z*z)/(1+z)**2;v=(1+1/r)/2
            masses=[ev(block(m,j),z) for j in range(m+1)]
            for a in range(m+1):
                for b in (0,1):
                    if b>a:continue
                    w=masses[b:a+1][::-1];s=sum(w);counts['conditional']+=1
                    assert s>0
                    if b==0:assert s==ev(Q(m,a),z)
                    else:assert s==(1+z)**2*ev(mul(tail(m,a),core(a)),z)
                    for i in range(len(w)-1):
                        assert w[i+1]<=r*w[i];counts['ratios']+=1
                    for h in range(len(w)+1):
                        assert sum(w[h:])<=r**h*s;counts['tail']+=1
                    s1=sum(i*x for i,x in enumerate(w));s2=sum(i*i*x for i,x in enumerate(w))
                    assert (1-r)*s1<=r*s;assert (1-r)**2*s2<=r*(1+r)*s;counts['moments']+=2
                    assert (1-r*v)*sum(v**i*x for i,x in enumerate(w))<=(1-r)*s;counts['mgf']+=1
                    if r<=F(8,15):
                        for p in (2*(m-a),2*(m-a)+1):
                            assert 2*(m-a)<=p+1
                            assert sum((m-a+i)**2*x for i,x in enumerate(w))<= (F(p*p,2)+2*F(184,49)+2*F(8,7)+F(1,2))*s
                            counts['step']+=1
    print(counts)
    print('All exact checks passed.')

def multiscale(M=32):
    checks={'block_multiscale':0,'prefix_multiscale':0,'tail_multiscale':0,'two_scale_moments':0,'two_scale_square_payment':0}
    for m in range(M+1):
        for z in (F(1,32),F(1,2),F(5,8),F(3,4),F(1),F(2)):
            A=[ev(block(m,j),z) for j in range(m+1)]
            S=[];v=0
            for a in A:v+=a;S.append(v)
            for a in range(m+1):
                for h in range(m-a+1):
                    r=multi(z,h)
                    assert A[a]<=r*A[a+h];checks['block_multiscale']+=1
                    assert S[a]<=r*S[a+h];checks['prefix_multiscale']+=1
                for b in (0,1):
                    if b>a:continue
                    w=A[b:a+1][::-1];T=sum(w)
                    for h in range(len(w)+1):
                        assert sum(w[h:])<=multi(z,h)*T;checks['tail_multiscale']+=1
                    if F(3,5)<=z<=1 and z*z>=F(3,8):
                        s1=sum(i*x for i,x in enumerate(w));s2=sum(i*i*x for i,x in enumerate(w))
                        assert s1<=F(6,7)*T and s2<=2*T;checks['two_scale_moments']+=2
                        for p in (2*(m-a),max(0,2*(m-a)-1)):
                            assert sum((m-a+i)**2*x for i,x in enumerate(w))<= (F(p*p,2)+4+F(12,7)+F(1,2))*T
                            checks['two_scale_square_payment']+=1
    a,b=F(8,15),F(73,121); t=a*a*b
    E=(a+t)/(1-t); E2=(a+3*t+3*a*t+t*t)/(1-t)**2
    assert E<F(6,7) and E2<2
    assert F(13,2)+2*E2+2*E+F(1,2)<13
    assert F(13,2)+4+F(12,7)+F(1,2)<13
    assert F(2)-F(5,4)+F(7,2)**2-9==4
    print(checks)
    print('mean upper',E,'second moment upper',E2,'invariant fixed point',4*E2+4*E+1)
    print('All multiscale checks passed.')

if __name__=='__main__':
    go()
    multiscale()

```

Output of the completed runs:

```
{'path': 561, 'prefix': 561, 'core': 33, 'conditional': 6534, 'tail': 81708, 'ratios': 68640, 'moments': 13068, 'mgf': 6534, 'step': 2178}
All exact checks passed.
{'block_multiscale': 39270, 'prefix_multiscale': 39270, 'tail_multiscale': 81708, 'two_scale_moments': 6534, 'two_scale_square_payment': 6534}
mean upper 19192/22553 second moment upper 1002232504/508637809 invariant fixed point 6248916529/508637809
All multiscale checks passed.
```

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3340 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
