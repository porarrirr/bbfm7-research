# Exact shifted-saddle diagnostics

These are the exact rational calculations in the accompanying shifted-unit-saddle.md note, reformatted for readability (extra scalar-domain assertions included). The first checks continuous interval bounds, not merely sampled parameter values. The second checks the actual tilted finite path law and does not serve as an infinite-row proof. Run each Python block separately. Floats are used for display only.

## 1. Interval certificate

```python
from fractions import Fraction as Q
from math import isqrt, factorial
M = 2**18

def E(x):
    # Rigorous upper bound on exp(-x), x nonnegative.
    assert x >= 0
    if x >= 64:
        return Q(10,27)**min(128,int(x))
    x = Q(int(x*256),256)
    return 1/sum(x**j/factorial(j) for j in range(64))

def up_sqrt(x,scale=10000):
    assert x >= 0
    q = x*scale**2
    a = isqrt(q.numerator//q.denominator)+1
    return Q(a,scale)

def check(lo,hi,frac):
    z = Q(hi,M)
    assert 0 < z <= Q(65538,M)
    assert z*(1+z)**2 < Q(1,2)
    def tail(a):
        return 8**a*z**7/(1-2**a*z**8)
    def S(a):
        return 2**a*z+4**a*z**3+tail(a)
    Vlo = 2*lo/(1+z)**2
    Vhi = 2*hi*(1+S(1))
    R = 1-frac-Q(2,M)
    d = 2*Q(23,48)**2*R/(1+(1+z)**2*S(1))
    D = 1+2*z+sum(
        min(2*w*(Q(7,8)+Q(45,32)*z**(w//2)+z**w/2),
            2*hi*z**(w-1)) for w in [2,4])+2*hi*tail(0)
    DV = 1+2*z+sum(
        min(3*w*w,2*hi*w*z**(w-1))
        for w in [2,4])+2*hi*tail(1)
    v = 2/(1+z)**2
    B3 = 2+4*S(2)
    B4 = 2+4*S(3)
    c2 = (D*D+DV)/(2*v*lo)
    c4 = (D*B3+B4)/(6*v*v*lo)
    c6 = B3*B3/(72*v**3*lo)
    I = [up_sqrt(Q(22,7)/(4*d))]
    for r in range(2,10,2):
        I.append(Q(r-1,2)/d*I[-1])
    smax = Q(22,7)*up_sqrt(Vhi)
    bad = E(2*frac*lo/(1+z)**2)
    bad2 = E(lo/(1+z)**2)
    bad3 = E(3*lo/(2*(1+z)**2))
    d1 = (1-Q(2,M))/(10*(1+(1+z)**2*S(1)))
    d2 = (Q(1,2)-Q(2,M))/(10*(1+(1+z)**2*S(1)))
    def IG(d,r):
        return up_sqrt(Q(22,7)/(4*d))*(1 if r==0 else 1/(2*d))
    high = E(2*(2*(1-frac)-Q(2,M))*Q(23,48)**2*lo/(1+z)**2)
    errors = []
    for r in [0,2]:
        j = r//2
        good = c2*I[j+1]+c4*I[j+2]+c6*I[j+3]
        rare = (bad*(IG(d1,r)+2)+bad2*IG(d2,r)
                +(bad3+high)*smax**(r+1)/(r+1))
        gtail = E(Vlo/4)*(2 if r==0 else 4)
        mult = Q(1,2)/Vlo if r==2 else 0
        errors.append(good+rare+gtail+mult)
    return errors

lo=15
cnt=0
max0=(Q(0),0)
max2=(Q(0),0)
while lo<65538:
    hi=min(65538,lo+max(1,lo//16))
    a=check(lo,hi,Q(1,6))
    assert a[0]<Q(21,100),(lo,a[0])
    assert a[1]<Q(113,100),(lo,a[1])
    max0=max(max0,(a[0],lo))
    max2=max(max2,(a[1],lo))
    cnt+=1
    lo=hi
assert cnt==147
print('boxes',cnt,'max',float(max0[0]),max0[1],float(max2[0]),max2[1])
assert 1+8*31**3<2**18
```

Executed on 147 intervals, upper bounds for r=0 and r=2: 0.20045524990579483 and 1.1299655445494532, both at lower endpoint 15.

## 2. Exact centered top-lag moments

```python
from fractions import Fraction as F
checks=0
for m in list(range(1,33))+[47,48,49,63,64,65,95,96,97,127,128]:
    ms=[m>>i for i in range(m.bit_length())]
    d=len(ms)
    for z in [F(1,128),F(1,32),F(1,16),F(1,8),F(1,4)]:
        weights=[]
        for i,t in enumerate(ms):
            a=z.numerator**(1<<i)
            b=z.denominator**(1<<i)
            u=(a+b)**2
            v=a*a+b*b
            weights.append([u**(t-l)*v**l for l in range(t+1)])
        C=[None]*d
        D=[None]*d
        for i in reversed(range(d)):
            C[i]=[1 if i==d-1 else D[i+1][ms[i+1]-(ms[i]-l)//2]
                  for l in range(ms[i]+1)]
            vals=[w*c for w,c in zip(weights[i],C[i])]
            tail=[0]*(len(vals)+1)
            for l in reversed(range(len(vals))):
                tail[l]=tail[l+1]+vals[l]
            D[i]=tail
        p=z/(1+z)
        p1=z*z/(1+z*z)
        a=2*(p-p1)
        r=(1+z*z)/(1+z)**2
        assert a*(1+r)<=2*(1-r)
        for core in [False,True]:
            mass=[w*c for w,c in zip(weights[0],C[0])]
            if core:
                mass[-1]=0
            total=sum(mass)
            assert total>0
            E1=F(sum(l*x for l,x in enumerate(mass)),total)
            E2=F(sum(l*l*x for l,x in enumerate(mass)),total)
            assert (1-r)*E2<=(1+r)*E1
            assert a*a*E2-2*a*E1+1<=1
            assert p*E1<=F(1,2)
            tail=[0]*(len(mass)+1)
            for l in reversed(range(len(mass))):
                tail[l]=tail[l+1]+mass[l]
            assert all(tail[l+1]<=r*tail[l] for l in range(len(mass)))
            checks+=3+len(mass)
print('actual top exact checks',checks)
assert checks==15790
```

Executed: 15,790 actual top-law moment and tail comparisons, no failures. The extra scalar identity check per row/tilt is not included in this count.
