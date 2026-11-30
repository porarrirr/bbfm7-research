# Exact arithmetic reproducer for aggregate variance saddle bound

Extract the two fenced Python scripts into temporary files and run them
separately with Python 3. The finite checks are evidence for the
analytic proof in aggregate-variance-saddle.md, not a Lean proof of it.
No floating-point values are used in the assertions.

## Scalar integration budgets

```python
from fractions import Fraction as F
from math import factorial, comb
N=2**16
B=1+F(7,10)*16
A=F(7,2)*B+F(73,4)
E=lambda n:F(10,27)**n
I=[F(29,20)]
for r in range(2,10,2):
    I.append(F(4*(r-1),3)*I[-1])
assert F(22,7)*F(8,3)<4*I[0]**2
def exp_integral(r,x,rate):
    return sum(F(comb(r,j)*x**(r-j)*factorial(j),1)/rate**(j+1)
               for j in range(r+1))
for r in (0,2):
    j=r//2
    good=((A*A+11*B*B)*I[j+1]+(F(40,7)*A+12)*I[j+2]+8*I[j+3])/N
    bad=20*E(12)*(8 if r==0 else 320)
    tail=max(E(12)*exp_integral(r,22,F(1)),
             E(12)*exp_integral(r,32,F(4,5)))
    outer=2*E(90)*exp_integral(r,180,F(1,2))
    gauss=E(242)*exp_integral(r,22,F(22))
    rare=3*E(N//4)*(8*256)**(r+1)
    mult=F(1,N) if r==2 else F(0)
    total=good+bad+tail+outer+gauss+rare+mult
    assert total < (F(1,4) if r==0 else F(21,20))
    print(r, 'good',float(good),'bad',float(bad),'tail',float(tail),'total',float(total))
```

Executed:

```text
0 good 0.2066975321694026 bad 0.0010659941288601066 tail 8.328079131719583e-06 total 0.20777185437739443
2 good 0.9737260992463934 bad 0.04263976515440427 tail 0.009220224608705044 total 1.0256013477985653
```

## Independent exact actual path moment comparisons

```python
from fractions import Fraction as F
checks=0
for n in range(1,1001):
    p=F(n,2000)
    r=1-2*p*(1-p)
    assert 2*p*r<=1-r
    assert 4*p*p*r*(1+r)<=3*(1-r)**2
    x=F(n,1000)
    assert 4*x*(1+x)<=5*x*(1+x*x)
    checks+=3

moments=0
for m in list(range(1,33))+[47,48,49,63,64,65,95,96,97,127,128]:
    ms=[m>>i for i in range(m.bit_length())]; d=len(ms)
    for z in [F(1,10),F(1,2),F(3,4),F(9,10),F(1)]:
        weights=[]; probs=[]; ratios=[]
        for i,t in enumerate(ms):
            a=z.numerator**(1<<i); b=z.denominator**(1<<i)
            u=(a+b)**2; v=a*a+b*b
            weights.append([u**(t-l)*v**l for l in range(t+1)])
            probs.append(F(a,a+b)); ratios.append(F(v,u))
        C=[None]*d; D=[None]*d
        for i in reversed(range(d)):
            C[i]=[1 if i==d-1 else D[i+1][ms[i+1]-(ms[i]-l)//2]
                  for l in range(ms[i]+1)]
            vals=[w*c for w,c in zip(weights[i],C[i])]
            tail=[0]*(len(vals)+1)
            for l in reversed(range(len(vals))):tail[l]=tail[l+1]+vals[l]
            D[i]=tail
        for core in (False,True):
            f=[1]*(ms[0]+1)
            if core:f[-1]=0
            total=sum(a*b*c for a,b,c in zip(f,weights[0],C[0]))
            assert total>0
            for i in range(d):
                mass=[a*b*c for a,b,c in zip(f,weights[i],C[i])]
                assert sum(mass)==total
                p=probs[i]
                mean=p*F(sum(l*x for l,x in enumerate(mass)),total)
                second=p*p*F(sum(l*l*x for l,x in enumerate(mass)),total)
                bound=F(7,8)+(F(45,32)*z**(1<<(i-1))+F(1,2)*z**(1<<i) if i else 0)
                assert mean<=F(3,2)
                assert second<=F(9,4)**2
                assert second<=bound**2
                moments+=3
                if i+1<d:
                    nxt=[0]*(ms[i+1]+1)
                    for l,x in enumerate(f):
                        nxt[ms[i+1]-(ms[i]-l)//2]+=x*weights[i][l]
                    for l in range(1,len(nxt)):nxt[l]+=nxt[l-1]
                    f=nxt
print('scalar checks',checks,'actual tilted lag moment comparisons',moments)
```

Executed:

```text
scalar checks 3000 actual tilted lag moment comparisons 6270
```
