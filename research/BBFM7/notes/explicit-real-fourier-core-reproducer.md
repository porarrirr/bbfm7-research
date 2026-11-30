# Exact scalar and coefficient diagnostics for explicit real Fourier margin

Extract the following fenced Python 3 blocks to temporary files. All assertions
use exact rational or integer arithmetic; displayed decimal ratios are only
for convenience. These are diagnostic checks of the mathematical proof in
explicit-real-fourier-core-margin.md, not Lean kernel certificates.

## Scalar Fourier error budgets (executed)

```python
from fractions import Fraction as F
from math import factorial
N=2**21
B=F(1)+F(3,4)*21
Bp=F(1)+F(3,8)*21
E=lambda n:F(10,27)**n

def I(a,b,j):
    v=F(b)
    for i in range(1,j//2+1):v*=F(a,2)*(2*i-1)
    return v

for r in (0,2):
    high1=4*E(21)*factorial(r)*3**(r+1)
    high2=E(51)*I(640,23,r)+3*(9*2**11)**(r+1)*E(100)
    ref=E(100)*I(4,2,r)
    mult=F(8,N) if r==2 else F(0)
    out=[]
    for a,b,C,D,E6,Q,bb,bbtail,aa in [
        (3,F(8,5),272,12,25,B,40*E(16),I(512,21,r),high1),
        (3,F(8,5),130,6,9,B,60*E(15),I(160,12,r),high2),
        (4,F(9,5),130,6,9,Bp,20*E(100),(2**11)**(r+1),high2)
    ]:
        good=(C*Q**2*I(a,b,r+2)+D*I(a,b,r+4)+E6*I(a,b,r+6))/N
        bad=bb*bbtail
        total=good+bad+aa+ref+mult
        out.append(total)
        print(r,'good',float(good),'bad',float(bad),'total',float(total))
    print('max',float(max(out)))
    assert max(out)<(F(1,10) if r==0 else F(9,20))
```

Executed maxima: r=0, 0.0884660089959471; r=2, 0.43056478389475233.

## Actual weighted lag moments and core edge

```python
from fractions import Fraction as F
from math import comb
cnt=[0,0,0]
for m in (8,12,16,31,32,33,63,64,65,127,128):
 for z in (F(1,5),F(1,2),F(3,4),F(9,10)):
  mi=[m>>i for i in range(m.bit_length())];I=len(mi);W=[];rat=[]
  for i,t in enumerate(mi):
   A=z.numerator**(1<<i);B=z.denominator**(1<<i);u=(A+B)**2;v=A*A+B*B
   W.append([u**(t-l)*v**l for l in range(t+1)]);rat.append((A,B))
  C=[None]*I;D=[None]*I
  for i in reversed(range(I)):
   C[i]=[1 if i+1==I else D[i+1][mi[i+1]-(mi[i]-l)//2] for l in range(mi[i]+1)]
   assert all(a>=b for a,b in zip(C[i],C[i][1:]))
   row=[w*c for w,c in zip(W[i],C[i])];suffix=[0]*(len(row)+1)
   for l in reversed(range(len(row))):suffix[l]=suffix[l+1]+row[l]
   D[i]=suffix
   A,B=rat[i]
   for L in range(len(row)):
    den=sum(row[L:]);num1=sum((l-L)*row[l] for l in range(L,len(row)));num2=sum((l-L)**2*row[l] for l in range(L,len(row)))
    assert 2*A*num1<=(A+B)*den and A*A*num2<=(A+B)**2*den
    cnt[0]+=1
  for core in (False,True):
   f=[1]*(mi[0]+1)
   if core:f[-1]=0
   S=sum(a*b*c for a,b,c in zip(f,W[0],C[0]));assert S>0
   for i in range(I):
    mass=[a*b*c for a,b,c in zip(f,W[i],C[i])];assert sum(mass)==S
    A,B=rat[i]
    assert 2*A*sum(l*x for l,x in enumerate(mass))<=3*(A+B)*S
    assert 4*A*A*sum(l*l*x for l,x in enumerate(mass))<=25*(A+B)**2*S
    cnt[1]+=1
    if i+1<I:
     nxt=[0]*(mi[i+1]+1)
     for l,x in enumerate(f):nxt[mi[i+1]-(mi[i]-l)//2]+=x*W[i][l]
     for l in range(1,len(nxt)):nxt[l]+=nxt[l-1]
     f=nxt
K=14
P=[[1]+[0]*(K+1)];C=[0]*(K+2)
for m in range(1,4097):
 L=2*(m&-m);h=m//2
 def geo(a):return [sum(a[k-2*j] for j in range(min(L-1,k//2)+1)) for k in range(K+2)]
 def smooth(n):return [sum(comb(n,k-2*j)*P[h][j] for j in range(k//2+1) if k-2*j<=n) for k in range(K+2)]
 a=geo(P[-1]);b=smooth(2*m);P.append([x+y for x,y in zip(a,b)])
 a=geo(C);b=smooth(2*m-2);C=[x+y for x,y in zip(a,b)]
 for k in range(1,K+1):
  if m-1>=32*(k+2)**3:
   a,b,c=C[k-1:k+2];assert 2*(k+2)*(b*b-a*c)>=b*b>0
   cnt[2]+=1
print(cnt)
assert cnt==[4776,520,5376]
```

Executed output: [4776, 520, 5376].

## Independent audit of the disputed literal mixed-slope witness

```python
from math import comb
m0,k=2458,14
P=[[1]+[0]*(k+1)]
for m in range(1,m0+1):
 L=2*(m&-m)
 a=[sum(P[-1][r-2*j] for j in range(min(L-1,r//2)+1)) for r in range(k+2)]
 b=[sum(comb(2*m,r-2*j)*P[m//2][j] for j in range(r//2+1) if r-2*j<=2*m) for r in range(k+2)]
 P.append([x+y for x,y in zip(a,b)])
x,y,z=a[k-1:k+2];u,v,w=b[k-1:k+2]
L=2*(x*v-u*y)*(w*y-z*v);R=y*y*(v*v-u*w)
assert L>0 and R>0 and 18*L<R<19*L
print(L/R)
print(a[k-1:k+2],b[k-1:k+2])
```

Executed ratio 0.05508344952559519. These are the same exact triples
independently reported in #135.
