# Exact diagnostic: quadratic edge and corrected TotalCap scan

Run the following with Python 3 (standard library only). The rational budget
checks and sampled coefficient tests are diagnostics, not a Lean proof.

```python
from fractions import Fraction as Q
from math import comb
Y=Q(1,16)
small=[]
for k in range(1,26):
    K=k+2
    H=Q(0)
    for l in range(1,(k+1)//2+1):
        t=k-2*l; B=Q(2)
        if t>=1:
            B=min(B,Q(17,16)**2*(Q((2*l+1)**2,t*t)+Q(6*(k+1)**2,t*t*(t+1)**2)))
        H+=Y**l*B/(2 if l==1 else 1)
    small.append(1-Q(1,16)-K*H)
    assert small[-1]>=Q(1,4)
C=Q(17,16)**2*(4*Y*(9-2*Y+Y*Y)/(1-Y)**3+96*Y/(1-Y))
assert C<11
assert Q(3*7**2,16**2)<1
assert 26*26>=24*28 and 2*26>=24
assert Q(15,16)/4>=Q(1,5)
print('quadratic scalar budget:',len(small),'k values; min residual*K=',min(small),'series constant=',C)
Kmax=24
def mul(a,b,stride=1):
    c=[0]*(Kmax+2)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if i+j*stride>=len(c):break
            c[i+j*stride]+=x*y
    return c
def jump(a,L):
    r=[0]*len(a)
    for k in range(len(r)):
        r[k]=a[k]+(r[k-2] if k>=2 else 0)-(a[k-2*L] if k>=2*L else 0)
    return r
def add(a,b):return [x+y for x,y in zip(a,b)]
P=[[1]+[0]*(Kmax+1)];C=[0]*(Kmax+2);checks=0
for m in range(1,8193):
    L=2*(m&-m)
    mask=lambda n:[comb(n,j) for j in range(min(n,Kmax+1)+1)]
    C=add(jump(C,L),mul(mask(2*m-2),P[m//2],2))
    P.append(add(jump(P[-1],L),mul(mask(2*m),P[m//2],2)))
    if m in (256,512,1024,2048,4096,8192):
        for k in range(1,Kmax+1):
            if m<8*(k+2)**2:continue
            a,b,c=C[k-1:k+2]
            assert b>0 and 6*(k+2)*(b*b-a*c)>=b*b,(m,k)
            checks+=1
print('source core exact checks',checks)
```

Observed output:
```
quadratic scalar budget: 25 k values; min residual*K= 905/2048 series constant= 2217497/216000
source core exact checks 76
```

## Corrected diagnostic for the recurrence cap

The earlier diagnostic in the #86 terminal-reduction note must not multiply
the odd input by (1+X): the protected numB_even_part gives
numB(2j+1)=numB(2j). Here the exact scan uses P[m//2] for both parities.
For the packed multiplication, the coefficient digit capacity exceeds
2^(6m), an upper bound on the coefficient sum by the partition count
bound b(2m)<=2^(2m) and at most 4m binomial factors per summand.
No wraparound or truncation occurs.

```python
from math import comb
def pack(a,w,stride=1):
    return int.from_bytes(b''.join(x.to_bytes(w,'little')+b'\0'*(w*(stride-1)) for x in a),'little')
def mul_dilate(a,n,w):
    z=pack(a,w,2)*pack([comb(n,k) for k in range(n+1)],w)
    b=z.to_bytes(w*(2*len(a)+n-1),'little')
    return [int.from_bytes(b[i:i+w],'little') for i in range(0,len(b),w)]
def jump(a,L):
    r=[0]*(len(a)+2*(L-1))
    for k in range(len(r)):
        r[k]=(a[k] if k<len(a) else 0)+(r[k-2] if k>=2 else 0)-(a[k-2*L] if 0<=k-2*L<len(a) else 0)
    return r
def add(a,b):
    r=a[:]+[0]*max(0,len(b)-len(a))
    for k,x in enumerate(b):r[k]+=x
    return r
P=[[1]]; C=[0]; errs=[0,0,0]; total=0
for m in range(1,193):
    L=2*(m&-m);w=(6*m+63)//8
    A=jump(C,L); B=mul_dilate(P[m//2],2*m-2,w); S=mul_dilate(P[m//2],2*m,w)
    C=add(A,B)
    while len(C)>1 and C[-1]==0:C.pop()
    P.append(add(jump(P[-1],L),S))
    assert len(C)+2==len(P[-1]) and C==C[::-1] and P[-1]==P[-1][::-1]
    if m<5:continue
    for k in range(1,(len(C)-1)//2+1):
        a,b,c=A[k-1:k+2];d,e,f=B[k-1:k+2]
        vals=[a*(b+e)**2-(a+d)*(b*b+a*f),b*b-a*c,C[k]**2-C[k-1]*C[k+1]]
        for i,x in enumerate(vals):
            if x<0:
                errs[i]+=1
                if errs[i]<=4:print('FAIL',i,m,k,x,flush=True)
        total+=1
    if m%32==0:print(m,total,errs,flush=True)
print(total,errs)
```

Observed 126286 triples, violation counts [0,3,0]. The geometric-summand
LC failures are at (m,k)=(5,11),(8,29),(8,31). The deficits are -15888,
-3013731563,-4217705073. This neither refutes the original conjecture
nor establishes the cap outside the scanned range. It rules out treating
geometric-summand LC as automatic at these small indices. The exact
quadratic edge argument does not need TotalCap or geometric-summand LC.
