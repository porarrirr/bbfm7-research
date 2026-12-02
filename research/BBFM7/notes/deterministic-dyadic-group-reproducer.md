# Exact interval reproducer

Run the following Python 3 code, with no non-standard dependencies. All certificate arithmetic is rational; float conversion only displays bounds. This is not a Lean certificate.

```python
from fractions import Fraction as F
from math import factorial
Q=10**24

def lo(x): return F(x.numerator*Q//x.denominator,Q)
def hi(x): return -lo(-x)
def ex(t):
    # exp(-t), rational enclosure via positive Taylor and repeated squaring
    k=0
    while t>1: t/=2; k+=1
    s=term=F(1)
    for j in range(1,25): term*=t/j; s+=term
    rem=term*t/25/(1-t/26)
    l,h=lo(1/(s+rem)),hi(1/s)
    for _ in range(k): l,h=lo(l*l),hi(h*h)
    return l,h

def p(y): return y/(1+y)
def v(p): return p*(1-p)
def ratio(y): return y*(1+y)/(1+y*y)
def I(a,r):
    # I_a(0) < sqrt(22*a/7)/2; these rational bounds suffice
    b={3:F(8,5),4:F(9,5),10:F(3),24:F(5)}[a]
    for i in range(1,r//2+1): b*=F(a*(2*i-1),2)
    return b

def tail(N,r):
    # e > 27/10; floor exponent weakens upper bound
    def E(x): return F(10,27)**int(x)
    return (2*(80*E(F(N,154))+140*E(F(N,342)))*I(4,r)
            + E(F(N,640))*I(10,r)+E(F(N,384))*I(24,r)
            + E(F(N,128))*factorial(r)*2**(r+1)
            + 2*E(F(N,96))*factorial(r)*12**(r+1)
            + E(F(N,256))*I(4,r)+(F(1,N) if r==2 else 0))

def cell(a,b):
    rows=[]
    for j in range(-12,7):
        tl,tu=a*F(2)**j,b*F(2)**j
        yl,yh=ex(tu)[0],ex(tl)[1]
        pl,ph=lo(p(yl)),hi(p(yh))
        p2l,p2h=lo(p(yl*yl)),hi(p(yh*yh))
        vl,vh=lo(v(pl)),hi(v(min(F(1,2),ph)))
        v2l,v2h=lo(v(p2l)),hi(v(min(F(1,2),p2h)))
        rho= min(F(1,2),hi(ratio(ex(tl/2)[1])/2))
        diff=hi(2*tu*(1-ratio(yl)))
        ratl=lo(yl*(1+yl)/(1+yh*yh)**2)
        rath=hi(yh*(1+yh)/(1+yl*yl)**2)
        vardiff=hi(2*tu*tu*max(1-pl-2*ratl,2*rath-1+ph))
        b3=hi(tu**2*max(2*ph,8*p2h))
        b4=hi(tu**3*max(2*ph,16*p2h))
        beta= F(1) if j<=0 else F(1,8) if j==1 else F(1,2)
        det=min(2*vl,4*v2l)
        good=min(2*vl,(1-beta)*2*vl+beta*4*v2l)
        rows.append((j,tl,tu,ph,rho,diff,vardiff,b3,b4,vl,vh,det,good))
    return rows

N0=4096
# The N intervals cover [4096, 2^21] inclusively.
Ns=[(2**r+2**r*i//8,2**r+2**r*(i+1)//8) for r in range(12,21) for i in range(8)]
T={N: (tail(N,0),tail(N,2)) for N,_ in Ns}
maxerr=[F(0),F(0)]; minrat=[F(1)]*3; vmin=F(10); vmax=F(0)
for i in range(256):
    rows=cell(F(256+i,512),F(257+i,512))
    vu=sum(hi(2*tu*vh) for j,tl,tu,ph,rho,diff,vd,b3,b4,vl,vh,det,good in rows)+F(1,8192)+F(1,10**8)
    vl=sum(lo(2*tl*v*(1-tu/N0)) for j,tl,tu,ph,rho,diff,vd,b3,b4,v,vh,det,good in rows if j>=-2)
    vmin=min(vmin,vl); vmax=max(vmax,vu)
    assert 1<=vl<=vu<=F(3,2)
    for d,cut in [(11,2),(12,2),(11,0)]:
        x=sum(lo(r[1]*r[d]*(1-r[2]/N0)) for r in rows if -2<=r[0]<=cut)-F(4,N0)
        aidx=0 if d==11 and cut==2 else 1 if d==12 else 2
        minrat[aidx]=min(minrat[aidx],x/vu)
    b3=sum(r[7] for r in rows)+F(1,10**6)
    b4=sum(r[8] for r in rows)+F(1,10**6)
    for N,U in Ns:
        A=F(1,8)+F(5,4096)+F(1,10**8)
        D=F(1,128)+F(1,10**5)
        norm,mean=F(5,2),F(3,2)
        for j,tl,tu,ph,rho,diff,vd,*_ in rows:
            cap=U*ph/tl
            norm=min(F(5,2),hi(rho*norm+ph/2+1),cap)
            mean=min(F(3,2),hi(rho*mean+ph/2+F(1,2)),cap)
            A+=hi(diff*norm); D+=hi(vd*mean)
        c2=hi((A*A+D)/(2*vl*N))
        c4=hi((A*b3+b4)/(6*vl**2*N))
        c6=hi(b3*b3/(72*vl**3*N))
        for h,r in enumerate((0,2)):
            error=c2*I(3,r+2)+c4*I(3,r+4)+c6*I(3,r+6)+T[N][h]
            maxerr[h]=max(maxerr[h],error)
    if i%32==0: print(i, list(map(float,maxerr)), list(map(float,minrat)),flush=True)
print('V=',float(vmin),float(vmax),'ratios=',list(map(float,minrat)),'errors=',list(map(float,maxerr)))
assert minrat[0]>=F(72,125)
assert minrat[0]>=F(5,9)
assert minrat[1]>=F(20,27)
assert minrat[2]>=F(6,25)
assert maxerr[0]<F(11,50) and maxerr[1]<F(21,20)
print('PASS: 256 u cells x',len(Ns),'N cells; all rational bounds')
```
