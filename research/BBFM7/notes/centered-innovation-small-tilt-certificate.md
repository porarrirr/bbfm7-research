# Exact interval certificate

Companion to `centered-innovation-small-tilt.md`. Extract the Python block and run `python3 certificate.py mix 0 160`, `python3 certificate.py mix 160 256`, and `python3 certificate.py single`. These combine the common computations of the two executed scripts. All pass criteria are exact rational inequalities; decimal display is diagnostic only. The calculations do not constitute Lean verification of the analytical theorem.

```python
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
Q=10**18

def hi(x):return F(-(-x.numerator*Q//x.denominator),Q)
def lo(x):return -hi(-x)
def sqrt_hi(x):return F(isqrt(x.numerator*Q*Q//x.denominator)+1,Q)
def sqrt_lo(x):return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def ex(t):
    k=0
    while t>1:t/=2;k+=1
    s=term=F(1)
    for j in range(1,24):term*=t/j;s+=term
    rem=term*t/24/(1-t/25)
    l,h=lo(1/(s+rem)),hi(1/s)
    for _ in range(k):l,h=lo(l*l),hi(h*h)
    return l,h

def p(y):return y/(1+y)
def v(x):return x*(1-x)
@lru_cache(None)
def I(d,r):
    a=sqrt_hi(F(22,7)/d)/2
    for i in range(1,r//2+1):a=hi(a*F(2*i-1,2)/d)
    return a

def E(x):return F(10,27)**min(100,int(x))
def tail(d,x,r):
    a=isqrt(x.numerator//x.denominator);b=a+1
    assert a>0
    v=1/(2*d*a)
    if r==2:v=F(b)/(2*d)+v/(2*d)
    return E(d*x)*v

def rows(a,b):
    R=[]
    for j in range(-12,7):
        l,h=a*F(2)**j,b*F(2)**j
        yl,yh=ex(h)[0],ex(l)[1]
        pl,ph=lo(p(yl)),hi(p(yh));p2l,p2h=lo(p(yl*yl)),hi(p(yh*yh))
        vl,vh=lo(v(pl)),hi(v(min(F(1,2),ph)))
        v2l,v2h=lo(v(p2l)),hi(v(min(F(1,2),p2h)))
        rr=1-2*vl
        m=hi(h*rr/(1-ph));c=hi(h*(1+rr)/(1-ph))
        B=hi(h*h*max(2*vh*(1-2*pl),8*v2h*(1-2*p2l)))
        C=hi(h**3*max(2*vh,16*v2h))
        R.append((j,l,h,pl,ph,vl,vh,v2l,v2h,m,c,B,C))
    return R

def calc(R,n,U,mix):
    vL=sum(lo(2*l*vl*(1-h/n)) for j,l,h,pl,ph,vl,vh,v2l,v2h,m,c,B,C in R if j>=-6)
    vU=sum(hi(2*h*vh) for j,l,h,pl,ph,vl,vh,v2l,v2h,m,c,B,C in R)+F(1,8192)+F(1,10**8)
    assert vL>=1 and vU<=F(3,2)
    ds=[F(329,1000) if mix else F(33,100),F(31,100),F(26,100),F(16,100),F(8,100)]
    xs=[F(1,4),F(1,2),F(1),F(2),F(4)]
    for d,x in zip(ds,xs):
        b=sum(lo(l*(1-h/n)*min(vl*max(0,1-(h*x/2)**2/6)**2,2*v2l*max(0,1-(h*x)**2/6)**2)) for j,l,h,pl,ph,vl,vh,v2l,v2h,m,c,B,C in R if j>=-6)-F(14,25)/n
        assert b>=d*vU,(float(d),float(b/vU))
    M=[];K=[]
    for j,l,h,pl,ph,vl,vh,v2l,v2h,m,c,B,C in R:
        mi=min(m,U*ph);ci=min(c,F(2,3)*(2*U+h)*ph)
        cap=int(U/l)
        if mix and 0<cap<=256 and vl>0:
            rr=1-2*vl;rnum=int(rr*Q)
            low=high=Q;s0=Q;s1l=s1h=s2h=0
            for k in range(1,cap+1):
                low=low*rnum//Q;high=(high*rnum+Q-1)//Q
                s0+=low;s1l+=k*low;s1h+=k*high;s2h+=k*k*high
            if s1l>0:
                mi=min(mi,hi(2*h*ph*F(s1h,s0)))
                ci=min(ci,hi(2*h*ph*F(s2h,s1l)))
        M.append(mi);K.append(ci)
    shift=F(7,2);total=shift**2;future=F(0)
    for mi,ci in reversed(list(zip(M,K))):
        total+=hi(max(0,ci+2*future-2*shift)*mi);future+=mi
    A=sqrt_hi(total)+sum(hi(h*ph) for j,l,h,pl,ph,vl,vh,v2l,v2h,m,c,B,C in R)+F(1,128)+F(1,1000)
    B=sum(row[-2] for row in R)+F(1,10**6);C=sum(row[-1] for row in R)+F(1,10**6)
    c4=hi((A*B/6+C/24)/(vL*vL*n));c6=hi(B*B/(72*vL**3*n))
    if mix:
        amin=lo((sum(lo(l*(1-h/n)*min(2*vl,4*v2l)) for j,l,h,pl,ph,vl,vh,v2l,v2h,m,c,B,C in R if j>=-6)-F(1,32768)/n)/vU)
        assert amin>F(3,5)
        D=F(1,10**5)
        for j,l,h,pl,ph,vl,vh,v2l,v2h,m,c,B,C in R:
            lag=U/l if pl==0 else min(U/l,F(3,2)/pl)
            D+=hi(h*h*max(0,4*v2h-2*vl)*lag)
        br=1-F(3,2)*D/(vL*n)-F(3,2)*A*A/(vL*n*amin**2*sqrt_lo(amin))
        assert br>0
    else:
        D=sum(hi((mi+h*ph)*h*(1-pl)) for mi,(j,l,h,pl,ph,vl,vh,v2l,v2h,m,c,B,C) in zip(M,R))+F(1,10**4)
        c2=hi((A*A+D)/(2*vL*n))
    errors=[]
    for r in (0,2):
        high=sum(tail(d,vL*n*x*x,r) for d,x in zip(ds[1:],xs[:-1]))
        high+=4*E(F(n,5))*(2 if r==0 else 16)+F(1,10**10)
        if mix:
            if r==0:errors.append(I(ds[0],0)+high)
            else:
                low=c4*I(ds[0],6)+c6*I(ds[0],8)
                high+=tail(amin/2,vL*n/16,2)+I(amin/2,4)/(12*vL*n)
                errors.append(F(6,5)*br-low-high)
        else:
            low=c2*I(ds[0],r+2)+c4*I(ds[0],r+4)+c6*I(ds[0],r+6)
            high+=tail(F(1,2),vL*n/16,r)
            if r==2:high+=F(1,n)
            errors.append(low+high)
    return errors

def run(mix,start=0,end=None):
    if mix:
        ns=[];n=224
        while n<512:
            U=min(512,n+max(1,n//64));ns.append((n,U));n=U
        num=256
    else:
        ns=[(2**r+2**r*i//16,2**r+2**r*(i+1)//16) for r in range(9,12) for i in range(16)]
        num=128
    if end is None:end=num
    assert 0<=start<end<=num
    mx=F(0);other=F(10) if mix else F(0);cnt=0
    for i in range(start,end):
        R=rows(F(num+i,2*num),F(num+i+1,2*num))
        for n,U in ns:
            a,b=calc(R,n,U,mix);cnt+=1
            if mix:
                assert a<3 and b>F(1,10),(i,n,float(a),float(b))
                other=min(other,b)
            else:
                assert a<F(19,100) and b<1,(i,n,float(a),float(b))
                other=max(other,b)
            mx=max(mx,a)
    print('PASS',cnt,float(mx),float(other),flush=True)

if __name__=='__main__':
    import sys
    assert sys.argv[1] in ('mix','single')
    run(sys.argv[1]=='mix',int(sys.argv[2]) if len(sys.argv)>2 else 0,
        int(sys.argv[3]) if len(sys.argv)>3 else None)
```

Executed separate-script results: mixture 15360 covered boxes, max density upper bound 1.5464175530496262, min second-difference lower bound 0.10564095118583741. Single Gaussian 6144 boxes, maximum density error 0.1866279730253764, maximum scaled second-difference error 0.9726838780849091. All assertions passed over the reported covered ranges.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
