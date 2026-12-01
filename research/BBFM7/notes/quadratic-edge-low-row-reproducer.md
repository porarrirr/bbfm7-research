# Reproduce the quadratic edge and low-row saddle bounds

Extract the Python code block below as a Python 3 file and run it.
All tests and every interval acceptance use fractions or integers.
The original local saddle runs used a floating-point heuristic to
order the finitely many cutoff choices only. This version searches
those choices in a fixed order; the set of accepted boxes is identical,
though the printed extrema can vary depending on the first successful
choice. Run with sufficient time/memory for exact rational arithmetic.

Executed local results (using the heuristic ordering):
- Edge 117 scalar budgets, minimum 0.0357322750132516 at k=11;
  exact source/core 147356 positions to m=8192, minimum
  normalized (k+1)*margin 0.9668412573847637 at (677,11).
- High tilt 3053 boxes, maximum errors 0.18810016982280864 and
  1.1399661955975178.
- Moderate tilt 448 boxes, min curvature lower 0.370201967141857,
  max density upper 1.7289125327675934.
Decimals are display only. The analytic proof is in the companion
note, not established solely by this computation.

```python
from fractions import Fraction as Q
from math import isqrt, factorial, comb, ceil
from functools import lru_cache
import sys

def edge():
    Y=Q(2,15)
    assert (1+Q(1,143))/(1-Q(12,8*169))<=Q(101,99)
    assert Q(677,676)*Q(101,198)**2/2<Y
    minmargin=(Q(1),0)
    for k in range(11,128):
        a=Q(1,8*k)
        mean=(1-Y)*(1-Q(1,k)-a)
        v=sum(Y**l*(Q(2,(k-2*l)*(k-2*l+1))+2*a/(k-2*l)+a*a+
                    Q(4*l*l,k*k))/Q(k-2*l,k)**2
              for l in range((k-1)//2+1))
        bd=Y**((k+1)//2)/(1-Y)
        margin=1-(k*v+(k+1)*bd)/mean**2
        assert margin>=Q(1,32),(k,margin)
        if k>=12: assert margin>=Q(1,4),(k,margin)
        minmargin=min(minmargin,(margin,k))
    assert 35/(1-Y)+16*Y*(1+Y)/(1-Y)**3<45
    b=32
    assert 3*(4*(b+1))**4*Y**(b+1)/(1-Y)<=1
    assert Y*Q(b+2,b+1)**4<1
    assert (1-Y)*(1-Q(9,8*128))>=Q(5,6)
    assert Q(48,128)*Q(36,25)<Q(3,4)
    print('edge scalar PASS',117,float(minmargin[0]),minmargin[1],flush=True)

def scan(end=8192):
    K=max(15,isqrt(end//4)+2)
    P=[[1]+[0]*K]
    T=[1]+[0]*K
    count=0; minmargin=(Q(100),None)
    def jump(a,L):
        b=[0]*(K+1)
        for k in range(K+1):
            b[k]=a[k]+(b[k-2] if k>=2 else 0)-(a[k-2*L] if k>=2*L else 0)
        return b
    for m in range(1,end+1):
        L=2*(m&-m)
        a=jump(P[-1],L);T=jump(T,L); q=P[m//2]
        cs=[comb(2*m,i) if i<=2*m else 0 for i in range(K+1)]
        f=[a[k]+sum(q[l]*cs[k-2*l] for l in range(k//2+1)) for k in range(K+1)]
        P.append(f)
        C=[]
        for k in range(K+1):
            C.append(f[k]-T[k]-(2*C[k-1] if k else 0)-(C[k-2] if k>=2 else 0))
        assert min(C)>=0
        for k in range(11,min(K-1,isqrt((m-1)//4)-2)+1):
            assert C[k]>0
            d=C[k]**2-C[k-1]*C[k+1]
            scale=4 if k>=12 else 32
            assert scale*(k+1)*d>=C[k]**2,(m,k)
            norm=Q((k+1)*d,C[k]**2)
            if norm<minmargin[0]:minmargin=(norm,(m,k))
            count+=1
    print('actual source/core exact PASS',count,float(minmargin[0]),minmargin[1],flush=True)

S=10**30
M=8192
def down(x):
    x=Q(x);return Q(x.numerator*S//x.denominator,S)
def up(x):return -down(-x)
def sqlo(x):
    x=Q(x);return Q(isqrt(x.numerator*S*S//x.denominator),S)
def squp(x):return sqlo(x)+Q(1,S)
@lru_cache(maxsize=100000)
def ex(x):
    x=Q(x);assert x>=0
    if x>=64:return up(Q(10,27)**min(100,int(x)))
    k=0
    while x>1:x/=2;k+=1
    v=t=Q(1)
    for i in range(1,25):t=t*x/i;v+=t
    v=up(1/v)
    for _ in range(k):v=up(v*v)
    return v
def I(d,r):
    assert d>0
    v=squp(Q(22,7)/(4*d))
    for j in range(2,r+1,2):v=up(v*(j-1)/(2*d))
    return v
def TG(d,a,r):
    assert d>0 and a>0
    return up(ex(d*a*a)*sum(comb(r,j)*factorial(j)*a**(r-j)/
                            (2*d*a)**(j+1) for j in range(r+1)))

def highbounds(n,u,zl,zh):
    rows=[]
    for w in [1,2,4,8,16,32]:
        x=zl**w;y=zh**w
        pl=down(x/(1+x));ph=up(y/(1+y))
        ql=down(x*x/(1+x*x));qh=up(y*y/(1+y*y))
        vl=down(pl*(1-pl));vh=up(ph*(1-ph))
        v2l=down(ql*(1-ql));v2h=up(qh*(1-qh))
        Vlo=down(zl**(w-1)/(1+y)**2);Vhi=up(zh**(w-1)/(1+x)**2)
        Wlo=down(zl**(2*w-1)/(1+y*y)**2);Whi=up(zh**(2*w-1)/(1+x*x)**2)
        rows.append((w,pl,ph,ql,qh,vl,vh,v2l,v2h,Vlo,Vhi,Wlo,Whi))
    vlo=down(sum(2*r[0]*r[9]*(1-Q(r[0],M)) for r in rows))
    vhi=up(sum(2*r[0]*r[10] for r in rows)+Q(1,10**12))
    D=1+2*rows[0][2];DV=2*rows[0][6];B3=B4=Q(0)
    L1=Q(1,2);L2=Q(7,8)
    for i,(w,pl,ph,ql,qh,vl,vh,v2l,v2h,Vlo,Vhi,Wlo,Whi) in enumerate(rows):
        if i:
            x=zh**(w//2);rho=up(x*(1+x)/(2*(1+x*x)))
            cap=up(u*zh**(w-1)/w)
            L1=min(up(Q(1,2)+ph/2+rho*L1),cap)
            L2=min(up(Q(7,8)+ph/2+rho*L2),cap)
            rat=down(zl**w*(1+zl**w)/(1+zl**(2*w)))
            D+=up(2*w*(1-rat)*L2)
        rrlo=down(zl**w*(1+zl**w)/(1+zh**(2*w))**2)
        rrhi=up(zh**w*(1+zh**w)/(1+zl**(2*w))**2)
        DV+=up(w*w*max(abs(2*(1-pl)-4*rrlo),abs(2*(1-ph)-4*rrhi))*L1)
        B3+=up(w*w*max(2*Vhi*(1-2*vl),8*Whi*(1-2*v2l)))
        B4+=up(w**3*max(2*Vhi,16*Whi))
    pad=Q(1,10**12)
    return vlo,vhi,D+pad,DV+pad,B3+pad,B4+pad,rows

def highcheck(b,n,u,zhi,f,a):
    vlo,vhi,D,DV,B3,B4,rows=b
    v0=rows[0][9]
    good=2*(1-f-Q(2,M))*v0*(1-a*a/24)**2
    for w,_,_,_,_,_,_,_,_,Vlo,_,Wlo,_ in rows[1:]:
        if w*a<=2:
            good+=w*max(0,1-Q(3*w,M))*min(
                2*Vlo*(1-(w*a/2)**2/6)**2,4*Wlo*(1-(w*a)**2/6)**2)
    d=down(good/(2*vhi))
    dh=down(Q(1,5)*2*(1-f-Q(1,M))*v0/vhi)
    d1=down(Q(1,5)*(1-Q(2,M))*v0/vhi)
    d2=down(Q(1,5)*(Q(1,2)-Q(2,M))*v0/vhi)
    e1=ex(2*f*n/(1+zhi)**2);e2=ex(n/(1+zhi)**2)
    e3=ex(Q(3,2)*n/(1+zhi)**2)
    sm=Q(22,7)*squp(vhi*u);s0=a*sqlo(vlo*n)
    c2=up((D*D+DV)/(2*vlo*n))
    c4=up((D*B3/6+B4/24)/(vlo*vlo*n))
    c6=up(B3*B3/(72*vlo**3*n))
    ret=[]
    for r in [0,2]:
        err=(c2*I(d,r+2)+c4*I(d,r+4)+c6*I(d,r+6)+
             e1*(I(d1,r)+2)+e2*I(d2,r)+e3*sm**(r+1)/(r+1)+
             TG(dh,s0,r)+TG(Q(1,2),s0,r)+(0 if r==0 else Q(1,2)/(vlo*n)))
        ret.append(up(err))
    return ret

def high():
    assert 2*64**3*Q(1,3)**63*max(16,4*65538)<Q(1,10**12)
    fs=[Q(1,6),Q(1,8),Q(1,5),Q(1,12),Q(1,4),Q(1,3)]
    aas=[Q(1),Q(3,4),Q(5,4),Q(3,2)]
    L=15;cnt=0;max0=max2=Q(0)
    while L<65538:
        U=min(65538,L+max(1,L//16));Z=min(Q(1,3),Q(U,M))
        nc=max(1,ceil(128*Z))
        for j in range(nc):
            zl=Z*j/nc;zh=Z*(j+1)/nc;n=max(L,zl*M)
            b=highbounds(n,U,zl,zh)
            for f,a in ((f,a) for f in fs for a in aas):
                e=highcheck(b,n,U,zh,f,a)
                if e[0]<Q(21,100) and e[1]<Q(23,20):break
            else:raise AssertionError((L,U,zl,zh,e))
            max0=max(max0,e[0]);max2=max(max2,e[1]);cnt+=1
        L=U
    assert cnt==3053
    print('HIGH PASS',cnt,float(max0),float(max2),flush=True)

@lru_cache(maxsize=4096)
def rows(zl,zu):
    out=[]
    for w in [1,2,4,8,16,32,64,128,256]:
        x=zl**w;y=zu**w
        pl=down(x/(1+x));pu=up(y/(1+y))
        p2l=down(x*x/(1+x*x));p2u=up(y*y/(1+y*y))
        vl=down(pl*(1-pl));vu=min(Q(1,4),up(pu*(1-pu)))
        v2l=down(p2l*(1-p2l));v2u=min(Q(1,4),up(p2u*(1-p2u)))
        ac=up(2*w*min(pu-p2l,y*(1-x)/((1+x)*(1+x*x))))
        out.append((w,pl,pu,p2l,p2u,vl,vu,v2l,v2u,ac,min(Q(1),up(1-2*vl))))
    return out

@lru_cache(maxsize=100000)
def geom(r,K):
    if r==1:return Q(K),Q(K),Q(0)
    if K>=4096 and r<=Q(99,100):
        return down(r/(1-r)),up(r/(1-r)),up(r/(1-r)**2)
    a=b=Q(1);l=h=r;k=K
    while k:
        if k&1:a,b=down(a*l),min(Q(1),up(b*h))
        k//=2
        if k:l,h=down(l*l),min(Q(1),up(h*h))
    ml=max(Q(0),down(r*(1-b)/(1-r)))
    mh=min(Q(K),up(r*(1-a)/(1-r)))
    e2=min(Q(K*K),up(r*((1+r)-((2*K+1)-(2*K-1)*r)*a)/(1-r)**2))
    return ml,mh,up(max(Q(0),e2-ml*ml))

def modbounds(m,u,zl,zu):
    rs=rows(zl,zu)
    pad=Q(1,10**12)
    vl=down(sum(2*w*v*(1-Q(w,m)) for w,_,_,_,_,v,_,_,_,_,_ in rs))
    vu=up(sum(2*w*v for w,_,_,_,_,_,v,_,_,_,_ in rs)+pad)
    amin=down((sum(w*min(2*v,4*v2)*(1-Q(w,m))
                    for w,_,_,_,_,v,_,v2,_,_,_ in rs)-Q(1,2*m))/vu)
    D=B3=B4=pad
    for w,pl,pu,p2l,p2u,v1,v2,v3,v4,ac,r in rs:
        cap=Q(u,w) if pl==0 else min(Q(3,2)/pl,Q(u,w))
        D+=up(w*w*max(0,4*v4-2*v1)*cap)
        B3+=up(w*w*max(2*v2*(1-2*v2),8*v4*(1-2*v4)))
        B4+=up(w**3*max(2*v2,16*v4))
    sl=4/(1-zl);su=4/(1-zu)
    As=[]
    for cut in range(len(rs)):
        base=up(2*rs[0][2]+pad+sum(r[-2]*Q(u,r[0]) for r in rs[cut+1:])+
                sum(r[-2] for r in rs[:cut+1]))
        ml=mh=base;var=Q(0)
        for j,r in enumerate(rs[:cut+1]):
            c=sum(t[-2]/2**k for k,t in enumerate(rs[j:cut+1]))
            a,b,v=geom(r[-1],u//r[0])
            ml+=down(c*a);mh+=up(c*b);var+=up(c*c*v)
        As.append(squp(var+max((ml-sl)**2,(ml-su)**2,(mh-sl)**2,(mh-su)**2)+su*su))
    A=min(As)
    assert vl>0 and amin>0
    return rs,vl,vu,amin,D,B3,B4,A

def modcheck(b,m,u,a):
    rs,vl,vu,amin,D,B3,B4,A=b
    def damp(t,omit):
        return down(sum(w*max(0,1-Q((1+omit)*w,m))*min(
            2*v*(1-(t*w/2)**2/6)**2,4*v2*(1-(t*w)**2/6)**2)/2
            for w,_,_,_,_,v,_,v2,_,_,_ in rs if t*w<=2)/vu)
    d=damp(a,4)
    if d<=0:return Q(-1),Q(100)
    av=1+D/(vl*m)
    base=1/(av*squp(av))-Q(3,2)*A*A/(vl*m*amin*amin*sqlo(amin))
    if base<=0:return Q(-1),Q(100)
    gauss=Q(6,5)*base
    err4=up((A*B3/6+B4/24)/(vl*vl*m))
    err6=up(B3*B3/(72*vl**3*m))
    err=err4*I(d,6)+err6*I(d,8)
    tail=[Q(0),Q(0)];x=a
    while x<1:
        y=min(2*x,Q(1));dhi=damp(y,2)
        assert dhi>0
        for j,r in enumerate([0,2]):tail[j]+=TG(dhi,x*sqlo(vl*m),r)
        x=y
    v0=rs[0][5];p=ex(2*(m-2)*v0*Q(23,48)**2)+ex(m*v0)
    for j,r in enumerate([0,2]):
        tail[j]+=up(p*(Q(22,7)*squp(vu*u))**(r+1)/(r+1))
    ref=TG(amin/2,a*sqlo(vl*m),2)+I(amin/2,4)/(12*vl*m)
    return down(gauss-err-tail[1]-ref),up(I(d,0)+tail[0])

def moderate():
    assert max(16*2*512**3,4*2**20*2*512)*Q(8,9)**512<Q(1,10**12)
    m=8192;cnt=0;worst=Q(10);maxb=Q(0)
    aa=[Q(1,8),Q(1,16),Q(1,32),Q(1,64),Q(1,4),Q(1,2)]
    while m<2**20:
        u=min(2**20,2*m)
        for j in range(64):
            zl=Q(1,3)+Q(5*j,9*64);zu=Q(1,3)+Q(5*(j+1),9*64)
            b=modbounds(m,u,zl,zu)
            for a in aa:
                L,U=modcheck(b,m,u,a)
                if L>Q(1,10) and U<=3:break
            else:raise AssertionError((m,u,j,L,U))
            cnt+=1;worst=min(worst,L);maxb=max(maxb,U)
        m=u
    assert cnt==448
    print('MODERATE PASS',cnt,float(worst),float(maxb),flush=True)

if __name__=='__main__':
    modes=sys.argv[1:] or ['edge','high','moderate']
    for mode in modes:
        if mode=='edge':edge();scan()
        elif mode=='high':high()
        elif mode=='moderate':moderate()
        else:raise ValueError(mode)
```

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
