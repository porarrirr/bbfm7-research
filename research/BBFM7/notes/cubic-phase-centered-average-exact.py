from fractions import Fraction as F
from math import isqrt, factorial, comb
from functools import lru_cache
import sys,time
Q=10**24

def lo(x):
    x=F(x);return F(x.numerator*Q//x.denominator,Q)
def hi(x):return -lo(-x)
def sqrtlo(x):
    x=F(x);return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def sqrthi(x):return sqrtlo(x)+F(1,Q)
@lru_cache(maxsize=80000)
def ex(x):
    x=F(x);assert x>=0
    # For a tiny tail, a coarser safe upper enclosure suffices.
    if x>=128:return F(0),F(1,Q)
    k=0
    while x>1:x/=2;k+=1
    s=term=F(1)
    for j in range(1,25):term*=x/j;s+=term
    rem=term*x/25/(1-x/26)
    a,b=lo(1/(s+rem)),hi(1/s)
    for _ in range(k):a,b=lo(a*a),hi(b*b)
    return a,b

def powbox(r,k):
    a=b=F(1);l=h=r
    while k:
        if k&1:a,b=lo(a*l),hi(b*h)
        k//=2
        if k:l,h=lo(l*l),hi(h*h)
    return a,b

@lru_cache(maxsize=80000)
def geom(r,K):
    assert 0<=r<1 and K>=0
    if K>=4096:return lo(r/(1-r)),hi(r/(1-r)),hi(r/(1-r)**2)
    l,h=powbox(r,K)
    ml=lo(r*(1-h)/(1-r));mh=hi(r*(1-l)/(1-r))
    e2=hi(r*((1+r)-((2*K+1)-(2*K-1)*r)*l)/(1-r)**2)
    return ml,mh,hi(max(0,e2-ml*ml))

def I(d,r):
    assert d>0 and r%2==0
    b=hi(F(9,10)/sqrtlo(d)) # sqrt(pi)/2<9/10
    for j in range(1,r//2+1):b=hi(b*(2*j-1)/(2*d))
    return b

def tailgauss(d,a,r):
    assert d>0 and a>0
    return hi(ex(d*a*a)[1]*sum(F(comb(r,j)*factorial(j))*a**(r-j)/(2*d*a)**(j+1) for j in range(r+1)))
def tailexp(d,a,r):
    assert d>0 and a>0
    return hi(ex(d*a)[1]*sum(F(comb(r,j)*factorial(j))*a**(r-j)/d**(j+1) for j in range(r+1)))

@lru_cache(maxsize=256)
def rows(a,b):
    ans=[]
    for j in range(-12,7):
        tl,tu=a*F(2)**j,b*F(2)**j
        yl,yh=ex(tu)[0],ex(tl)[1]
        pl,ph=lo(yl/(1+yl)),min(F(1,2),hi(yh/(1+yh)))
        p2l,p2h=lo(yl*yl/(1+yl*yl)),min(F(1,2),hi(yh*yh/(1+yh*yh)))
        vl,vh=lo(pl*(1-pl)),min(F(1,4),hi(ph*(1-ph)))
        v2l,v2h=lo(p2l*(1-p2l)),min(F(1,4),hi(p2h*(1-p2h)))
        ac=min(tu,hi(2*tu*min(ph-p2l,yh*(1-yl)/((1+yl)*(1+yl*yl)),tu/4)))
        assert ac>=0
        r=hi(1-2*vl)
        j3u=hi(tu**2*max(2*vh*(1-2*pl),8*v2h*(1-2*p2l)))
        j3l=lo(tl**2*min(2*vl*(1-2*ph),8*v2l*(1-2*p2h)))
        b4=hi(tu**3*max(2*vh,16*v2h))
        vd=hi(tu**2*max(0,4*v2h-2*vl))
        ans.append(dict(j=j,tl=tl,tu=tu,pl=pl,ph=ph,vl=vl,vh=vh,v2l=v2l,v2h=v2h,ac=ac,r=r,j3u=j3u,j3l=j3l,b4=b4,vd=vd))
    return ans

def damp(rs,N,B):
    ans=F(0)
    for r in rs:
        j,t,u,v,v2=r['j'],r['tl'],r['tu'],r['vl'],r['v2l']
        if j < -5 or B*u>2 or u>N:continue
        g=min(2*v*(1-(B*u/2)**2/6)**2,4*v2*(1-(B*u)**2/6)**2)
        ans+=lo(t*g*(1-u/N)/2)
    return ans-F(1,N) # deletion of <=2 bits, no further omissions

@lru_cache(maxsize=80000)
def geomtrunc(r,C):
    if C==0:return F(0),F(0)
    m,k=F(C,2),F(2*C+1,3)
    if r<1:
        m=min(m,r/(1-r));k=min(k,(1+r)/(1-r))
        if C<=2048 and r>0:
            l,h=powbox(r,C+1);g=1-r
            zlo=(1-h)/g
            c=C+1-C*r
            s1lo=(r-h*c)/g**2;s1hi=(r-l*c)/g**2
            coeff=(C+1)**2-(2*C*C+2*C-1)*r+C*C*r*r
            s2hi=(r*(1+r)-l*coeff)/g**3
            assert coeff>=0 and s1hi>=0 and s2hi>=0
            if zlo>0:m=min(m,s1hi/zlo)
            if s1lo>0:k=min(k,s2hi/s1lo)
    return hi(m),hi(k)

def innovation(rs,U,rlo,rhi,h=F(7,2)):
    ms=[];ks=[]
    for r in rs:
        C=int(U/r['tl']);m,k=geomtrunc(r['r'],C);coef=2*r['tu']*r['ph']
        ms.append(hi(coef*m));ks.append(hi(coef*k))
    h0=h-1;A2=h0*h0;tail=F(0)
    for m,k in reversed(list(zip(ms,ks))):
        A2+=hi(max(F(0),k+2*tail-2*h0)*m);tail+=m
    rounding=sum(hi(r['tu']*r['ph']/2) for r in rs)+F(1,1000)
    return sqrthi(A2)+max(1-rlo,rhi-1)+rounding,rounding

def lagmoments(rs,U):
    M,S=F(5),F(64);out=[]
    for r in rs:
        C=int(U/r['tl']);m,k=geomtrunc(r['r'],C);e2=hi(m*k)
        s=min(F(C*C),hi((S+2*M+1)/4+(M+1)*m+e2))
        m=min(F(C),hi((M+1)/2+m))
        if r['pl']>0:
            m=min(m,hi(F(3,2)/r['pl']));s=min(s,hi((F(5,2)/r['pl'])**2))
        M,S=m,s;out.append((M,sqrthi(S)))
    return out

def envelopes(rs,ms,n,vl,vu,B):
    d0=dm=ml=sl=F(0)
    for r,(M,S) in zip(rs,ms):
        j,t,u,v,v2=r['j'],r['tl'],r['tu'],r['vl'],r['v2l']
        if j < -5 or B*u>2 or u>n:continue
        g0=lo(2*v*(1-(B*u/2)**2/6)**2);g1=lo(4*v2*(1-(B*u)**2/6)**2)
        c=t*(1-u/n)/2
        d0+=lo(c*g0);dm+=lo(c*min(g0,g1))
        loss=hi(u*u*max(F(0),g0-g1)/(2*n*vl));ml+=hi(loss*M);sl+=hi(loss*S)
    d0=lo((d0-F(1,n))/vu);dm=lo((dm-F(1,n))/vu)
    assert d0>=dm>0
    gap=d0-dm
    if gap==0:return dm,d0,F(0),F(0)
    eps=min(F(1),hi(ml/gap));eps2=min(eps,hi((sl/gap)**2))
    return dm,d0,eps,eps2

def Itr(d,r,A=None):
    if A is None:return I(d,r)
    b=min(A,hi(F(9,10)/sqrtlo(d)))
    exl=ex(d*A*A)[0]
    for j in range(1,r//2+1):b=hi(max(F(0),((2*j-1)*b-A**(2*j-1)*exl)/(2*d)))
    return b

def aveint(env,r,A=None,tail=None):
    dm,d0,e,e2=env;gap=d0-dm
    fun=lambda d,k: Itr(d,k,A) if tail is None else tailgauss(d,tail,k)
    v0=fun(d0,r);v1=fun(dm,r)
    return hi(min((1-e)*v0+e*v1,(1-e2)*v0+e2*v1+(e-e2)*gap*fun(d0,r+2)))

def verify(a,b,n,U,B=F(3,8)):
    rs=rows(a,b)
    vs=[r for r in rs if r['j']>=-5 and r['tu']<=n]
    vl=sum(lo(2*r['tl']*r['vl']*(1-r['tu']/n)) for r in vs)
    vu=sum(hi(2*r['tu']*r['vh']) for r in rs)+F(1,8192)+F(1,10**8)
    assert vl>1 and vu<F(25,16)
    det=sum(lo(r['tl']*min(2*r['vl'],4*r['v2l'])*(1-r['tu']/n)) for r in vs)-F(1,2048*n)
    vmax=sum(hi(r['tu']*max(2*r['vh'],4*r['v2h'])) for r in rs)+F(1,4096)+F(1,10**8)
    amin=lo(det/vu)
    d=min(lo(damp(rs,n,B)/vu),amin/2)
    assert amin>0 and d>0
    J3=sum(r['j3u'] for r in rs)+F(1,10**6)
    J3min=max(F(0),sum(lo(r['j3l']*(1-r['tu']/n)) for r in vs)-F(1,2048*n))
    B4=sum(r['b4'] for r in rs)+F(1,10**6)
    rlo=lo(F(5,6)*J3min/vmax);rhi=hi(F(5,6)*J3/det)
    A,R=innovation(rs,U,rlo,rhi)
    assert amin>=F(5,8)
    D=F(1,10**5)
    for r in rs:
        if r['vd']:
            cap=U/r['tl']
            if r['pl']>0:cap=min(cap,F(3,2)/r['pl'])
            D+=hi(r['vd']*cap)
    # Recenter the cubic phase at the integrated optimal shift.
    hmax=hi(J3/(6*sqrtlo(n)*det*sqrtlo(det)))
    plane=1-3*D/(2*vl*n)-(F(11,4)+F(25,8)*hmax/(amin**2*sqrtlo(amin)))*A*A/(n*vl)-F(5,12)*J3**2/(n*det**3*amin*sqrtlo(amin))
    av=1+D/(vl*n)
    base=max(plane,1/(av*sqrthi(av))-F(3,2)*A*A/(n*vl*amin**2*sqrtlo(amin))-F(5,12)*J3**2/(n*det**3*amin*sqrtlo(amin)))
    # Even if base is negative, use upper bound on g for a valid diagnostic.
    gaussian=(F(6,5) if base>=0 else F(9,7))*base
    e4=hi(B4/(16*(1-F(9,16)*B*B)**2*vl*vl*n))
    ms=lagmoments(rs,U)
    env=envelopes(rs,ms,n,vl,vu,B)
    error=e4*aveint(env,6,A=B*sqrthi(U*vu))
    s1=sqrtlo(n*vl);s0=s1*B
    grid=[B]+[x for x in [F(7,16),F(1,2),F(5,8),F(3,4),F(1),F(3,2),F(2),F(3),F(4)] if x>B]
    tails=[F(0),F(0)]
    for l,h in zip(grid[:-1],grid[1:]):
        env2=envelopes(rs,ms,n,vl,vu,h)
        for ix,r in enumerate((0,2)):tails[ix]+=aveint(env2,r,tail=s1*l)
    rate=lo((1-F(3,4*n))*sqrtlo(n)/(10*sqrthi(vu)))
    assert rate>0
    for ix,r in enumerate((0,2)):
        tails[ix]+=tailexp(rate,4*s1,r)+2*tailexp(sqrtlo(n)/80,32*s1,r)
    env0=envelopes(rs,ms,n,vl,vu,F(0))
    reference=aveint(env0,2,tail=s0)+aveint(env0,4)/(12*n*vl*32**2)
    lower=lo(gaussian-error-tails[1]-reference)
    upper=hi(aveint(env,0,A=B*sqrthi(U*vu))+tails[0])
    return lower,upper,A,amin,d,vl,vu,gaussian,error,tails[1],reference,rlo,rhi,R

def run(start=224,end=384,ucells=128,ncells=64,ilo=0,ihi=None):
    ns=[];cur=start
    while cur<end:
        step=1 if cur<96 else (cur//32 if cur<128 else cur//8);nxt=min(end,cur+step);ns.append((cur,nxt));cur=nxt
    print('N boxes',len(ns),'u boxes',ucells,'ranges',start,end,ilo,ihi,flush=True)
    worst=None;maxupper=0;maxA=0;t0=time.time();count=0
    for i in range(ilo,ucells if ihi is None else ihi):
        a=F(ucells+i,2*ucells);b=F(ucells+i+1,2*ucells)
        for n,U in ns:
            z=verify(a,b,n,U)
            if worst is None or z[0]<worst[0][0]:worst=(z,i,n,U)
            maxupper=max(maxupper,z[1]);maxA=max(maxA,z[2]);count+=1
            if z[0]<=F(1,100) or z[1]>3:
                print('FAIL',i,n,U,[float(x) for x in z],flush=True);return False
        if i%8==0:print('progress',i,'min',float(worst[0][0]),'upper',float(maxupper),'sec',round(time.time()-t0,1),flush=True)
    print('PASS',count,'worst',worst[1:],list(map(float,worst[0])),'upper',float(maxupper),'maxA',float(maxA),'sec',time.time()-t0,flush=True)
    return True
if __name__=='__main__':sys.exit(not run(*map(int,sys.argv[1:])))
