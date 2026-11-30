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
        if j < -3 or B*u>2:continue
        g=min(2*v*(1-(B*u/2)**2/6)**2,4*v2*(1-(B*u)**2/6)**2)
        ans+=lo(t*g*(1-u/N)/2)
    return ans-F(1,N) # deletion of <=2 bits, no further omissions

def dominator(rs,U,cut,AA,BB):
    K=F(1,8)+F(1,10**8)
    selected=[r for r in rs if r['j']<=cut]
    for r in rs:
        if r['j']>cut:K+=hi(r['ac']*U/r['tl'])
    K+=sum(r['ac'] for r in selected)
    ml=mh=K;var=F(0)
    for i,r in enumerate(selected):
        c=sum(s['ac']*F(1,2)**j for j,s in enumerate(selected[i:]))
        a,b,v=geom(r['r'],int(U/r['tl']))
        ml+=lo(c*a);mh+=hi(c*b);var+=hi(c*c*v)
    assert AA>=BB>=0
    # For x>=0, max(A,(x-B))^2 <= A^2 + C*(x-cent)^2.
    # cent=B+f*A, d=(1-f)*A and C=A^2/[d*(2*A-d)]=1/(1-f^2).
    ms=AA*AA+var+max((ml-BB)**2,(mh-BB)**2)
    for i in range(1,16):
        f=F(i,16);c=BB+f*AA
        ms=min(ms,AA*AA+(var+max((ml-c)**2,(mh-c)**2))/(1-f*f))
    return sqrthi(ms)+F(1,40)

def verify(a,b,n,U,B=F(1,3)):
    rs=rows(a,b)
    vs=[r for r in rs if r['j']>=-3]
    vl=sum(lo(2*r['tl']*r['vl']*(1-r['tu']/n)) for r in vs)
    vu=sum(hi(2*r['tu']*r['vh']) for r in rs)+F(1,8192)+F(1,10**8)
    assert vl>1 and vu<F(25,16)
    det=sum(lo(r['tl']*min(2*r['vl'],4*r['v2l'])*(1-r['tu']/n)) for r in vs)-F(1,128*n)
    vmax=sum(hi(r['tu']*max(2*r['vh'],4*r['v2h'])) for r in rs)+F(1,4096)+F(1,10**8)
    amin=lo(det/vu)
    d=min(lo(damp(rs,n,B)/vu),amin/2)
    assert amin>0 and d>0
    J3=sum(r['j3u'] for r in rs)+F(1,10**6)
    J3min=max(F(0),sum(lo(r['j3l']*(1-r['tu']/n)) for r in vs)-F(1,128*n))
    B4=sum(r['b4'] for r in rs)+F(1,10**6)
    rlo=lo(F(5,6)*J3min/vmax);rhi=hi(F(5,6)*J3/det)
    shift=5;AA=shift-rlo;BB=shift-rhi
    assert AA>=BB>=0
    A=min(dominator(rs,U,cut,AA,BB) for cut in range(1,5))
    D=F(1,10**5)
    for r in rs:
        if r['vd']:
            cap=U/r['tl']
            if r['pl']>0:cap=min(cap,F(3,2)/r['pl'])
            D+=hi(r['vd']*cap)
    av=1+D/(vl*n)
    base=1/(av*sqrthi(av))-F(3,2)*A*A/(n*vl*amin**2*sqrtlo(amin))-F(5,12)*J3**2/(n*det**3*amin*sqrtlo(amin))
    # Even if base is negative, use upper bound on g for a valid diagnostic.
    gaussian=(F(6,5) if base>=0 else F(9,7))*base
    e4=hi(B4/(16*(1-F(9,16)*B*B)**2*vl*vl*n))
    error=e4*I(d,6)
    s1=sqrtlo(n*vl);s0=s1*B
    # beta <= 1/u, split at universal fixed knots.
    grid=[B]+[F(i,12) for i in range(5,25) if F(i,12)>B]
    tails=[F(0),F(0)]
    for l,h in zip(grid[:-1],grid[1:]):
        if l>=1/a:break
        h=min(h,1/a)
        db=lo(damp(rs,n,h)/vu);assert db>0
        for ix,r in enumerate((0,2)):tails[ix]+=tailgauss(db,s1*l,r)
    # At theta>=1/w*, use closest dyadic stride w<=w*, 1<=w*theta<=2.
    w0=next(r for r in rs if r['j']==0)
    rate=lo(min(4*w0['vl']*F(25,144),2*w0['v2l']*F(81,200))*(1-F(3,n))/sqrthi(vu)*sqrtlo(n))
    assert rate>0
    for ix,r in enumerate((0,2)):
        tails[ix]+=tailexp(rate,s1/b,r)+2*tailexp(sqrtlo(n)/80,8*s1,r)
    reference=tailgauss(amin/2,s0,2)+I(amin/2,4)/(12*n*vl)
    lower=lo(gaussian-error-tails[1]-reference)
    upper=hi(I(d,0)+tails[0])
    return lower,upper,A,amin,d,vl,vu,gaussian,error,tails[1],reference,rlo,rhi

def run(start=224,end=384,ucells=128,ncells=64,ilo=0,ihi=None):
    ns=[];cur=start
    while cur<end:
        step=max(1,cur//ncells) if cur<224 else cur//16;nxt=min(end,cur+step);ns.append((cur,nxt));cur=nxt
    print('N boxes',len(ns),'u boxes',ucells,'ranges',start,end,ilo,ihi,flush=True)
    worst=None;maxupper=0;maxA=0;t0=time.time();count=0
    for i in range(ilo,ucells if ihi is None else ihi):
        a=F(ucells+i,2*ucells);b=F(ucells+i+1,2*ucells)
        for n,U in ns:
            z=verify(a,b,n,U)
            if worst is None or z[0]<worst[0][0]:worst=(z,i,n,U)
            maxupper=max(maxupper,z[1]);maxA=max(maxA,z[2])
            if z[0]<=F(1,20) or z[1]>3:
                print('FAIL',i,n,U,[float(x) for x in z],flush=True);return False
            count+=1
        if i%8==0:print('progress',i,'min',float(worst[0][0]),'upper',float(maxupper),'sec',round(time.time()-t0,1),flush=True)
    print('PASS',count,'worst',worst[1:],list(map(float,worst[0])),'upper',float(maxupper),'maxA',float(maxA),'sec',time.time()-t0,flush=True)
    return True
if __name__=='__main__':sys.exit(not run(*map(int,sys.argv[1:])))
