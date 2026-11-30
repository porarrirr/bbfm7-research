# Exact rational reproducer: high-tilt and very-small-z cells

Companion to reweighted-saddle-core-margin.md. Save the small-lambda reproducer as bbfm_reweighted_saddle_exact.py before running these two independent scripts. All comparisons use exact rationals.

High-tilt executed output: 9216 cells, min l0 1.0175645422144817, min l2-u0/8 0.026260113971348337, min l2/u0 0.14383258147454633; large-N min l0 1.1617752683005518, l2-u0/8 0.9155149762971964.

~~~python
from bbfm_reweighted_saddle_exact import Q,up,dn,sqrtup,sqrtdn,expneg,I
from functools import lru_cache

@lru_cache(None)
def cell(i):
    zl,zh=Q(i,256),Q(i+1,256)
    rows=[]
    for j in range(7):
        w=2**j
        pl=zl**w/(1+zl**w);ph=zh**w/(1+zh**w)
        vl=pl*(1-pl);vh=ph*(1-ph)
        vlz=zl**(w-1)/(1+zh**w)**2;vhz=zh**(w-1)/(1+zl**w)**2
        ratio=Q(0) if j==0 else (zh**(w//2)+zh**w)/(1+zl**w)
        rows.append((j,w,pl,ph,vl,vh,vlz,vhz,ratio))
    tail=lambda r:2*128**r*Q(3,8)**127
    vu=sum(2*w*vhz for j,w,pl,ph,vl,vh,vlz,vhz,ratio in rows)+2*tail(1)
    b3=up(sum(2*w*w*vhz*(1-2*vl) for j,w,pl,ph,vl,vh,vlz,vhz,ratio in rows)+2*tail(2))
    b4=up(sum(2*w**3*vhz for j,w,pl,ph,vl,vh,vlz,vhz,ratio in rows)+2*tail(3))
    vmin=sum(2*w*vlz*(1-w*zh/512) for j,w,pl,ph,vl,vh,vlz,vhz,ratio in rows)
    assert vu<=4 and vmin>=1 and b3<=7 and b4<=17
    for t,a,den,d in [(2,Q(12,25),8,Q(3,8)),(2,Q(9,20),4,Q(1,3)),(1,Q(9,20),2,Q(1,5)),(0,Q(9,20),1,Q(1,16))]:
        umin=sum(2*w*vlz*(1-w*zh/512) for j,w,pl,ph,vl,vh,vlz,vhz,ratio in rows if j<=t)
        tailu=sum(2*w*vhz for j,w,pl,ph,vl,vh,vlz,vhz,ratio in rows if j>t)+2*tail(1)
        e=Q(0);dmg=Q(0)
        for j,w,pl,ph,vl,vh,vlz,vhz,ratio in rows:
            if j>t:break
            c=2*a*Q(w,den)**2
            gm=(1-2*vl)/((2-c)*(1-ph))
            e=ratio*e/2+(ph/2 if j>0 else 0)+gm
            dmg+=w*w*e
        pen=1+2*a*dmg
        assert a*umin/(umin+tailu)-pen/512>=d
    return rows,b3,b4,tail(0),tail(1)

@lru_cache(None)
def tails(N):
    a0=sqrtdn(N)/8
    def gt(d,a,r):
        z=expneg(d*a*a)[1]
        return z/(2*d*a) if r==0 else z*(a/(2*d)+1/(4*d*d*a))
    out=[]
    for r in (0,2):
        z=sum(gt(d,a0*2**j,r) for j,d in enumerate((Q(1,3),Q(1,5),Q(1,16))))
        z+=2*expneg(Q(N,8))[1]*(7*sqrtup(N))**(r+1)/(r+1)+gt(Q(1,2),a0,r)
        if r==2:z+=Q(13,40)/N
        out.append(up(z))
    return out

def check(i,nl,nh):
    rows,b3,b4,tail0,tail1=cell(i)
    D=Q(3,4)+2*nh*tail0;E=Q(1,2)+2*nh*tail1
    e=Q(0);d=Q(0);vlo=Q(0)
    for j,w,pl,ph,vl,vh,vlz,vhz,ratio in rows:
        c=Q(3,200)*w*w if j<=2 else Q(0)
        gm=(1-2*vl)/((2-c)*(1-ph))
        gd=sqrtup((1-2*vl)*(2-(c+2)*vl))/((2-c)*(1-ph))
        cap=nh*Q(i+1,256)**(w-1)/w
        e=min(cap,ratio*e/2+(ph/2 if j>0 else 0)+gm)
        d=min(cap,ratio*d/2+(ph/2 if j>0 else 0)+gd)
        D+=2*w*d;E+=2*w*w*e
        vlo+=2*w*vlz*(1-w*Q(i+1,256)/nl)
    D=up(D);E=up(E);vlo=dn(vlo);assert vlo>=1
    rD=D*D/(vlo*nl);c2=E/(2*vlo*nl);c4=(D*b3/6+b4/24)/(vlo**2*nl);c6=b3*b3/(72*vlo**3*nl)
    t0,t2=tails(nl);err0=c2*I(2)+c4*I(4)+c6*I(6)+t0;err2=c2*I(4)+c4*I(6)+c6*I(8)+t2
    assert 1-Q(3,2)*rD>=0
    l0=Q(6,5)*(1-rD/2)-err0;l2=Q(6,5)*(1-Q(3,2)*rD)-err2;u0=Q(13,10)+err0
    return l0,l2-u0/8,l2/u0,D,E,vlo,err0,err2

if __name__=='__main__':
    n=0;ml0=Q(10);ml2=Q(10);mr=Q(10)
    for b in range(9,21):
        for k in range(8):
            nl=2**b*(8+k)//8;nh=nl+2**b//8
            for i in range(96):
                o=check(i,nl,nh);assert o[0]>0 and o[1]>=0,(i,nl,nh,o);n+=1
                ml0=min(ml0,o[0]);ml2=min(ml2,o[1]);mr=min(mr,o[2])
    print('cells',n,'min0',float(ml0),'min2',float(ml2),'minratio',float(mr))
    N=2**21;B=Q(67,4);D=21*B;E=10*B*B;rD=D*D/N
    c2=E/(2*N);c4=(D*7/6+Q(17,24))/N;c6=Q(49,72*N)
    t0,t2=tails(N);err0=c2*I(2)+c4*I(4)+c6*I(6)+t0;err2=c2*I(4)+c4*I(6)+c6*I(8)+t2
    l0=Q(6,5)*(1-rD/2)-err0;l2=Q(6,5)*(1-Q(3,2)*rD)-err2;u0=Q(13,10)+err0
    assert l0>0 and l2>=u0/8
    print('large N',float(l0),float(l2-u0/8),float(l2/u0))
~~~

Very-small-z executed output: 38 cells, min l0 1.0468342243245612, min l2-u0/8 0.2271033314444484, min l2/u0 0.28693868186286947. Failed exploratory thresholds below 20 are not used.

~~~python
from bbfm_reweighted_saddle_exact import Q,up,dn,sqrtup,sqrtdn,expneg
def I(r):
    a=Q(4,3)
    for j in range(2,r+1,2):a*=Q(10*(j-1),9)
    return a
z=Q(1,256);vmin=Q(19,10);vmax=Q(21,10);b3=b4=Q(21,10)
T=lambda r:2**r*z+2*4**r*z**3
assert 2/(1+z)**2>=vmin and 2*(1+T(1))<=vmax
assert 2*(1+T(2))<=b3 and 2*(1+T(3))<=b4

def check(nl,nh):
    ratio=1/((1+z)**2*(1+T(1)))
    for a,c,d in [(Q(12,25),Q(6,25),Q(9,20)),(Q(9,20),Q(9,10),Q(2,5))]:
        e=(1+z)/(2-c)
        pen=4*a*z+2*a*e
        assert a*ratio-pen/(vmin*nl)>=d
    c=Q(6,25);gm=(1+z)/(2-c);gd=sqrtup(Q(2))*(1+z)/(2-c)
    D=up(2*gd+2*z+2*nh*T(0));E=up(2*gm+2*z+2*nh*T(1))
    rD=D*D/(vmin*nl);c2=E/(2*vmin*nl);c4=(D*b3/6+b4/24)/(vmin**2*nl);c6=b3*b3/(72*vmin**3*nl)
    a0=sqrtdn(vmin*nl)/2
    def gt(d,r):
        zz=expneg(d*a0*a0)[1]
        return zz/(2*d*a0) if r==0 else zz*(a0/(2*d)+1/(4*d*d*a0))
    def tail(r):
        return gt(Q(2,5),r)+gt(Q(1,2),r)+2*expneg(Q(3,5)*nl)[1]*(5*sqrtup(nl))**(r+1)/(r+1)+(Q(13,40)/(vmin*nl) if r==2 else 0)
    err0=c2*I(2)+c4*I(4)+c6*I(6)+tail(0);err2=c2*I(4)+c4*I(6)+c6*I(8)+tail(2)
    assert 1-Q(3,2)*rD>=0
    l0=Q(6,5)*(1-rD/2)-err0;l2=Q(6,5)*(1-Q(3,2)*rD)-err2;u0=Q(13,10)+err0
    return l0,l2-u0/8,l2/u0,D,E,err0,err2
if __name__=='__main__':
    o=[]
    for b in range(4,9):
        for k in range(2 if b==4 else 0,8):
            nl=2**b*(8+k)//8;nh=nl+2**b//8
            x=check(nl,nh);assert x[0]>0 and x[1]>=0,(nl,nh,x);o.append(x)
    print('cells',len(o),'min0',float(min(x[0] for x in o)),'min2',float(min(x[1] for x in o)),'minratio',float(min(x[2] for x in o)))
~~~
