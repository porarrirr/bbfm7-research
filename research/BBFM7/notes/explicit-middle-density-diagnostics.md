# Exact rational component diagnostics for the explicit middle-density argument

These are **outside-hypothesis** tests on small parameters, not finite verification of the theorem's large domain. Python integers and Fraction are exact. In particular the stronger individual-block lower bound is false at many of these small parameters. No extrapolation from the results is used in the proposed proof.

Observed totals:
```
{'source_identity':19,'top_var':19,'mass_block':5962,'mass_A':19,'mass_T':18,'density':412,'joint_lag':18,'joint_r2':18,'centered_e':18,'centered_l':18,'mixed':14,'pc':18}
OUTSIDE-HYPOTHESIS FAILURES
{'mass_block':4031,'mass_A':0,'mass_T':0,'density':0,'joint_lag':0,'joint_r2':0,'centered_e':0,'centered_l':0}
```

Reproducer (Python 3, no dependencies):

```python
from math import comb
from fractions import Fraction as F

M,K=1024,65
P=[[1]+[0]*K]
AA={}; BB={}
samples=(128,192,256,384,512,768,1024)
for m in range(1,M+1):
    n=2*m; L=2*(m&-m); prev=P[-1]; q=P[m//2]
    A=[sum(prev[k-2*r] for r in range(min(L,k//2+1))) for k in range(K+1)]
    b=[comb(n,k) for k in range(K+1)]
    B=[sum(q[u]*b[k-2*u] for u in range(k//2+1)) for k in range(K+1)]
    P.append([a+b for a,b in zip(A,B)])
    if m in samples: AA[m]=A; BB[m]=B

def conv(a,b,K):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(K+1)]

def prefixes(h,K):
    q={};tail=[1]+[0]*K
    for r in range(h,-1,-1):
        q[r]=conv(tail,P[r][:K+1],K)
        if r:
            L=2*(r&-r)
            tail=[sum(tail[k-2*j] for j in range(min(L,k//2+1))) for k in range(K+1)]
    assert q[h]==P[h][:K+1]
    return q

def weights(m,s,d,k,prefix):
    n=2*m-s-2*d
    rmax=min(d,k//2)
    cs=[comb(d,r) for r in range(rmax+1)]
    b=[comb(n,j) if j<=n else 0 for j in range(k+1)]
    a=prefix[(m-d)//2]
    for e in range(k//2+1):
        if not a[e]:continue
        for r in range(min(rmax,k//2-e)+1):
            z=k-2*(e+r)
            w=a[e]*cs[r]*b[z]
            if w:yield e,r,z,w

counts={x:0 for x in ('source_identity','top_var','mass_block','mass_A','mass_T','density','joint_lag','joint_r2','centered_e','centered_l','mixed','pc')}
fails={x:0 for x in ('mass_block','mass_A','mass_T','density','joint_lag','joint_r2','centered_e','centered_l')}
maxs={x:F(0) for x in ('mass_B_F','top_var','lag','r2','center_e','center_l','mixed','cov')}
for m in samples:
    n=2*m;h=m//2;A=AA[m];B=BB[m]
    pref=prefixes(h,K//2+1);Q=P[h]
    ks=sorted(set([max(2,m//64),max(2,m//40),max(2,m//32),max(2,m//24),max(2,m//20),max(2,m//16)]))
    for k in ks:
        if k+1>K or k<16:continue
        b=[comb(n,t) for t in range(k+1)]
        w=[Q[e]*b[k-2*e] for e in range(k//2+1)]
        B0=sum(w); assert B0==B[k]
        W1=sum(e*z for e,z in enumerate(w));W2=sum(e*e*z for e,z in enumerate(w))
        assert (n+2)*(W2*B0-W1**2)<=(k+1)**2*B0**2
        maxs['top_var']=max(maxs['top_var'], F((n+2)*(W2*B0-W1**2),(k+1)**2*B0**2));counts['top_var']+=1
        full=0; geom=0; A_e=[0]*len(w)
        for d in range(m+1):
            block=0
            for e,r,z,v in weights(m,0,d,k,pref):
                block+=v
                if d: A_e[e]+=v
            full+=block
            if d:geom+=block
            if 1<=d<=min(m//2,16*m//k):
                fails['mass_block']+=25*block*(25*m+13*k)**(2*d)<8*B0*(25*m)**(2*d)
                maxs['mass_B_F']=max(maxs['mass_B_F'],F(B0,block));counts['mass_block']+=1
        assert full==P[m][k] and geom==A[k]
        counts['source_identity']+=1
        fails['mass_A']+=15*k*A[k]<4*m*B0
        counts['mass_A']+=1
        if k<=m//20:
            for e,v in enumerate(A_e):
                z=k-2*e
                fails['density']+=128*(z+1)*v*B0>495*k*w[e]*A[k]
                counts['density']+=1
            x=A[k-1]*B[k]-B[k-1]*A[k]
            y=B[k+1]*A[k]-A[k+1]*B[k]
            rhs=A[k]**2*(B[k]**2-B[k-1]*B[k+1])
            assert 2*x*y<=rhs
            counts['mixed']+=1
            if rhs>0:maxs['mixed']=max(maxs['mixed'],F(2*x*y,rhs))
        if k>m//32:continue
        for s in (0,1,2):
            T=0;d1=d2=r2=E1=E2=L1=L2=0
            T_e=[0]*len(w)
            Lsum=Rsum=LRsum=F(0)
            for d in range(m//2+1):
                N=n-s-2*d
                for e,r,z,v in weights(m,s,d,k,pref):
                    T+=v;d1+=v*d;d2+=v*d*d;r2+=v*r*r
                    E1+=v*e;E2+=v*e*e;l=e+r;L1+=v*l;L2+=v*l*l
                    T_e[e]+=v
                    u=F(z,N-z+1);vv=F(N-z,z+1)
                    Lsum+=v*u;Rsum+=v*vv;LRsum+=v*u*vv
            fails['mass_T']+=15*k*T<4*m*B0
            counts['mass_T']+=1
            for e,v in enumerate(T_e):
                z=k-2*e
                fails['density']+=128*(z+1)*v*B0>495*k*w[e]*T
                counts['density']+=1
            fails['joint_lag']+=k*k*d2>10*m*m*T
            maxs['lag']=max(maxs['lag'],F(k*k*d2,m*m*T));counts['joint_lag']+=1
            fails['joint_r2']+=6*r2>T
            maxs['r2']=max(maxs['r2'],F(r2,T));counts['joint_r2']+=1
            ce=F(E2,T)-2*F(E1,T)*F(W1,B0)+F(W1,B0)**2
            cl=F(L2,T)-2*F(L1,T)*F(W1,B0)+F(W1,B0)**2
            fails['centered_e']+=ce*m>F(37,16)*k*k
            fails['centered_l']+=cl*m>F(625,256)*k*k
            maxs['center_e']=max(maxs['center_e'],ce*m/(k*k));counts['centered_e']+=1
            maxs['center_l']=max(maxs['center_l'],cl*m/(k*k));counts['centered_l']+=1
            a0=F(k,n-s-k+1);b0=F(n-s-k,k+1)
            cv=abs(LRsum/T-(Lsum/T)*(Rsum/T))/(a0*b0)
            maxs['cov']=max(maxs['cov'],cv*m)
            if s==0:S=P[m]
            elif s==1:
                S=[]
                for v in P[m]:S.append(v-(S[-1] if S else 0))
            else:
                F0=[1]+[0]*K
                for i in range(1,m+1):
                    L=2*(i&-i)
                    F0=[sum(F0[t-2*j] for j in range(min(L,t//2+1))) for t in range(K+1)]
                S=[]
                for i,v in enumerate(P[m]):S.append(v-F0[i]-(2*S[-1] if i else 0)-(S[-2] if i>=2 else 0))
            a,b,c=S[k-1:k+2]
            assert min(a,b,c)>0 and (4*m-1)*(b*b-a*c)>(b-a)*(c-b)
            counts['pc']+=1
    print('sample',m,'counts',counts,flush=True)
print('TOTAL',counts);print('OUTSIDE-HYPOTHESIS FAILURES',fails)
print('MAX', {k:float(v) for k,v in maxs.items()})
```
