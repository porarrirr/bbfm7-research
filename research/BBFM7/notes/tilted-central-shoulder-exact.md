# Exact rational reproducer for the tilted central shoulder

Extract the Python code below into a temporary file named `tilted-central-shoulder-exact.py`. Run with `scalar` for the Fourier error bounds, or with `128 160`, `160 192`, `192 224`, `224 248`, `248 256` for the coarse certificate. The code is the executed exact-arithmetic computation with explicit final assertions added for the recorded bounds; the original diagnostic logged the integer minima/maxima and exact failure counts. Floating-point conversions are display only. Optional GMP is just exact multiplication; it is not a proof oracle. This is not a Lean certificate.

```python
from math import comb, factorial
from fractions import Fraction as F
import ctypes as C, ctypes.util, sys, time

N=128; S=10**30; DEN=120*S; SCALE=10**5; WS=10**60
CN=list(map(F,['8/5','4','12','45','200','1000']))

def scalar_certificate():
    H=2**14; T=256; D=F(1,N); tau=4; scale=10**12
    sums=[0]*7
    for i in range(T*64):
        a=F(i,64); b=F(i+1,64)
        E=min([F(1)]+[CN[r-1]*(F(6,5)/a)**r for r in range(1,7)]) if i else F(1)
        for r in range(7):
            v=E*b**r/64
            sums[r]+=-(-v.numerator*scale//v.denominator)
    I=[F(v,scale) for v in sums]
    alpha=F(501,1000); G=lambda r:(1-alpha)/(1-alpha*r)
    eps=G(F(19,10))**3*F(10,19)**65
    assert eps<F(1,10**15)
    assert 3*G(F(81,49))**3<100
    assert 128*128**5*alpha**127<F(1,10**12)
    assert F(129,128)**5*alpha<1
    coef=[F(0)]*5
    coef[1]+=D**2*F(52,100)*tau+F(tau,2)*(D**2+F(2,H))+F(tau,2*H**2)
    coef[2]+=D**2*(F(26,100)+F(3,10))+F(1,4)*(D**2+F(2,H))+F(1,4*H**2)
    for i in range(1,5):
        coef[i]+=F(3,28)*D**3*comb(4,i)*tau**(4-i)
    def expneg_upper(n):
        return 1/sum((F(n)**j/factorial(j) for j in range(160)),F(0))
    for r,limit in enumerate([F(1,400),F(1,100),F(7,100)]):
        low=sum(coef[j]*I[r+j] for j in range(1,5))+2*eps*F(T**(r+1),r+1)
        mult=I[r+2]/(6*H**2) if r else 0
        tail=100*expneg_upper(32)*sum(F(comb(r,j)*T**(r-j)*factorial(j)*8**(j+1)) for j in range(r+1))
        ref_tail=expneg_upper(46)*sum(F(comb(r,j)*T**(r-j)*factorial(j)*3**(j+1)) for j in range(r+1))
        alias=F(3*1000*17*67,384**(6-r))
        err=(low+mult+tail+ref_tail+alias)/3+F(1,10**12)
        assert err+F(1,10**15)<limit
        print("Fourier error upper bound",r,float(err))

# Optional exact GMP multiplication; fallback is ordinary Python integers.
try:
    lib=C.CDLL(ctypes.util.find_library('gmp'))
    class Z(C.Structure):
        _fields_=[('alloc',C.c_int),('size',C.c_int),('ptr',C.c_void_p)]
    init=lib.__gmpz_init; init.argtypes=[C.POINTER(Z)]
    clear=lib.__gmpz_clear; clear.argtypes=[C.POINTER(Z)]
    imp=lib.__gmpz_import; imp.argtypes=[C.POINTER(Z),C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p]
    exp=lib.__gmpz_export; exp.argtypes=[C.c_void_p,C.POINTER(C.c_size_t),C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.POINTER(Z)]; exp.restype=C.c_void_p
    gm=lib.__gmpz_mul; gm.argtypes=[C.POINTER(Z),C.POINTER(Z),C.POINTER(Z)]
    def mul(a,b):
        aa=a.to_bytes((a.bit_length()+7)//8,'little'); bb=b.to_bytes((b.bit_length()+7)//8,'little'); x,y,z=Z(),Z(),Z()
        for t in [x,y,z]: init(C.byref(t))
        try:
            imp(C.byref(x),len(aa),-1,1,0,0,aa)
            imp(C.byref(y),len(bb),-1,1,0,0,bb)
            gm(C.byref(z),C.byref(x),C.byref(y))
            out=C.create_string_buffer(len(aa)+len(bb));n=C.c_size_t()
            exp(out,C.byref(n),-1,1,0,0,C.byref(z))
            return int.from_bytes(out.raw[:n.value],'little')
        finally:
            for t in [x,y,z]: clear(C.byref(t))
except (AttributeError,OSError):
    def mul(a,b):return a*b

def pack(a,w,step=1):
    return int.from_bytes(b''.join(x.to_bytes(w,'little')+b'\0'*(step-1)*w for x in a),'little')
def unpack(a,w,n):
    b=a.to_bytes(w*n,'little')
    return [int.from_bytes(b[i:i+w],'little') for i in range(0,len(b),w)]
def jump(a,L,bits):
    for j in range(L.bit_length()-1):
        a+=a<<(2*bits*(1<<j))
    return a
def rows():
    P=[[1]]; mass=[1]
    for m in range(1,2*N):
        L=2*(m&-m); h=m//2
        t=L*mass[-1]+(1<<(2*m))*mass[h]; w=(t.bit_length()+7)//8
        a=jump(pack(P[-1],w),L,8*w)
        b=mul(pack([comb(2*m,j) for j in range(2*m+1)],w),pack(P[h],w,2))
        d=2*m+2*(len(P[h])-1)+1
        p=unpack(a+b,w,d); assert sum(p)==t
        P.append(p); mass.append(t)
    return P,mass

def controls():
    W=[]
    for d in range(-3,3):
        a=[sum((-1)**j*comb(6,j)*(d+3-j)**(5-i)*(d+4-j)**i for j in range(d+4)) for i in range(6)]
        b=[(i*(a[i]-a[i-1]) if i else 0)+((5-i)*(a[i+1]-a[i]) if i<5 else 0) for i in range(6)]
        c3=[20*(a[j+2]-2*a[j+1]+a[j]) for j in range(4)]
        c=[sum(comb(3,j)*comb(2,i-j)*c3[j] for j in range(4) if 0<=i-j<=2)//comb(5,i) for i in range(6)]
        assert all(sum(comb(3,j)*comb(2,i-j)*c3[j] for j in range(4) if 0<=i-j<=2)%comb(5,i)==0 for i in range(6))
        W.append([a,b,c])
    return [[[W[5-j][r][i]*N**(r+1) for j in range(6)] for r in range(3)] for i in range(6)]

def run(start=N, stop=2*N):
    assert N<=start<stop<=2*N
    P,mass=rows(); W=controls(); weights=[]; aa=bb=1
    assert max(sum(abs(x) for x in v) for co in W for v in co)*(F(1,S)+F(2,WS))/120<F(1,10**15)
    for j in range(max(len(P[m])+2*m for m in range(N,2*N))):
        weights.append(WS*aa//bb); aa*=33; bb*=32
    errs=[DEN//400,DEN//100,7*DEN//100]
    Cmax=[F(0)]*6; counts=[0,0,0]; smallest=None
    min_blo=DEN; maxscore=0; maxsecond=0
    lo=3*N; hi=4*N; size=hi-lo; ts=time.time()
    for m in range(start,stop):
        D=len(P[m]); center=D//2+m
        w=((mass[m]*(1<<(2*m))).bit_length()+7)//8; bits=8*w
        binpack=pack([comb(2*m,j) for j in range(2*m+1)],w)
        lower=[10**12]*size; upper=[-10**12]*size
        cur=[10**18]*size; second=[0]*size
        for lag in range(33):
            a=m-lag; p=pack(P[a],w)
            for i in range(a+1,m+1):
                p=jump(p,2*(i&-i),bits)
            v=unpack(p,w,D); sv=sum(v); assert sv>0
            dv=[x*weights[j] for j,x in enumerate(v)]; vt=sum(dv)
            for r in range(1,7):
                dv=[dv[0]]+[b-a for a,b in zip(dv,dv[1:])]+[-dv[-1]]
                val=F(N**r*sum(abs(x) for x in dv),vt)+F(2*(2*N)**r,WS)
                assert val<=CN[r-1],(m,lag,r,val)
                Cmax[r-1]=max(Cmax[r-1],val); counts[0]+=1
            q=unpack(mul(p,binpack),w,D+2*m)
            assert sum(q)==sv*(1<<(2*m))
            q=[x*weights[j] for j,x in enumerate(q)]; sq=sum(q)
            q=[x*S//sq for x in q[center+lo-2:center+hi+3]]
            for ii in range(size):
                vals=q[ii:ii+6]
                for co in W:
                    b,d,s=[sum(x*y for x,y in zip(vals,ww)) for ww in co]
                    blo,bhi=b-errs[0],b+errs[0]
                    dlo,dhi=-d-errs[1],-d+errs[1]; shi=s+errs[2]
                    assert 100*blo>9*DEN,(m,lag,ii,blo)
                    min_blo=min(min_blo,blo)
                    l=SCALE*dlo//(bhi if dlo>=0 else blo)
                    u=-(-SCALE*dhi//(blo if dhi>=0 else bhi))
                    z=-(-SCALE*shi//(blo if shi>=0 else bhi))
                    ww=-(-SCALE*(abs(s)+errs[2])//blo)
                    lower[ii]=min(lower[ii],l); upper[ii]=max(upper[ii],u)
                    cur[ii]=min(cur[ii],(0 if l<=0<=u else min(l*l,u*u))-z*SCALE)
                    second[ii]=max(second[ii],ww); counts[1]+=1
        for ii in range(size):
            margin=4*cur[ii]-(upper[ii]-lower[ii])**2
            assert 100*margin>=4*SCALE*SCALE,(m,ii,margin)
            assert max(abs(lower[ii]),abs(upper[ii]))<=5*SCALE
            assert second[ii]<=17*SCALE
            if smallest is None or margin<smallest[0]:
                smallest=(margin,m,ii+lo,lower[ii],upper[ii],cur[ii])
            maxsecond=max(maxsecond,second[ii]); maxscore=max(maxscore,abs(lower[ii]),abs(upper[ii]))
            counts[2]+=1
        if m%8==0 or m==stop-1:
            print("progress",m,counts,smallest,"sec",time.time()-ts,flush=True)
    assert counts==[(stop-start)*33*6,(stop-start)*33*128*6,(stop-start)*128]
    print("RESULT",counts,[float(x) for x in Cmax],smallest,min_blo,maxscore,maxsecond,flush=True)

if __name__=="__main__":
    if sys.argv[1:]==["scalar"]:
        scalar_certificate()
    else:
        run(*(map(int,sys.argv[1:])))
```
