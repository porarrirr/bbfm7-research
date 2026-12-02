# Exact tilted shoulder interval certificate reproducer

The following Python 3 code uses integer arithmetic (GMP for packed
polynomials, NumPy int64 with explicit overflow bounds, and Fraction
for error upper bounds). The printed times and displayed failure
locations are not used in assertions. Requires libgmp and NumPy.
Extract the fenced code into a temporary Python file and run on
contiguous row batches, for example:
    
    python /tmp/tilted_shoulder.py 128 146
    python /tmp/tilted_shoulder.py 146 166
    python /tmp/tilted_shoulder.py 166 186
    python /tmp/tilted_shoulder.py 186 204
    python /tmp/tilted_shoulder.py 204 220
    python /tmp/tilted_shoulder.py 220 234
    python /tmp/tilted_shoulder.py 234 248
    python /tmp/tilted_shoulder.py 248 256

All eight batches were executed. The result tuples (difference
norms, perturbed controls, intervals; uncovered intervals; min best
integer margin) were:

    10692  1774872  2988   0  9960256
    11880  2874960  4840   0  7767916
    11880  3825360  6440   0  7505584
    10692  4255416  7164   0  4682507
     9504  4428864  7456   0  4615124
     8316  4374216  7364   0  4177508
     8316  4839912  8148   0  4175315
     4752  2974752  5008   0  4181755

Total: 76032 difference norm bounds, 29348352 control comparisons,
49408 entire real intervals, zero uncovered intervals, minimum
of the best margins 4175315. This is an external certificate,
not a Lean proof or kernel replay.

```python
"""Exact arithmetic shoulder certificate (NumPy int64 with explicit bounds)."""
import numpy as np
from fractions import Fraction as F
from math import comb, factorial, isqrt
import ctypes as C, ctypes.util, time, sys
N=128; H=2**20; T=2*N; S=1<<60; SS=1<<36; Z=120*SS; R=1000
LIMIT=(1<<63)-1; TILTS=(3,9,16)
def ceildiv(a,b): return -(-a//b)
def ceilf(x): return ceildiv(x.numerator,x.denominator)
# Exact GMP multiplication of carry-free polynomial encodings.
g=C.CDLL(ctypes.util.find_library('gmp'))
class MPZ(C.Structure): _fields_=[('alloc',C.c_int),('size',C.c_int),('ptr',C.c_void_p)]
init=g.__gmpz_init;init.argtypes=[C.POINTER(MPZ)];clear=g.__gmpz_clear;clear.argtypes=[C.POINTER(MPZ)]
imp=g.__gmpz_import;imp.argtypes=[C.POINTER(MPZ),C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p]
expo=g.__gmpz_export;expo.argtypes=[C.c_void_p,C.POINTER(C.c_size_t),C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.POINTER(MPZ)];expo.restype=C.c_void_p
gm=g.__gmpz_mul;gm.argtypes=[C.POINTER(MPZ),C.POINTER(MPZ),C.POINTER(MPZ)]
def mul(a,b):
 aa=a.to_bytes((a.bit_length()+7)//8,'little');bb=b.to_bytes((b.bit_length()+7)//8,'little');x,y,z=MPZ(),MPZ(),MPZ()
 for t in (x,y,z):init(C.byref(t))
 try:
  imp(C.byref(x),len(aa),-1,1,0,0,aa);imp(C.byref(y),len(bb),-1,1,0,0,bb);gm(C.byref(z),C.byref(x),C.byref(y));out=C.create_string_buffer(len(aa)+len(bb));n=C.c_size_t();expo(out,C.byref(n),-1,1,0,0,C.byref(z));return int.from_bytes(out.raw[:n.value],'little')
 finally:
  for t in (x,y,z):clear(C.byref(t))
def pack(a,w,step=1):return int.from_bytes(b''.join(x.to_bytes(w,'little')+b'\0'*(step-1)*w for x in a),'little')
def unpack(a,w,n):
 b=a.to_bytes(w*n,'little');return [int.from_bytes(b[i:i+w],'little') for i in range(0,len(b),w)]
def jump(a,L,bits):
 for j in range(L.bit_length()-1):a+=a<<(2*bits*(1<<j))
 return a
def build():
 P=[[1]];mass=[1]
 for m in range(1,2*N):
  h=m//2;L=2*(m&-m);t=L*mass[-1]+(1<<(2*m))*mass[h];w=ceildiv(t.bit_length(),8);bits=8*w
  a=jump(pack(P[-1],w),L,bits);b=mul(pack([comb(2*m,j) for j in range(2*m+1)],w),pack(P[h],w,2));p=unpack(a+b,w,2*m+2*(len(P[h])-1)+1)
  assert sum(p)==t;P.append(p);mass.append(t)
 return P,mass
# Exact elevated Bernstein controls for 120 times the six-uniform spline.
W=[]
for d in range(-3,3):
 a=[sum((-1)**j*comb(6,j)*(d+3-j)**(5-i)*(d+4-j)**i for j in range(d+4)) for i in range(6)]
 b=[(i*(a[i]-a[i-1]) if i else 0)+((5-i)*(a[i+1]-a[i]) if i<5 else 0) for i in range(6)]
 c3=[20*(a[j+2]-2*a[j+1]+a[j]) for j in range(4)]
 cn=[sum(comb(3,j)*comb(2,i-j)*c3[j] for j in range(4) if 0<=i-j<=2) for i in range(6)]
 assert all(x%comb(5,i)==0 for i,x in enumerate(cn));c=[x//comb(5,i) for i,x in enumerate(cn)]
 W.append([a,b,c])
W=np.array([[[W[5-j][r][i]*N**(r+1) for j in range(6)] for r in range(3)] for i in range(6)],dtype=np.int64)
Wmax=[max(sum(abs(int(x)) for x in W[i,r]) for i in range(6)) for r in range(3)]
# Approximate q^(j-D) from below with denominator 2^1024; at most ceil(1/(1-q^-1)) integer error.
def weights(n,t):
 w=[1<<1024]
 for j in range(n-1):w.append(w[-1]*N//(N+t))
 K=ceildiv(N+t,t); assert w[-1]>K*(1<<100)
 return w[::-1]
def norm(a,w,scale):
 z=[x*y for x,y in zip(a,w)];s=sum(z);assert s>0
 return np.array([x*scale//s for x in z],dtype=np.int64)
def norms(p):
 # True normalized probabilities differ from p/S by <=2/S coordinatewise.
 d=len(p);z=p.copy();ans=[]
 for r in range(1,7):
  assert max(abs(int(z.min())),abs(int(z.max())))*2<LIMIT
  z=np.diff(np.pad(z,(1,1)))
  assert max(abs(int(z.min())),abs(int(z.max())))*len(z)<LIMIT
  total=int(np.abs(z).sum())
  ans.append(ceildiv(100*N**r*(total+2**(r+1)*d),S))
 return ans
# Integer upper Riemann integrals E(t)*t^r; step 1/16, fixed upper rounding 2^-55.
STEP=16;Escale=1<<55;G=T*STEP
base=[[ceildiv(Escale*(6*STEP)**r,(5*i)**r) for r in range(1,7)] if i else [100*Escale]*6 for i in range(G)]
powers=[[ (i+1)**r for i in range(G)] for r in range(7)]
def exp_upper(x):
 return 1/sum((x**i/factorial(i) for i in range(120)),F(0))
# q=1+t/N, tau=N log q<=t. Constants use upper rational tau=t.
def error(Cn,tau):
 env=[min(Escale,min(ceildiv(c*v,100) for c,v in zip(Cn,bs))) for bs in base]
 I=[F(sum(a*b for a,b in zip(env,p)),Escale*STEP**(r+1)) for r,p in enumerate(powers)]
 eps=100*F(5,9)**65
 d=F(1,N); A=2*d*d+F(2,H)+F(1,H*H);B=2*d**3/7
 e=[]
 for r in range(3):
  iq=I[r+2]/4+tau*I[r+1]/2
  iq2=I[r+4]/16+tau*I[r+3]/4+tau*tau*I[r+2]/4
  low=A*iq+d*d*I[r+2]/4+B*(iq2+tau*tau*iq/2)+2*eps*F(T**(r+1),r+1)
  mult=I[r+2]/(6*H*H) if r else 0
  high=4*exp_upper(F(T,8))*sum(F(comb(r,j)*T**(r-j)*factorial(j)*8**(j+1)) for j in range(r+1))
  v=F(11*N,2*T);ref=exp_upper(F(T*T,11*N))*sum(comb(r,j)*T**(r-j)*factorial(j)*v**(j+1) for j in range(r+1))
  alias=F(3*64*Cn[-1]*6*(isqrt(N)+1),100*(3*N)**(6-r))
  # Unit-frequency tail beyond 4H/3 is <= 1e-12 on positive half;
  # include coefficient rounding from both geometric weights and spline controls.
  e.append(ceilf(Z*((low+mult+high+ref+alias+F(1,10**12))/3)+2*Wmax[r]))
 return e

def control(p):
 assert int(p.max())*max(Wmax)<LIMIT
 windows=np.lib.stride_tricks.sliding_window_view(p,6)
 return np.einsum('ij,krj->ikr',windows,W,dtype=np.int64)
def good_intervals(arrs,e):
 length=arrs[0].shape[0];lo=np.full(length,10**9,dtype=np.int64);hi=-lo.copy();K=np.full(length,10**15,dtype=np.int64);valid=np.ones(length,dtype=bool)
 for v in arrs:
  b,d,y=v[:,:,0],v[:,:,1],v[:,:,2]
  assert all(max(abs(int(x.min())),abs(int(x.max())))+E<LIMIT for x,E in zip((b,d,y),e))
  bl=b-e[0];bh=b+e[0];dl=d-e[1];dh=d+e[1];yl=y-e[2];yh=y+e[2]
  assert max(max(abs(int(x.min())),abs(int(x.max()))) for x in (dl,dh,yl,yh))*R<LIMIT
  vgood=(bl>0);bl=np.maximum(bl,1);bh=np.maximum(bh,1)
  a=R*dl//np.where(dl>=0,bh,bl);c=-((-R*dh)//np.where(dh>=0,bl,bh));u=-((-R*yh)//np.where(yh>=0,bl,bh));l=R*yl//np.where(yl>=0,bh,bl)
  vgood &= (a>=-128*R)&(c<=128*R)&(l>=-1024*R)&(u<=1024*R)
  valid &= np.all(vgood,axis=1)
  a=np.clip(a,-128*R,128*R);c=np.clip(c,-128*R,128*R);u=np.clip(u,-1024*R,1024*R)
  cur=np.where((a<=0)&(c>=0),0,np.minimum(a*a,c*c))-u*R
  lo=np.minimum(lo,a.min(axis=1));hi=np.maximum(hi,c.max(axis=1));K=np.minimum(K,cur.min(axis=1))
 margin=4*K-(hi-lo)**2
 return valid & (margin>4*R*R//100),margin

def run(start,end):
 P,mass=build(); counts=[0,0,0];failed=[];mins=10**18;starttime=time.time()
 for M in range(start,end):
  D=len(P[M]);center=D//2+M;endindex=4*(M+1);begin=3*N;size=endindex-begin
  total=mass[M]*(1<<(2*M));w=ceildiv(total.bit_length(),8);bits=8*w;bp=pack([comb(2*M,j) for j in range(2*M+1)],w)
  ws={t:(weights(D,t),weights(D+2*M,t)) for t in TILTS}; cn={t:[0]*6 for t in TILTS};ar={t:[] for t in TILTS}
  for lag in range(33):
   a=M-lag;p=pack(P[a],w)
   for j in range(a+1,M+1):p=jump(p,2*(j&-j),bits)
   a=unpack(p,w,D);b=unpack(mul(p,bp),w,D+2*M);assert sum(b)==sum(a)*(1<<(2*M))
   for t in TILTS:
    aa=norm(a,ws[t][0],S);c=norms(aa);cn[t]=[max(x,y) for x,y in zip(cn[t],c)]
    bb=norm(b,ws[t][1],SS);bb=np.pad(bb,(0,max(0,center+endindex+3-len(bb))));ar[t].append(control(bb[center+begin-2:center+endindex+3]));counts[0]+=6;counts[1]+=size*6
  union=np.zeros(size,dtype=bool);best=np.full(size,-10**18,dtype=np.int64)
  errors={}
  for t in TILTS:
   e=error(cn[t],t);errors[t]=[round(x/Z,7) for x in e]
   ok,margin=good_intervals(ar[t],e);union|=ok;best=np.maximum(best,np.where(ok,margin,-10**18))
  counts[2]+=size
  if not np.all(union):failed.extend((M,begin+int(i)) for i in np.where(~union)[0]);print('FAIL',M,[(x/N) for x in np.where(~union)[0][:10]+begin],errors,flush=True)
  if np.any(union):mins=min(mins,int(best[union].min()))
  if M%8==0:print('progress',M,'counts',counts,'failures',len(failed),'min',mins,'sec',round(time.time()-starttime,1),flush=True)
 print('RESULT',counts,'failures',len(failed),'first',failed[:12],'min',mins,'elapsed',time.time()-starttime,flush=True)
 if failed: sys.exit(1)
if __name__=='__main__':
 run(int(sys.argv[1]) if len(sys.argv)>1 else N,int(sys.argv[2]) if len(sys.argv)>2 else 2*N)

```
