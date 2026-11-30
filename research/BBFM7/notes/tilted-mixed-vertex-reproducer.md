# Exact reproducer: tilted mixed vertex certificate

Companion to [tilted-mixed-vertex-certificate.md](tilted-mixed-vertex-certificate.md). All assertion decisions are integer or rational, not floating point. Decimal output is only diagnostic. The first program evaluates the analytic scalar error budget; the second covers the exact coarse rows. Copy the code blocks into temporary Python files (no change to protected scripts required). The optional GMP acceleration only performs exact integer multiplication; ordinary Python integers give the same result. These computations are not a Lean proof.

## Scalar budget

```python
from fractions import Fraction as F
from math import comb,factorial
N=128;H=2**20;T=256;D=F(1,N); beta=F(197,50)
norms=[F(151,100),F(352,100),F(1087,100),F(4088,100),F(17878,100),F(8852,10)]
acc=[0]*3; scale=10**15
for j in range(T*64):
 a=F(j,64);b=F(j+1,64)
 E=min([F(1)]+[norms[r-1]*(F(6,5)/a)**r for r in range(1,7)]) if j else F(1)
 L=(F(81,100)*D**2+F(1,2*H)+F(1,4*H**2))*(b*b+2*beta*b)+D**3*F(2,21)*((beta*beta+b*b)**2+beta**4)
 for r in range(3):
  v=(E*(L+(b*b/(6*H**2) if r else 0))+F(2,10**15))*b**r/64
  acc[r]+=-(-v.numerator*scale//v.denominator)
exp32=1/sum((F(32)**j/factorial(j) for j in range(120)),F(0))
exp46=1/sum((F(46)**j/factorial(j) for j in range(140)),F(0))
for r in range(3):
 tail=400*exp32*sum(comb(r,j)*T**(r-j)*factorial(j)*8**(j+1) for j in range(r+1))
 ref=exp46*sum(comb(r,j)*T**(r-j)*factorial(j)*3**(j+1) for j in range(r+1))
 alias=3*norms[-1]*16*68/F(384**(6-r))
 err=(F(acc[r],scale)+tail+ref+alias)/3+F(1,10**12)
 assert err+F(1,10**15)<[F(14,10000),F(51,10000),F(36,1000)][r]
 print(r,float(err))
assert 100*F(10,19)**65<F(1,10**15)
print('tail',float(100*F(10,19)**65))
```

## Coarse certificate

```python
from math import comb
from fractions import Fraction as F
import ctypes as C,ctypes.util,sys,time
N=128;S=10**30;WGT=10**100;DEN=120*S;SCALE=10**5
norms=[F(151,100),F(352,100),F(1087,100),F(4088,100),F(17878,100),F(8852,10)]
try:
 g=C.CDLL(ctypes.util.find_library('gmp'))
 class Z(C.Structure):_fields_=[('alloc',C.c_int),('size',C.c_int),('ptr',C.c_void_p)]
 init=g.__gmpz_init;init.argtypes=[C.POINTER(Z)]
 clear=g.__gmpz_clear;clear.argtypes=[C.POINTER(Z)]
 imp=g.__gmpz_import;imp.argtypes=[C.POINTER(Z),C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p]
 exp=g.__gmpz_export;exp.argtypes=[C.c_void_p,C.POINTER(C.c_size_t),C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.POINTER(Z)];exp.restype=C.c_void_p
 gm=g.__gmpz_mul;gm.argtypes=[C.POINTER(Z),C.POINTER(Z),C.POINTER(Z)]
 def mul(a,b):
  aa=a.to_bytes((a.bit_length()+7)//8,'little');bb=b.to_bytes((b.bit_length()+7)//8,'little');x,y,z=Z(),Z(),Z();init(C.byref(x));init(C.byref(y));init(C.byref(z))
  try:
   imp(C.byref(x),len(aa),-1,1,0,0,aa);imp(C.byref(y),len(bb),-1,1,0,0,bb);gm(C.byref(z),C.byref(x),C.byref(y));out=C.create_string_buffer(len(aa)+len(bb));n=C.c_size_t();exp(out,C.byref(n),-1,1,0,0,C.byref(z));return int.from_bytes(out.raw[:n.value],'little')
  finally:clear(C.byref(x));clear(C.byref(y));clear(C.byref(z))
except Exception:
 def mul(a,b):return a*b

def pack(a,w,step=1):return int.from_bytes(b''.join(x.to_bytes(w,'little')+b'\0'*(step-1)*w for x in a),'little')
def unpack(a,w,n):
 b=a.to_bytes(w*n,'little');return [int.from_bytes(b[i:i+w],'little') for i in range(0,len(b),w)]
def jump(a,L,bits):
 for j in range(L.bit_length()-1):a+=a<<(2*bits*(1<<j))
 return a
weights=[WGT]
for i in range(6000):weights.append(32*weights[-1]//33)
assert weights[-1]>10**15

def tilt(v):
 a=[p*w for p,w in zip(v,reversed(weights[:len(v)]))];z=sum(a);sv=sum(v)
 assert 66*sv*10**35<z
 return [p*S//z for p in a]

def run(start=N,stop=2*N):
 P=[[1]];mass=[1]
 for m in range(1,stop):
  L=2*(m&-m);h=m//2;t=L*mass[-1]+(1<<(2*m))*mass[h];w=(t.bit_length()+7)//8;bits=8*w
  a=jump(pack(P[-1],w),L,bits);b=mul(pack([comb(2*m,j) for j in range(2*m+1)],w),pack(P[h],w,2));d=2*m+2*(len(P[h])-1)+1;p=unpack(a+b,w,d);assert sum(p)==t;P.append(p);mass.append(t)
 W=[]
 for d in range(-3,3):
  a=[sum((-1)**j*comb(6,j)*(d+3-j)**(5-i)*(d+4-j)**i for j in range(d+4)) for i in range(6)]
  b=[(i*(a[i]-a[i-1]) if i else 0)+((5-i)*(a[i+1]-a[i]) if i<5 else 0) for i in range(6)]
  c3=[20*(a[j+2]-2*a[j+1]+a[j]) for j in range(4)];c=[sum(comb(3,j)*comb(2,i-j)*c3[j] for j in range(4) if 0<=i-j<=2)//comb(5,i) for i in range(6)]
  assert all(sum(comb(3,j)*comb(2,i-j)*c3[j] for j in range(4) if 0<=i-j<=2)%comb(5,i)==0 for i in range(6));W.append([a,b,c])
 W=[[[W[5-j][r][i]*N**(r+1) for j in range(6)] for r in range(3)] for i in range(6)]
 assert max(sum(abs(w) for w in v) for a in W for v in a)*2*10**15<DEN
 errs=[DEN*14//10000,DEN*51//10000,DEN*36//1000];counts=[0,0,0];smallest=None;maxscore=0;maxsecond=0;t0=time.time()
 for m in range(start,stop):
  D=len(P[m]);center=D//2+m;begin=3*N;end=4*N;size=end-begin
  M=mass[m]*(1<<(2*m));w=(M.bit_length()+7)//8;bits=8*w;binpack=pack([comb(2*m,j) for j in range(2*m+1)],w)
  lower=[10**12]*size;upper=[-10**12]*size;cur=[10**18]*size;second=[0]*size;boxes=[[] for _ in range(size)]
  for lag in range(33):
   a=m-lag;p=pack(P[a],w)
   for i in range(a+1,m+1):p=jump(p,2*(i&-i),bits)
   v=unpack(p,w,D);sv=sum(v);assert sv>0;dv=tilt(v)
   for r,Cn in enumerate(norms,1):
    dv=[dv[0]]+[b-a for a,b in zip(dv,dv[1:])]+[-dv[-1]]
    lhs=(N**r*sum(abs(x) for x in dv)+(2*N)**r*(D+1))*Cn.denominator
    assert lhs<=S*Cn.numerator,(m,lag,r);counts[0]+=1
   q=unpack(mul(p,binpack),w,D+2*m);assert sum(q)==sv*(1<<(2*m));q=tilt(q)[center-2+begin:center+end+3]
   for ii in range(size):
    vals=q[ii:ii+6]
    for co in W:
     b,d,s=[sum(x*y for x,y in zip(vals,ww)) for ww in co];blo,bhi=b-errs[0],b+errs[0];dlo,dhi=-d-errs[1],-d+errs[1];shi=s+errs[2]
     assert 100*blo>9*DEN,(m,lag,ii,blo)
     l=SCALE*dlo//(bhi if dlo>=0 else blo);u=-(-SCALE*dhi//(blo if dhi>=0 else bhi));z=-(-SCALE*shi//(blo if shi>=0 else bhi));ww=-(-SCALE*(abs(s)+errs[2])//blo)
     lower[ii]=min(lower[ii],l);upper[ii]=max(upper[ii],u);cur[ii]=min(cur[ii],(0 if l<=0<=u else min(l*l,u*u))-z*SCALE);second[ii]=max(second[ii],ww);boxes[ii].append((l,u,z));counts[1]+=1
  for ii in range(size):
   margin=min(-x*x+4*a*x-2*a*a-z*SCALE for l,u,z in boxes[ii] for a in [lower[ii],upper[ii]] for x in [l,u])
   assert 100*margin>=SCALE*SCALE,(m,ii,margin);assert max(abs(lower[ii]),abs(upper[ii]))<=10*SCALE;assert second[ii]<=100*SCALE
   if smallest is None or margin<smallest[0]:smallest=(margin,m,ii+begin,lower[ii],upper[ii],cur[ii]);maxscore=max(maxscore,abs(lower[ii]),abs(upper[ii]));maxsecond=max(maxsecond,second[ii]);counts[2]+=1
   else:maxscore=max(maxscore,abs(lower[ii]),abs(upper[ii]));maxsecond=max(maxsecond,second[ii]);counts[2]+=1
  if m%8==0:print('progress',m,counts,smallest,maxscore,maxsecond,time.time()-t0,flush=True)
 print('RESULT',counts,smallest,maxscore,maxsecond,time.time()-t0,flush=True)
if __name__=='__main__':run(*(int(x) for x in sys.argv[1:]))
```

Run the second program with inclusive start/exclusive stop arguments, e.g. `python cert.py 128 160`, `160 192`, `192 217`, `217 224`, `224 241`, `241 256`. Original execution split the final two ranges after timeouts; the union covers every coarse row. Expected totals: 25,344 norm checks, 3,244,032 controls and 16,384 intervals (four corner evaluations per control). The minimum integer margin is 523495623 at M=135, knot 511 on scale 10^10. Every interval passed margin >=1/100. The executed scalar calculation printed 0.0013784095874127026, 0.005040179716658308, 0.03581657700375178, all strictly within the chosen error budgets. The displayed scalar reproducer turns these inequalities (including 10^-15 control slack) into assertions.
