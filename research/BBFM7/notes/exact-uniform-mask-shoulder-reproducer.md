# Reproducer for exact-uniform-mask-shoulder

This is a finite integer/rational certificate for the coarse envelopes
and linear inequalities in the companion proof note. It does not
numerically enumerate the infinitely many source rows in the theorem.
The analytic lifting is a mathematical argument, not yet Lean-verified.

## Rounding proof

Let S=2^512 and let the literal recurrence have exact masses
W_m=J_m W_(m-1)+2^(2m) W_floor(m/2), J_m=2 lowbit(m).
The vectors in the program represent nonnegative lower probabilities
in units 1/S. The initial vector is exact. A geometric convolution
uses the exact integer sliding sum followed by multiplication by
floor(S W_(m-1)/W_m) and downward rounding. The refined term uses
the rounded-down normalized binomial vector, exact carry-free packed
multiplication, downward rounding after division by S and after
multiplication by floor(S 2^(2m) W_floor(m/2)/W_m).
The packed digits have 1088 bits, exceeding 1024+ceil(log2(20461))
even for unnormalized sums of products. Both resulting lower arrays
are added. All operations preserve coordinatewise lower bounds.

For m<=1023, the degree D=2 sum_i floor(m/2^i)*2^i<=20460.
The L1 deficit introduced at one step, apart from the incoming
weighted deficits, is bounded by
(J_m+(2m+1)+3(D+1)+1)/S<2^18/S.
Since the two exact recurrence weights sum to one, induction gives
total deficit <=m*2^18/S<2^28/S.
A prefix Q_(M,a) with M-a<=32 adds at most 32(D+1)/S for the
successive uniform convolutions. Its deficit is <2^29/S.

The tilt is y=num/65536, selected by a floating-point search ONLY
to choose a rational input; its required inequalities are checked
by exact integers. The power sequence is rounded downward after
each multiplication by y; its j-th error is <=j/S. The tilted
lower probability arrays are again rounded downward after products.
Thus the unnormalized tilted deficit is <2^30/S. The actual program
checks the lower tilted mass Z/S>=2^(-400). Dividing both exact and
lower arrays by their respective masses changes the normalized
array by L1 <=2*(2^30/S)/2^(-400)=2^(-81).
Final downward rounding to Q=2^56 gives coordinate error <2/Q.
For the Bernstein control inputs p_j*y^d, d=-3..2, the additional
downward rounding gives error <4/Q since y^(-3)<3/2.
The program bounds each scaled control error by 1/10^6 using the
absolute sums of the exact control weights, then encloses it with
two units of outward slack in the 10^6 grid. These enclosures also
cover zero padding. For the weighted backward differences, the
errors in Q units are bounded by 2,4,8 for h=0,1,2 respectively.

The program's floating-point discriminant/root calculations merely
propose a conservative interval on the rational score grid.
Every accepted endpoint is checked in exact signed 128-bit integer
arithmetic against the outward-rounded quadratic inequality.
Its leading coefficient is positive. Convexity therefore certifies
every rational or real score between the two endpoints, regardless
of how the candidates were chosen. Intersection across the six
Bernstein controls, every cutoff and every shifted cell proves the
whole real-interval inequalities, not just a point sample.

## Executed finite checks

Compile the following program with g++ -O3 -std=c++17, linking
-lgmpxx -lgmp. All arithmetic checks passed on the complete range
M=512..1023. The original execution was split into ranges (some
long commands timed out; every missing suffix was subsequently
completed). The union of completed per-M output lines was checked
for all 512 unique M, with no omissions. The exact aggregate:
- 77,609,268 control triples;
- 262,144 target cells;
- minimum integer score-width 674/1000 at M=539;
- minimum density lower bound 71681/10^6 at M=543;
- maximum global difference upper bounds
  1262075/10^6, 16478484/10^6, 215517359/10^6;
- minimum tilt numerator 63914 (denominator 65536).

Use any partition of [512,1023] into inclusive start/end arguments.
The code prints a line only after all checks for that row complete.
The tightened assertions below are implied by the observed exact
outputs. They do not change the tested arithmetic.

```cpp
#include <gmpxx.h>
#include <vector>
#include <deque>
#include <cmath>
#include <cstdio>
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <array>
using namespace std;
using I=mpz_class; using V=vector<I>; using J=__int128_t;
constexpr int N=512, P=512, DIG=17, QP=56, RMAX=1023, SCL=1000000, AS=1000;
I SCALE=I(1)<<P; const uint64_t Q=1ULL<<QP;
int lowbit(int m){return m&-m;}
int degree(int m){int c=0;for(int w=1;w<=m;w*=2)c+=(m/w)*w;return 2*c;}
I pack(const V& v,int stretch=1){
 vector<uint64_t> a((v.size()*stretch-stretch+1)*DIG);
 for(size_t i=0;i<v.size();i++){size_t count=0;
  mpz_export(a.data()+i*stretch*DIG,&count,-1,sizeof(uint64_t),0,0,v[i].get_mpz_t());
  assert(count<=DIG);}
 I x;mpz_import(x.get_mpz_t(),a.size(),-1,sizeof(uint64_t),0,0,a.data());return x;
}
V unpack(const I& x,int d){
 vector<uint64_t> a((d+1)*DIG);size_t c=0;
 mpz_export(a.data(),&c,-1,sizeof(uint64_t),0,0,x.get_mpz_t());
 assert(c<=a.size());V v(d+1);
 for(int i=0;i<=d;i++)mpz_import(v[i].get_mpz_t(),DIG,-1,sizeof(uint64_t),0,0,a.data()+i*DIG);
 return v;
}
V slide(const V& v,int m,bool norm){
 int Jm=2*lowbit(m),d=v.size()+2*(Jm-1);V out(d);I s[2];
 int l=__builtin_ctz((unsigned)Jm);
 for(int k=0;k<d;k++){
  if(k<(int)v.size())s[k&1]+=v[k];
  int i=k-2*Jm;if(i>=0&&i<(int)v.size())s[k&1]-=v[i];
  assert(s[k&1]>=0);out[k]=s[k&1];if(norm)out[k]>>=l;
 }return out;
}
int chooseint(int n,int k){int r=1;for(int i=1;i<=k;i++)r=r*(n-i+1)/i;return r;}
int ipow(int a,int b){int r=1;while(b--)r*=a;return r;}
int BA[6][6],BD[6][6],BE[6][6];
void init(){
 for(int d=-3;d<=2;d++){int *a=BA[d+3];
  for(int i=0;i<6;i++)for(int v=0;v<=d+3;v++)
   a[i]+=(v%2?-1:1)*chooseint(6,v)*ipow(d+3-v,5-i)*ipow(d+4-v,i);
  for(int i=0;i<6;i++){
   BD[d+3][i]=(i?i*(a[i]-a[i-1]):0)+(i<5?(5-i)*(a[i+1]-a[i]):0);
   for(int j=max(0,i-2);j<=min(i,3);j++)
    BE[d+3][i]+=20*chooseint(3,j)*chooseint(2,i-j)/chooseint(5,i)*(a[j+2]-2*a[j+1]+a[j]);
  }
 }
}
// Coarse tilt selection is exploratory; all certificates below are exact.
int getnum(int m){
 long double lo=0,hi=16;
 for(int i=0;i<40;i++){
  long double t=(lo+hi)/2,d=0;
  for(int w=1;w<=m;w*=2)d+=(long double)(m/w)*w/N*tanhl(t*w/(2*N));
  if(d<4.35L)lo=t;else hi=t;
 }return llroundl(65536*expl(-(lo+hi)/(2*N)));
}
long long floordiv(J a,J b){assert(b>0);return (long long)(a>=0?a/b:-((-a+b-1)/b));}
long long ceildiv(J a,J b){return -floordiv(-a,b);}
struct Cert {
 int M,num,R,rlo,rhi,c;vector<int> lo,hi;vector<I> power;
 long long minB=1LL<<60;long long maxD[3]={};
 int minWidth=1000000;long long controls=0;bool ok=true;
};
Cert makecert(int m){
 Cert t;t.M=m;t.num=getnum(m);
 assert(40LL*t.num>=39LL*65536);
 assert((long long)N*(65536-t.num)<=14LL*t.num);
 t.R=0;while(25LL*t.R*t.R<(long long)m*N)t.R++;
 t.rlo=-5*N-t.R-1;t.rhi=-4*N+t.R+1;t.c=degree(m)/2;
 t.lo.assign(t.rhi-t.rlo+1,0);t.hi.assign(t.lo.size(),32000);
 t.power.resize(2*t.c+1);t.power[0]=SCALE;
 for(int i=1;i<=2*t.c;i++)t.power[i]=(t.power[i-1]*t.num)>>16;
 return t;
}
void process(Cert& t,const V& p,int cap){
 int M=t.M,num=t.num;assert((int)p.size()==2*t.c+1);
 V tilted(p.size());I Z=0;
 for(size_t j=0;j<p.size();j++){tilted[j]=(p[j]*t.power[j])>>P;Z+=tilted[j];}
 assert(Z>=(I(1)<<112));vector<uint64_t> q(p.size());
 for(size_t j=0;j<q.size();j++){I x=(tilted[j]<<QP)/Z;q[j]=x.get_ui();assert(q[j]<=Q);}
 // Actual coordinate error < 2/Q.
 for(int j=0;j<(int)q.size()+2;j++){
  J a=j<(int)q.size()?q[j]:0,b=j>=1&&j-1<(int)q.size()?q[j-1]:0,
    c=j>=2&&j-2<(int)q.size()?q[j-2]:0;
  J d1=65536*a-num*b,d2=(J)65536*65536*a-2*(J)65536*num*b+(J)num*num*c;
  auto ab=[](J x){return x>=0?x:-x;};
  if(ab(d2)+8*(J)65536*65536>=((J)1<<79)){t.ok=false;return;}
  long long u0=ceildiv((a+2)*N*SCL,Q),
    u1=ceildiv((ab(d1)+4*65536LL)*N*N*SCL,(J)Q*65536),
    u2=ceildiv((ab(d2)+8*(J)65536*65536)*N*N*N*SCL,(J)Q*65536*65536);
  t.maxD[0]=max(t.maxD[0],u0);t.maxD[1]=max(t.maxD[1],u1);t.maxD[2]=max(t.maxD[2],u2);
  if(u0>1300000LL||u1>17LL*SCL||u2>216LL*SCL){
   fprintf(stderr,"global bound fail M=%d cap=%d j=%d %lld %lld %lld\n",M,cap,j,u0,u1,u2);
   t.ok=false;
  }
 }
 // Rational y^d times q_j, rounded down, error < 4/Q.
 int64_t yp[6],yd[6];
 for(int d=-3;d<=2;d++){
  yp[d+3]=yd[d+3]=1;
  for(int j=0;j<abs(d);j++){yp[d+3]*=d<0?65536:num;yd[d+3]*=d<0?num:65536;}
 }
 for(int r=t.rlo;r<=t.rhi;r++){
  uint64_t v[6];
  for(int d=-3;d<=2;d++){
   int j=t.c+r-d;v[d+3]=j<0||j>2*t.c?0:(J)q[j]*yp[d+3]/yd[d+3];
  }
  int off=r-t.rlo;
  for(int i=0;i<6;i++){
   J A=0,D=0,E=0;
   for(int d=0;d<6;d++){A+=(J)v[d]*BA[d][i];D+=(J)v[d]*BD[d][i];E+=(J)v[d]*BE[d][i];}
   long long b=ceildiv(A*N*SCL,(J)120*Q)+2,bl=floordiv(A*N*SCL,(J)120*Q)-2;
   long long d=floordiv(D*N*N*SCL,(J)120*Q)-2,e=ceildiv(E*N*N*N*SCL,(J)120*Q)+2;
   t.controls++;t.minB=min(t.minB,bl);
   if(bl<70000){t.ok=false;return;}
   // For slope a>=0 use the worst endpoints; margin kappa=1/2.
   auto f=[&](int s)->J{return 2*(J)b*s*s-4*(J)d*s*AS+(2*(J)e+b)*AS*AS;};
   long double disc=(long double)d*d-(long double)b*(e+b/2.L);
   if(disc<0){t.ok=false;return;}
   long double sq=sqrtl(disc);
   int l=max(0,(int)ceill((d-sq)*AS/b)+1),h=min(32000,(int)floorl((d+sq)*AS/b)-1);
   while(l<=h&&f(l)>0)l++;
   while(l<=h&&f(h)>0)h--;
   if(l>h){t.ok=false;return;}
   t.lo[off]=max(t.lo[off],l);t.hi[off]=min(t.hi[off],h);
  }
 }
}
int main(int argc,char**argv){
 int start=argc>1?atoi(argv[1]):N,end=argc>2?atoi(argv[2]):RMAX;
 assert(N<=start&&start<=end&&end<=RMAX);init();
 for(int i=0;i<6;i++){
  long long a=0,b=0,c=0;
  for(int d=0;d<6;d++){a+=abs(BA[d][i]);b+=abs(BD[d][i]);c+=abs(BE[d][i]);}
  assert((J)4*a*N*SCL<120*(J)Q);
  assert((J)4*b*N*N*SCL<120*(J)Q);
  assert((J)4*c*N*N*N*SCL<120*(J)Q);
 }
 vector<I> mass(end+1);mass[0]=1;
 vector<V> rows(end/2+1);rows[0]={SCALE};V prev={SCALE};
 deque<pair<int,V>> prefixes;
 long long ct=0;int minWidth=1000000,minAt=-1;long long minB=1LL<<60,maxD[3]={};
 for(int m=1;m<=end;m++){
  int jm=2*lowbit(m);I wb=mass[m/2]<<(2*m);mass[m]=jm*mass[m-1]+wb;
  I aw=(mass[m-1]<<P)/mass[m],bw=(wb<<P)/mass[m];
  V bin(2*m+1);I c=1;
  for(int k=0;k<=2*m;k++){bin[k]=(c<<P)>>(2*m);if(k<2*m){c*=2*m-k;c/=k+1;}}
  V B=unpack(pack(rows[m/2],2)*pack(bin),degree(m));V A=slide(prev,m,false);
  assert(A.size()==B.size());V cur(B.size());
  for(size_t k=0;k<cur.size();k++){B[k]>>=P;cur[k]=((A[k]*aw)>>P)+((B[k]*bw)>>P);}
  if(m<=end/2)rows[m]=cur;prev=cur;
  if(m>=start-32){
   while(!prefixes.empty()&&prefixes.front().first<m-32)prefixes.pop_front();
   for(auto& pr:prefixes)pr.second=slide(pr.second,m,true);
   prefixes.emplace_back(m,cur);
  }
  if(m>=start){
   assert(prefixes.size()==33);auto cert=makecert(m);
   for(auto& pr:prefixes){process(cert,pr.second,pr.first);if(!cert.ok)return 2;}
   for(int r=-5*N;r<-4*N;r++){
    int l=0,h=32000;
    for(int j=r-cert.R-1;j<=r+cert.R+1;j++){l=max(l,cert.lo[j-cert.rlo]);h=min(h,cert.hi[j-cert.rlo]);}
    cert.minWidth=min(cert.minWidth,h-l);
    if(l>h){fprintf(stderr,"window fail m=%d r=%d l=%d h=%d\n",m,r,l,h);return 3;}
   }
   ct+=cert.controls;minB=min(minB,cert.minB);
   for(int r=0;r<3;r++)maxD[r]=max(maxD[r],cert.maxD[r]);
   if(cert.minWidth<minWidth){minWidth=cert.minWidth;minAt=m;}
   printf("M=%d y=%d R=%d width=%d minB=%lld maxD=%lld,%lld,%lld\n",m,cert.num,cert.R,cert.minWidth,cert.minB,cert.maxD[0],cert.maxD[1],cert.maxD[2]);fflush(stdout);
  }
 }
 printf("TOTAL %d..%d controls=%lld width=%d at %d minB=%lld maxD=%lld,%lld,%lld\n",start,end,ct,minWidth,minAt,minB,maxD[0],maxD[1],maxD[2]);
}
```

## Exact analytic scalar budget

The following Python 3 code was executed using exact Fractions.
All assertions passed. The decimal printout is display only.

```python
from fractions import Fraction as F
from math import factorial
N=512; H=2**17; a=F(501,1000); r=F(19,10); G=(1-a)/(1-a*r); x=2*N
bad1=x**3*G**3/r**65
bad2=(2*x)**3*G**3/r**129
ratio=8/r**128
assert ratio<F(1,2) and bad1+2*bad2<F(1,10**6)
assert F(1190,32)**2*F(1024**2,N**3*1023)<F(11,100)**2
assert F(16*N*N,425*(N+1))*F(89,100)**2>15
assert sum(F(15**j,factorial(j)) for j in range(50))>3000000
assert F(39,40)**4>F(9,10) and F(40,39)**7<F(6,5)
M2=432; M3=M2*1024; M4=M3*1024; M5=M4*1024
E0=F(M2,4*H**2)+F(M4,30*H**4)
E1=F(5*M3,12*H**2)+F(M5,30*H**4)
E2=F(M4,3*H**2)+F(M5,15*H**3)
assert -F(7,400)+E2+64*E1+(1024+F(1,4))*E0<-F(7,1000)
assert F(9,10)*(F(7,100)-E0)>F(62,1000)
assert F(9,10)*F(7,1000)*(1-F(1,1500000)-F(1,10**6))>F(4000,1500000)+F(9,10**6)+F(1,10**5)
assert F(6,5)*(216+64*17+(1024+F(1,4))*F(13,10))<4000
assert F(6,5)*17+F(4,10**6)<21
assert F(6,5)*216+F(8,10**6)<260
assert F(62,1000)*(1-F(1,1500000)-F(1,10**6))>F(3,50)+F(1,10**8)
assert F(260*50,3)**2/(4*H**2)<F(1,100)
assert (4*H-1)*F(6,25)>350**2
assert F(32*3**12*factorial(12),H**7)<F(1,10**8)
print('passed:',float(bad1+2*bad2),*(float(x) for x in (E0,E1,E2)))
```

Output:
```text
passed: 9.115536108472571e-07 6.286478537731454e-09 1.0728888446465134e-05 0.00880279541015625
```

No local Lean/Lake/gh; the finite integer and analytic certificate
still requires independent source-level Lean formalization.
