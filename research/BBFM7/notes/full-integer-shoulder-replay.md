# Full exact-integer direct-source shoulder replay

Refs #1, #273, #280, #277, #286, #298, #208, #281, #282, #295, #299.
Parent: CI-passing #286 ffda148abad92730ad6e14b140de6f06e2d545c5.
Status: complete independent outward-rounded integer arithmetic diagnostic,
new uniform analytical tail payment and uncompiled Lean candidate.
Not a completed source-linked Lean certificate or a terminal proof.

## 1. Full experiment

For m>=2048, N in [128,512], shift=3, root deletion q=0, evaluate
all 64 mantissa cells and 24 N cells from #286, with 320 beta cells
on [0,8]. Each bound is an integer endpoint on the 2^-80 lattice.
No floating-point operations, MPFR calls or approximate sign tests in
the executable. Exp/log/atan/sin/cos use finite series, rational
remainder bounds, range reduction, monotonicity/Lipschitz bounds;
sqrt uses integer square roots. Integer powers are computed by squaring.
All reciprocals reject an interval containing zero. The phase/lag
envelope formulas are the analytical candidates from #286/#160, not
newly proved here. Share phase boxes across N for each u cell.

Compare the endpoint quadrature of #286 against the signed integrated
polynomial quadrature of #298 on *identical phase lower bounds*. Results:

- 1536/1536 parameter cells, 491520 frequency cells, failures 0 for both methods.
- Exact new numerator >= exact old numerator in all 1536 rows.
- Smallest new raw numerator = 37405882501968799141, denominator 2^80
  (u index 16, N=488..512).
- Worst scaled new lower bound: u index 39, N=128..136,
  numerator 70133414798573158638; scaled by 128^(3/2)/2^80,
  approximately 0.08401179937513793.
- Worst scaled old lower bound approximately 0.03606216481784791,
  matching the previous #286 diagnostic to displayed precision.
- All 1536 new numerators pass the stronger exact squared comparison
  c^2*Nlo^3*200^2 > 9*2^160 with c>0, not just nonnegative sign.
  Density was deliberately not tested because direct-source LC does
  not require the density margin in #298.
- All 1536 satisfy c*10^11 > 2*2^80. Thus even subtracting an extra
  rational 2/10^11 from the already conservative lower endpoint leaves
  the integral positive. This is enough for the replacement tail below.
- A separate pilot at half the original frequency mesh (160 cells,
  u index 0, all 24 N cells) had 4 nonpositive integrated lower bounds.
  Do not claim a reduced frequency mesh.
- Parallel replay on four processes finished in about 85 seconds.
  Full raw output SHA256 (ordered by u, then N):
  6e908b819c705de2a29deb297706cc94c3f7ef59e9a9388aaff7c47937f861af.

All comparisons above are integer comparisons; displayed scaled values
are merely explanatory float formatting. The old and new minima need
not occur in the same parameter cell. These are lower bounds for the
candidate formula, not exact values of the true curvature.

## 2. Remove transcendental tail replay

Let F(beta) be the scaled signed curvature integrand. From the low-angle
pointwise envelope on beta>=8, use
  4 beta^2 exp(-3 N beta/20) <= (8/2^128) exp(-beta).
Indeed beta^2 <= 2 exp(beta) by the nonnegative exponential series;
N>=128 implies 3N/20>=18, so
beta-3N beta/20 <= -128-beta. Also exp(-128)<=2^-128.
The integral of exp(-beta) on [8,s] is <=1. Hence the low-arc weighted
tail is <=1/10^11, independently of N, lambda and the row.
For the high arc, the pointwise normalized envelope 2 exp(-m/30),
the beta^2 weight and total beta endpoint <=m yield at most
2*m^3*exp(-m/30)<1/10^11 by the CI-passing high_tail_scalar_2048.
Thus the entire scaled tail has the rational payment 2/10^11.
If the low arc is empty use s=8. No numerical tail exp, sqrt, or
incomplete Gamma calculation remains. The new Lean module
BBFM7UniformShoulderTail.lean proves candidates for these integral
inequalities and a phase_tail_lower endpoint taking the pointwise
phase bounds explicitly.

For the literal source, connect the already verified #286
source_small_angle_through_half to the low phase bound by normalization
and #208 phase_eval. The required high arc at m>=2048 remains a
separate source theorem (see #282; do not substitute the older
m>=8192 high arc without checking its hypotheses). This module does
not prove either pointwise phase estimate. The #298 final source LC
checker also needs verified whole-cell phase bounds. In particular
the integer output cannot be imported as trusted integral witnesses.

## 3. Reproduce

Save the following program as replay.cpp (the original file SHA256
b2207adc16357f657228c978bae05d8261e46ad75db580da2e9f2adddf06e8c6;
whitespace differences in this note do not affect the program).
Compile and run:

```sh
g++ -O3 -std=c++20 -Wall replay.cpp -lgmpxx -lgmp -o replay
for i in 0 1 2 3; do
  ./replay 2048 128 $((16*i)) $((16*(i+1))) > full$i.csv &
done
wait
cat full0.csv full1.csv full2.csv full3.csv > full.csv
python3 - <<'PY'
import csv, hashlib
r = [list(map(int,x)) for x in csv.reader(open('full.csv'))]
Q = 2**80
assert len(r)==len({tuple(x[:3]) for x in r})==1536
assert all(c>0 and old>0 and c>=old for _,_,_,c,old in r)
assert all(c*c*n**3*200**2>9*Q*Q for _,n,_,c,_ in r)
assert all(c*10**11>2*Q for _,_,_,c,_ in r)
print(min(x[3] for x in r))
print(min(x[3]/Q*x[1]**1.5 for x in r))
print(min(x[4]/Q*x[1]**1.5 for x in r))
print(hashlib.sha256(open('full.csv','rb').read()).hexdigest())
PY
```

Pilot: `./replay 2048 64 0 1`.

```cpp
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using Z=mpz_class;
const Z Q=Z(1)<<80;
Z fl(const Z&a,const Z&b){Z z;mpz_fdiv_q(z.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return z;}
Z ce(const Z&a,const Z&b){Z z;mpz_cdiv_q(z.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return z;}
Z mn(const Z&a,const Z&b){return a<b?a:b;} Z mx(const Z&a,const Z&b){return a>b?a:b;}
Z absz(const Z&a){return a<0?Z(-a):a;}
struct I{Z l,h;I():l(0),h(0){} I(Z a,Z b):l(std::move(a)),h(std::move(b)){assert(l<=h);} explicit I(Z a):l(a),h(a){} };
I C(long n,long d=1){return I(fl(Z(n)*Q,Z(d)),ce(Z(n)*Q,Z(d)));}
I R(const Z&n,const Z&d){return I(fl(n*Q,d),ce(n*Q,d));}
I low(const I&a){return I(a.l);} I high(const I&a){return I(a.h);} I operator+(const I&a,const I&b){return I(a.l+b.l,a.h+b.h);} I operator-(const I&a){return I(-a.h,-a.l);} I operator-(const I&a,const I&b){return I(a.l-b.h,a.h-b.l);}
I operator*(const I&a,const I&b){Z p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;return I(fl(mn(mn(p,q),mn(r,s)),Q),ce(mx(mx(p,q),mx(r,s)),Q));}
I operator/(const I&a,const I&b){assert(b.l*b.h>0);return a*I(fl(Q*Q,b.h),ce(Q*Q,b.l));}
I divint(const I&a,long b){assert(b>0);return I(fl(a.l,Z(b)),ce(a.h,Z(b)));}
I scale(const I&a,int k){if(k>=0)return I(a.l<<k,a.h<<k);return I(fl(a.l,Z(1)<<-k),ce(a.h,Z(1)<<-k));}
I sq(const I&a){Z p=a.l*a.l,q=a.h*a.h;return I(a.l<=0&&a.h>=0?Z(0):fl(mn(p,q),Q),ce(mx(p,q),Q));}
I pos(const I&a){return I(mx(0,a.l),mx(0,a.h));} I cap(const I&a,const Z&l,const Z&h){return I(mx(a.l,l),mn(a.h,h));}
I widen(const I&a,const Z&e){assert(e>=0);return I(a.l-e,a.h+e);} I absup(const I&a){return I(mx(absz(a.l),absz(a.h)));}
I sqrtI(const I&a){assert(a.l>=0);Z l,h,x=a.l*Q,y=a.h*Q;mpz_sqrt(l.get_mpz_t(),x.get_mpz_t());mpz_sqrt(h.get_mpz_t(),y.get_mpz_t());if(h*h<y)++h;return I(l,h);}
I powI(I a,unsigned n){I r=C(1);while(n){if(n&1)r=r*a;n>>=1;if(n)a=sq(a);}return r;}
Z fact(unsigned n){Z r;mpz_fac_ui(r.get_mpz_t(),n);return r;}
I expPt(const Z&q){if(q<=-128*Q)return I(0,1);int k=0;I x(q);while(absup(x).h>Q/8){++k;x=scale(I(q),-k);}I t=C(1),s=t;for(int n=1;n<=20;++n){t=divint(t*x,n);s=s+t;}Z e=(C(2)*powI(absup(x),21)/I(fact(21)*Q)).h;s=pos(widen(s,e));for(int j=0;j<k;++j)s=sq(s);return s;}
I Exp(const I&a){return I(expPt(a.l).l,expPt(a.h).h);}
I oddSeries(const I&r,int sign){I r2=C(sign)*sq(r),t=r,s=C(0);for(int i=0;i<40;++i){s=s+divint(t,2*i+1);t=t*r2;}I a=absup(r);assert(a.h<Q);Z e=(powI(a,81)/(C(1)-sq(a))).h;return widen(s,e);}
I logSer(const I&x){return C(2)*oddSeries((x-C(1))/(x+C(1)),1);}
const I LOG2=logSer(C(2));
I logPt(const Z&q){assert(q>0);int k=int(mpz_sizeinbase(q.get_mpz_t(),2))-81;I x=scale(I(q),-k);assert(x.l>=Q&&x.h<=2*Q);return logSer(x)+C(k)*LOG2;}
I Log(const I&a){return I(logPt(a.l).l,logPt(a.h).h);}
std::pair<I,I> trigPt(const Z&q){int k=0;I x(q);while(absup(x).h>Q/4){++k;x=scale(I(q),-k);}I c=C(1),ct=c,s=x,st=x,xx=-sq(x);for(int i=1;i<12;++i){ct=divint(ct*xx,(2*i-1)*2*i);st=divint(st*xx,2*i*(2*i+1));c=c+ct;s=s+st;}Z e=(C(2)*powI(absup(x),23)/I(fact(23)*Q)).h;c=widen(c,e);s=widen(s,e);for(int i=0;i<k;++i){I ns=cap(C(2)*s*c,-Q,Q),nc=cap(C(2)*sq(c)-C(1),-Q,Q);s=ns;c=nc;}return {c,s};}
I Sin(const I&x){if(x.l>=0&&x.h<=3*Q/2)return I(trigPt(x.l).second.l,trigPt(x.h).second.h);Z c=fl(x.l+x.h,2);return cap(widen(trigPt(c).second,mx(c-x.l,x.h-c)),-Q,Q);}
I Cos(const I&x){if(x.l>=0&&x.h<=3*Q)return I(trigPt(x.h).first.l,trigPt(x.l).first.h);Z c=fl(x.l+x.h,2);return cap(widen(trigPt(c).first,mx(c-x.l,x.h-c)),-Q,Q);}
I atanPt(const Z&q){if(q<0)return -atanPt(-q);I x(q);int k=0;while(x.h>Q/2){x=x/(C(1)+sqrtI(C(1)+sq(x)));++k;}return scale(oddSeries(x,-1),k);}
I Atan(const I&x){return I(atanPt(x.l).l,atanPt(x.h).h);}
struct Level{I t,z,p,v,v2,r;}; struct Data{I al,b,l1,l2,R;};
Level level(const I&t){I z=Exp(-t),p=z/(C(1)+z),z2=sq(z),p2=z2/(C(1)+z2),v=cap(p*(C(1)-p),0,Q/4),v2=cap(p2*(C(1)-p2),0,Q/4);return {t,z,p,v,v2,cap(C(1)-C(2)*v,0,Q)};}
I arg(const I&z,const I&x){return Atan(z*Sin(x)/(C(1)+z*Cos(x)));}
Data data(const Level&a,const I&beta){I t=a.t,z=a.z,p=a.p,v=a.v,v2=a.v2,r=a.r,x=t*beta,z2=sq(z);I y1=cap(C(4)*v*sq(Sin(divint(x,2))),0,Q),y2=cap(C(4)*v2*sq(Sin(x)),0,Q);I m1(mx(sq((C(1)-z)/(C(1)+z)).l,(C(1)-y1).l),mn(Q,(C(1)-y1).h)),m2(mx(sq((C(1)-z2)/(C(1)+z2)).l,(C(1)-y2).l),mn(Q,(C(1)-y2).h));I l1=Log(y1.h<=Q/2?C(1)-y1:m1),l2=divint(Log(y2.h<=Q/2?C(1)-y2:m2),2);l1.h=mn(0,l1.h);l2.h=mn(0,l2.h);I R=r*sqrtI(m2)/m1,al,b;
if(x.h<=Q/2){I vh=v*pos(C(1)-C(2)*p),xx=sq(x);al=I(mx(0,(vh*(divint(x*xx,6)-divint(x*sq(xx),120))).l),(vh*x*xx/(C(6)*(C(1)-v*xx))).h);}else al=pos(p*x-arg(z,x));
if(x.h<=3*Q/2){I den=C(1)+sq(z2)+C(2)*z2*Cos(C(2)*x)+C(2)*z*(C(1)+z2)*Cos(x);if(den.l>0)b=Atan(C(2)*z*(C(1)-z2)*Sin(x)/den);else b=C(2)*arg(z,x)-arg(z2,C(2)*x);}else b=C(2)*arg(z,x)-arg(z2,C(2)*x);return {al,b,l1,l2,R};}
struct G{I mean,var;};
G geom(const Z&rh,int K){if(K<=0)return {C(0),C(0)};if(rh>=ce(99*Q,100))return {C(K),C(0)};I r(rh);if(K>=4096)return {r/(C(1)-r),r/sq(C(1)-r)};I pk=powI(r,K),mean=r*(C(1)-pk)/(C(1)-r),e2=r*(C(1)+r-(C(2*K+1)-C(2*K-1)*r)*pk)/sq(C(1)-r);return {mean,pos(e2-sq(mean))};}
constexpr int LEN=19;
struct Bounds{Z l,h;};
Bounds verify(const std::array<Level,LEN>&levels,const std::array<Data,LEN>&ds,const I&beta,const I&N,int minM){std::array<int,LEN>capK{};std::array<I,LEN>bp{};std::array<G,LEN>gs{};I h=C(3)*beta,minus,alo,ahi,base,loss,amin,amax,lag=C(4),lam=divint(N,minM);for(int i=0;i<LEN;++i){const auto&a=levels[i];const auto&d=ds[i];I K=N/a.t;int l=0,u=0;Z zl=fl(K.l,Q),zu=fl(K.h,Q);if(i>=10||a.t.l>=lam.h)l=std::max(0,(int)zl.get_si());u=std::max(0,(int)zu.get_si());capK[i]=u;bp[i]=I(mx(0,d.b.h));gs[i]=geom(d.R.h,u);ahi=ahi+C(2*u)*high(d.al);alo=alo+C(2*l)*low(d.al);minus=minus+C(u)*I(mx(0,-d.b.l));base=base+C(u)*low(d.l1);I ex= a.r.h>=Q?C(u):I(mn(Z(u)*Q,(high(a.r)/(C(1)-high(a.r))).h));lag=I(mn(Z(u)*Q,(divint(lag+C(1),2)+ex).h));loss=loss+lag*I(mn(0,(low(d.l2)-high(d.l1)).l));amin=amin+C(u)*I(mn(d.l1.l,d.l2.l));amax=amax+C(l)*I(mx(d.l1.h,d.l2.h));}
I lowAmp=-divint(N*sq(beta),4096)-C(1,1000000000000L);Z aL=Exp(I(mx((base+loss+lowAmp).l,(amin+lowAmp).l))).l,aU=mn(Q,Exp(high(amax)).h);Z hlo=(h-ahi-divint(N*beta*sq(beta),4096L*4096L)-C(1,1000000000000L)).l,hhi=(h-alo+minus+C(1,1000000000000L)).h;Z hh=fl(hlo+hhi,2),rad=mx(hh-hlo,hhi-hh);Z best;bool first=true;for(int end=11;end<=16;++end){I mu,var,c;for(int i=18;i>end;--i)mu=mu+bp[i]*C(capK[i]);for(int i=end;i>=0;--i){c=bp[i]+divint(c,2);mu=mu+bp[i]+c*gs[i].mean;var=var+sq(c)*gs[i].var;}I pred=divint(C(5)*c,2)+divint(C(10)*beta,4096L*4096L)+C(1,1000000000000L);I rms=sqrtI(pos(sq(I(hh))+sq(mu-I(hh))+var))+I(rad)+pred;I m2=I(mx(sq(I(hlo)).h,sq(I(hhi)).h))+var+sq(mu-I(hlo));if(hlo<0)m2=m2-sq(I(hlo));I rms2=sqrtI(pos(m2))+pred;Z up=sq(I(mn(rms.h,rms2.h))).h;if(first||up<best)best=up;first=false;}Z co=mx(-Q,(C(1)-divint(I(best),2)).l),lo=(I(co)*I(co>=0?aL:aU)).l;return {mx(-aU,lo),aU};}
// Exact integrated polynomial weights, with final outward rounding only.
I weight(const I&b,const Z&lambdaHi,bool positive){Z a=b.l,c=b.h;I j2=R(c*c*c-a*a*a,3*Q*Q*Q);if(!positive)return j2;I j4=R(c*c*c*c*c-a*a*a*a*a,5*Q*Q*Q*Q*Q);return j2-divint(sq(I(lambdaHi))*j4,12);}
int main(int argc,char**argv){int minM=argc>1?atoi(argv[1]):2048,mesh=argc>2?atoi(argv[2]):128,first=argc>3?atoi(argv[3]):0,last=argc>4?atoi(argv[4]):64;assert(mesh>0&&((mesh&(mesh-1))==0));std::vector<I>ns;for(int n0:{128,384}){int nmax=n0==128?384:512;for(int n=n0;n<nmax;){int hi=std::min(nmax,n+std::max(1,n/16));ns.emplace_back(Z(n)*Q,Z(hi)*Q);n=hi;}}
std::vector<I>bs;for(int k=0;k<8*mesh;){int step=k<mesh?1:k<2*mesh?2:k<4*mesh?4:8;int j=std::min(8*mesh,k+step);bs.emplace_back(Z(k)*Q/mesh,Z(j)*Q/mesh);k=j;}
// Precompute parameter-only tail and integration weights, including the old rule for comparison.
std::vector<I> tails;std::vector<std::vector<std::array<I,4>>> ws(ns.size());for(size_t i=0;i<ns.size();++i){I N=ns[i],a=divint(C(3)*low(N),20);tails.push_back(C(4)*Exp(-C(8)*a)*(C(64)/a+C(16)/sq(a)+C(2)/(a*sq(a)))+C(1,100000000000L));Z U=divint(N,minM).h;for(auto b:bs){I width=I(b.h-b.l);I oldP=width*sq(low(b))*(C(1)-divint(sq(high(b)*I(U)),12)),oldN=width*sq(high(b));ws[i].push_back({weight(b,U,true),weight(b,U,false),oldP,oldN});}}
for(int ui=first;ui<last;++ui){I u(Z(64+ui)*Q/128,Z(65+ui)*Q/128);std::array<Level,LEN>levels;for(int i=0;i<LEN;++i)levels[i]=level(scale(u,i-12));std::vector<std::array<Data,LEN>>ds(bs.size());for(size_t k=0;k<bs.size();++k)for(int i=0;i<LEN;++i)ds[k][i]=data(levels[i],bs[k]);for(size_t i=0;i<ns.size();++i){I integ,old;for(size_t k=0;k<bs.size();++k){auto b=verify(levels,ds[k],bs[k],ns[i],minM);int si=b.l>=0?0:1;integ=integ+I(b.l)*ws[i][k][si];old=old+I(b.l)*ws[i][k][si+2];}Z lo=(integ-tails[i]).l,ol=(old-tails[i]).l;Z nl=ns[i].l/Q,nh=ns[i].h/Q;std::cout<<ui<<","<<nl<<","<<nh<<","<<lo<<","<<ol<<"\n";}std::cout.flush();} }
```

## 4. Next and verification limitations

The local Lean/Lake/gh binaries are unavailable; direct git access
failed DNS. Mandatory local pinned check_research.py cannot run.
Pinned Research CI must compile the new Lean candidate; do not count
it as verified before then. Parent #286 is already CI successful.
The arithmetic diagnostic is independent of CI and ran to completion.
Keep #273, #280 and root #1 open. Next: formalize the actual interval
program composition (including conditional phase/lag moment transport
and branch guards) and connect all 1536 signed phase bounds to #298;
then use the uniform tail to discharge the original-numerator Fourier
shoulder region. No merge or protected edits.
