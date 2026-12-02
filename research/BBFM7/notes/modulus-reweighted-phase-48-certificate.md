# External directed-rounding certificate for the modulus-phase bound

This is the tested program (comments shortened, computation unchanged), not a Lean certificate. Extract the C++ code into `bbfm_phase_cert.cpp`. Linux x86-64 IEEE binary64, round-to-nearest, no fast math, no contraction; linked to MPFR 6 ABI. For portability use the official mpfr.h declarations instead of the ABI declarations when available. The final argument **must be 1**, enabling MPFR directed transcendental evaluation; 0 is exploratory only. Run:

```sh
g++ -O3 -std=c++20 -fno-fast-math -ffp-contract=off bbfm_phase_cert.cpp -Wl,-l:libmpfr.so.6 -o cert
for s in $(seq 0 16 240); do ./cert 256 $s $((s+16)) 48 64 512 64 1; done
for s in $(seq 0 16 112); do ./cert 128 $s $((s+16)) 64 128 256 32 1; done
for s in $(seq 0 16 48); do ./cert 64 $s $((s+16)) 128 384 128 16 1; ./cert 64 $s $((s+16)) 384 512 128 16 1; done
```

All 32 runs passed, 9088 cells total. Minimum displayed lower 0.0420229764603, maximum displayed upper 1.39895185706. PASS requires lower > .015; inspect each displayed upper for <2. No sampling assumptions between cells. The tail estimates and interpretation of intervals are in modulus-reweighted-phase-48.md.

```cpp
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <limits>
#include <bit>
#include <cstdint>
#include <gmp.h>
extern "C" {
typedef long mpfr_prec_t; typedef long mpfr_exp_t; typedef int mpfr_sign_t; typedef int mpfr_rnd_t;
typedef struct { mpfr_prec_t _mpfr_prec; mpfr_sign_t _mpfr_sign; mpfr_exp_t _mpfr_exp; mp_limb_t *_mpfr_d; } __mpfr_struct;
typedef __mpfr_struct mpfr_t[1]; typedef __mpfr_struct *mpfr_ptr; typedef const __mpfr_struct *mpfr_srcptr;
void mpfr_init2(mpfr_ptr,mpfr_prec_t); void mpfr_clear(mpfr_ptr);
int mpfr_set_d(mpfr_ptr,double,mpfr_rnd_t); double mpfr_get_d(mpfr_srcptr,mpfr_rnd_t);
int mpfr_exp(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_log(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_log1p(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_sin(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_cos(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_atan(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_sqrt(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_pow_ui(mpfr_ptr,mpfr_srcptr,unsigned long,mpfr_rnd_t);
}
using std::min;using std::max;
constexpr double INF=std::numeric_limits<double>::infinity();
double dn(double x){if(x==0)return -std::numeric_limits<double>::denorm_min(); if(x==-INF)return x; auto a=std::bit_cast<uint64_t>(x); return std::bit_cast<double>(x<0?a+1:a-1);}
double up(double x){if(x==0)return std::numeric_limits<double>::denorm_min(); if(x==INF)return x; auto a=std::bit_cast<uint64_t>(x); return std::bit_cast<double>(x<0?a-1:a+1);}
struct I{ double l,h; I(double a=0):l(a),h(a){} I(double a,double b):l(a),h(b){assert(a<=b);} };
I operator+(I a,I b){return {dn(a.l+b.l),up(a.h+b.h)};} I operator-(I a){return {-a.h,-a.l};} I operator-(I a,I b){return a+(-b);} I operator*(I a,I b){double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;return {dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};} I operator/(I a,I b){assert(b.l>0 || b.h<0);return a*I(dn(1/b.h),up(1/b.l));}
I sq(I a){double l=min(a.l*a.l,a.h*a.h),h=max(a.l*a.l,a.h*a.h);return {a.l<=0&&a.h>=0?0:dn(l),up(h)};}
I pos(I a){return {max(0.,a.l),max(0.,a.h)};} I cap(I a,double lo,double hi){return {max(lo,a.l),min(hi,a.h)};}
mpfr_t tmp;bool rigorous=true;
using Fn=int(*)(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);
double f(Fn func,double x,bool upper){if(!rigorous){double y=func==mpfr_exp?std::exp(x):func==mpfr_log?std::log(x):func==mpfr_log1p?std::log1p(x):func==mpfr_sin?std::sin(x):func==mpfr_cos?std::cos(x):func==mpfr_atan?std::atan(x):std::sqrt(x);return upper?up(y):dn(y);}int rnd=upper?2:3;mpfr_set_d(tmp,x,0);func(tmp,tmp,rnd);return mpfr_get_d(tmp,rnd);}
I Exp(I a){return {max(0.,f(mpfr_exp,a.l,false)),f(mpfr_exp,a.h,true)};} I Log(I a){assert(a.l>0);return {f(mpfr_log,a.l,false),f(mpfr_log,a.h,true)};} I Log1p(I a){assert(a.l>-1);return {f(mpfr_log1p,a.l,false),f(mpfr_log1p,a.h,true)};} I Atan(I a){return {f(mpfr_atan,a.l,false),f(mpfr_atan,a.h,true)};} I Sqrt(I a){assert(a.l>=0);return {max(0.,dn(std::sqrt(a.l))),up(std::sqrt(a.h))};}
I Sin(I x){
 if(x.l>=0 && x.h<=1.5)return {f(mpfr_sin,x.l,false),f(mpfr_sin,x.h,true)};
 double c=(x.l+x.h)*.5; I radius=pos(I(max((I(c)-I(x.l)).h,(I(x.h)-I(c)).h)));return cap(I(f(mpfr_sin,c,false),f(mpfr_sin,c,true))+I(-radius.h,radius.h),-1,1);
} I Cos(I x){if(x.l>=0&&x.h<=3)return {f(mpfr_cos,x.h,false),f(mpfr_cos,x.l,true)};double c=(x.l+x.h)*.5;double rad=max((I(c)-I(x.l)).h,(I(x.h)-I(c)).h);return cap(I(f(mpfr_cos,c,false),f(mpfr_cos,c,true))+I(-rad,rad),-1,1);}
I powInt(double r,int k){ I a(r),b(1); while(k){if(k&1)b=I(max(0.,dn(b.l*a.l)),up(b.h*a.h));k>>=1;if(k)a=I(max(0.,dn(a.l*a.l)),up(a.h*a.h));}return b;}
struct Level{I t,p,p2,v,v2,r;};
struct Data{I alpha,b,L1,L2,R;};
Level level(I t){I z=Exp(-t),p=z/(1+z),p2=sq(z)/(1+sq(z));I v=cap(p*(1-p),0,.25),v2=cap(p2*(1-p2),0,.25);return {t,p,p2,v,v2,cap(1-I(2)*v,0,1)};}
I arg(I z,I x){return Atan(z*Sin(x)/(1+z*Cos(x)));}
Data data(const Level& a,I beta){I x=a.t*beta,z=Exp(-a.t);I sin2=sq(Sin(x/2)),sinx=sq(Sin(x));I y1=cap(I(4)*a.v*sin2,0,1),y2=cap(I(4)*a.v2*sinx,0,1);
 double low1=sq((1-z)/(1+z)).l,low2=sq((1-sq(z))/(1+sq(z))).l;
 I M1(max(low1,(1-y1).l),min(1.,(1-y1).h)),M2(max(low2,(1-y2).l),min(1.,(1-y2).h));
 I L1,L2;if(y1.h<=.5)L1=Log1p(-y1);else L1=Log(M1);if(y2.h<=.5)L2=Log1p(-y2)/2;else L2=Log(M2)/2;
 I R=a.r*Sqrt(M2)/M1;
 I alpha,b;
 if(x.h<=.5){I vh=a.v*pos(1-I(2)*a.p);alpha=I(max(0.,(vh*(x*sq(x)/6-x*sq(sq(x))/120)).l),(vh*x*sq(x)/(I(6)*(1-a.v*sq(x)))).h);
 }else {alpha=pos(a.p*x-arg(z,x));}
 if(x.h<=1.5){I c=Cos(x),ss=Sin(x);I denom=1+sq(sq(z))+I(2)*sq(z)*Cos(I(2)*x)+I(2)*z*(1+sq(z))*c; if(denom.l>0)b=Atan(I(2)*z*(1-sq(z))*ss/denom);else b=I(2)*arg(z,x)-arg(sq(z),I(2)*x);}else b=I(2)*arg(z,x)-arg(sq(z),I(2)*x);
 return {alpha,b,L1,L2,R};}
struct G{I mean,var;};
G geom(double r,int K){if(K<=0)return {I(0),I(0)};if(r>=.99)return {I(K),I(0)};if(K>=4096){I a=r;return {a/(1-a),a/sq(1-a)};}I a=r,pk=powInt(r,K);I mean=a*(1-pk)/(1-a);I e2=a*((1+a)-(I(2*K+1)-I(2*K-1)*a)*pk)/sq(1-a);I va=pos(e2-sq(mean));return {mean,va};}
constexpr int LEN=19;
struct Bounds{double low,hi;};
Bounds verify(const std::array<Level,LEN>& levels,const std::array<Data,LEN>& ds,I beta,I N,double shift){
 std::array<int,LEN> capK{};std::array<double,LEN> bpos{};std::array<G,LEN> g{};
 I h=I(shift)*beta,minus=I(0),alphaHi=I(0),alphaLo=I(0),ampBase=I(0),ampLoss=I(0),ampMin=I(0),ampMax=I(0);I lag(4);
 for(int i=0;i<LEN;++i){int j=i-12;const auto &a=levels[i];const auto &d=ds[i];I K=N/a.t;int l=j>=-9?max(0,(int)std::floor(K.l)):0, u=max(0,(int)std::floor(K.h));capK[i]=u;
  bpos[i]=max(0.,d.b.h);g[i]=geom(d.R.h,u);
  alphaHi=alphaHi+I(2*u)*I(d.alpha.h);alphaLo=alphaLo+I(2*l)*I(d.alpha.l);
  minus=minus+I(u)*I(max(0.,-d.b.l));
  I L1=I(d.L1.l),L2=I(d.L2.l);ampBase=ampBase+I(u)*L1;
  lag=I(min((double)u,((lag+1)/2+I(min((double)u,(a.r.h>=1? (double)u:(I(a.r.h)/(1-I(a.r.h))).h)))).h));
  ampLoss=ampLoss+lag*I(min(0.,(L2-I(d.L1.h)).l));
  ampMin=ampMin+I(u)*I(min(L1.l,L2.l));
  ampMax=ampMax+I(l)*I(max(d.L1.h,d.L2.h));
 }
 I lam=N/I(524288);I lowAmp=-N*sq(beta)/4096-I(1e-12);
 double aL=Exp(I(max((ampBase+ampLoss+lowAmp).l,(ampMin+lowAmp).l))).l;
 double aU=min(1.,Exp(I((ampMax+sq(beta*I(lam.h))).h)).h);
 double hLo=(h-alphaHi-beta*I(lam.h)-N*beta*sq(beta)/I(4096.*4096.)-I(1e-12)).l;
 double hHi=(h-alphaLo+minus+I(1e-12)).h;
 double hh=(hLo+hHi)*.5;double rad=max((I(hh)-I(hLo)).h,(I(hHi)-I(hh)).h);
 double best=INF;
 for(int cut=-1;cut<=4;++cut){int end=cut+12;I mu(0),var(0),c(0),pred(0);
  for(int i=LEN-1;i>end;--i)mu=mu+I(bpos[i])*I(capK[i]);
  for(int i=end;i>=0;--i){c=I(bpos[i])+c/2;mu=mu+I(bpos[i])+c*g[i].mean;var=var+sq(c)*g[i].var;}
  pred=I(5)*c/2+I(10)*beta/I(4096.*4096.)+I(1e-12);
  I m2=sq(I(hh))+sq(mu-I(hh))+var;
  double rms=(Sqrt(pos(m2))+I(rad)+pred).h;
  I hmax=I(max(sq(I(hLo)).h,sq(I(hHi)).h));
  I m2b=hmax+var+sq(mu-I(hLo));
  if(hLo<0)m2b=m2b-sq(I(hLo));
  double rms2=(Sqrt(pos(m2b))+pred).h;
  rms=min(rms,rms2);best=min(best,up(rms*rms));
 }
 double co=max(-1.,(1-I(best)/2).l);
 double low=(I(co)*I(co>=0?aL:aU)).l;
 return {max(-aU,low),aU};
}
int main(int argc,char**argv){mpfr_init2(tmp,80);int UC=argc>1?atoi(argv[1]):64,first=argc>2?atoi(argv[2]):0,last=argc>3?atoi(argv[3]):UC,Nmin=argc>4?atoi(argv[4]):48,Nmax=argc>5?atoi(argv[5]):384,mesh=argc>6?atoi(argv[6]):128,ratio=argc>7?atoi(argv[7]):32;rigorous=argc<=8||atoi(argv[8])!=0;
 std::vector<I> ns;for(int n=Nmin;n<Nmax;){int u=min(Nmax,n+max(1,n/ratio));ns.emplace_back(n,u);n=u;}
 double worst=1e99,maxD=0;int count=0;for(int ui=first;ui<last;++ui){I u=I(UC+ui,UC+ui+1)/I(2*UC);std::array<Level,LEN> levels;for(int i=0;i<LEN;++i)levels[i]=level(u*std::ldexp(1.,i-12));
  std::vector<I> bs;for(int k=0;k<8*mesh;){int step=k<mesh?1:k<2*mesh?2:k<4*mesh?4:8;int next=min(8*mesh,k+step);bs.emplace_back((double)k/mesh,(double)next/mesh);k=next;}
  std::vector<std::array<Data,LEN>> all(bs.size());for(size_t k=0;k<bs.size();++k)for(int i=0;i<LEN;++i)all[k][i]=data(levels[i],bs[k]);
  for(I N:ns){I integ(0),density(0);double shift=N.l<48?3:4;
   shift=3;
   for(size_t k=0;k<bs.size();++k){I b=bs[k];Bounds z=verify(levels,all[k],b,N,shift);I width=I(b.h)-I(b.l);double mult=z.low>=0?(sq(I(b.l))*I(.99999)).l:sq(I(b.h)).h;integ=integ+I(z.low)*I(mult)*width;density=density+I(z.hi)*width;}
   I a=I(3)*I(N.l)/20;I tail=I(4)*Exp(-I(8)*a)*(I(64)/a+I(16)/sq(a)+I(2)/(a*sq(a)))+I(1e-15);I lower=(integ-tail)*I(N.l)*Sqrt(I(N.l));double dl=lower.l;
   I dtail=I(4)*Exp(-I(8)*a)/a+I(1e-15);I upper=(density+dtail)*Sqrt(I(N.h));maxD=max(maxD,upper.h);
   if(dl<worst){worst=dl;printf("worst %.12g u %d N %.0f %.0f upper %.8g\n",dl,ui,N.l,N.h,upper.h);fflush(stdout);}++count;
   if(dl<=.015){printf("FAIL u=%d N=[%.0f,%.0f] lower=%.12g\n",ui,N.l,N.h,dl);return 1;}
  }if(ui%8==0){printf("progress u %d worst %.9g count %d\n",ui,worst,count);fflush(stdout);}
 }
 printf("PASS cells %d lower %.12g upper %.12g\n",count,worst,maxD);mpfr_clear(tmp);
}
```

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3358 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
