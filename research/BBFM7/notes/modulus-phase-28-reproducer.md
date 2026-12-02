# Directed interval reproducer for N=28..48

This is an external MPFR certificate, not a Lean proof. Original interval primitives adapted from #160 (head 7adf8d248e8210ec6683f5626a2b3560a3a9cf7e). Compile exactly as in #160 with `g++ -O3 -std=c++20 -fno-fast-math -ffp-contract=off phase.cpp -Wl,-l:libmpfr.so.6 -o phase`. Reproduce with `./phase 128 START END 28 48 256 2 1 3 6` (each half-open integer subrange, union START=0 through END=128). Argument 1 after the mesh/subdivision parameters enables directed MPFR transcendentals. See the companion note for the interval proof and completed ranges.

```cpp
// Exploratory adaptation of #160, not a Lean proof.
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
#include <map>
#include <memory>
#include <tuple>
#include <gmp.h>
extern "C" {
typedef long mpfr_prec_t; typedef long mpfr_exp_t; typedef int mpfr_sign_t; typedef int mpfr_rnd_t;
typedef struct { mpfr_prec_t _mpfr_prec; mpfr_sign_t _mpfr_sign; mpfr_exp_t _mpfr_exp; mp_limb_t *_mpfr_d; } __mpfr_struct;
typedef __mpfr_struct mpfr_t[1]; typedef __mpfr_struct *mpfr_ptr; typedef const __mpfr_struct *mpfr_srcptr;
void mpfr_init2(mpfr_ptr,mpfr_prec_t); void mpfr_clear(mpfr_ptr);
int mpfr_set_d(mpfr_ptr,double,mpfr_rnd_t); double mpfr_get_d(mpfr_srcptr,mpfr_rnd_t);
int mpfr_exp(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_log(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_log1p(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_sin(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_cos(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_atan(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_sqrt(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);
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
struct AmpPlan{int end;double constant;std::array<double,LEN> coef,lg;bool good;};
struct DataRow{std::array<Data,LEN> ds;std::array<AmpPlan,6> plan;};
DataRow makeRow(const std::array<Level,LEN>& levels,I beta){
 DataRow row;std::array<double,LEN> loss{};
 for(int i=0;i<LEN;++i){row.ds[i]=data(levels[i],beta);loss[i]=max(0.,(I(row.ds[i].L2.h)-I(row.ds[i].L1.l)).h);}
 for(int cut=-1;cut<=4;++cut){AmpPlan& a=row.plan[cut+1];a.end=cut+12;I c(0),constant(0);for(int i=LEN-1;i>a.end;--i){a.coef[i]=loss[i];a.lg[i]=INF;}
  for(int i=a.end;i>=0;--i){c=I(loss[i])+c/2;constant=constant+I(loss[i]);a.coef[i]=max(0.,c.h);double rr=levels[i].r.h;a.lg[i]=INF;
   if(rr<1){I x=I(rr)*Exp(I(a.coef[i]));if(x.h<1){a.lg[i]=max(0.,Log((1-I(rr))/(1-x)).h);}}
  }
  a.good=(c/2).h<=.1;a.constant=(constant+I(5)*c/2).h;
 }
 return row;
}
Bounds verify(const std::array<Level,LEN>& levels,const DataRow& row,I beta,I N,double shift){
 const auto &ds=row.ds;
 std::array<int,LEN> capK{};std::array<double,LEN> bpos{};std::array<G,LEN> g{};
 I ampRefUpper(0);
 I h=I(shift)*beta,minus=I(0),alphaHi=I(0),alphaLo=I(0),ampBase=I(0),ampLoss=I(0),ampMin=I(0),ampMax=I(0);I lag(4);
 for(int i=0;i<LEN;++i){int j=i-12;const auto &a=levels[i];const auto &d=ds[i];I K=N/a.t;int l=j>=-9?max(0,(int)std::floor(K.l)):0, u=max(0,(int)std::floor(K.h));capK[i]=u;
  bpos[i]=max(0.,d.b.h);g[i]=geom(d.R.h,u);
  ampRefUpper=ampRefUpper+I(l)*I(min(0.,d.L1.h));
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
 // Upper modulus by real-lag stochastic domination (omit fine and high factors).
 double alog=INF;
 for(auto &plan:row.plan){if(!plan.good)continue;I lg(plan.constant);
   for(int i=0;i<LEN;++i){lg=lg+I(min((I(capK[i])*I(plan.coef[i])).h,plan.lg[i]));}
   alog=min(alog,lg.h);
 }
 if(alog<INF){I alt=ampRefUpper+I(alog)+sq(beta*I(lam.h));aU=min(aU,Exp(I(alt.h)).h);}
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
  // NEW: exact endpoint maximum and Cauchy-Schwarz, without fourth moments.
  I m2c=sq(I(hh))+(var+sq(mu)-I(2)*I(hh)*mu+Sqrt(pos((var+sq(mu))*(var+sq(mu-I(2)*I(hh))))))/2;
  double rms3=(Sqrt(pos(m2c))+I(rad)+pred).h;
  I m2d=hmax+(var+sq(mu)-I(2)*I(hLo)*mu+Sqrt(pos((var+sq(mu))*(var+sq(mu-I(2)*I(hLo))))))/2;
  double rms4=(Sqrt(pos(m2d))+pred).h;
  rms=min(min(rms,rms2),min(rms3,rms4));best=min(best,up(rms*rms));
 }
 double co=max(-1.,(1-I(best)/2).l);
 double low=(I(co)*I(co>=0?aL:aU)).l;
 return {max(-aU,low),aU};
}
struct Grid {std::array<Level,LEN> levels;std::vector<I> bs;std::vector<DataRow> rows;};
std::map<std::tuple<double,double,int>,std::unique_ptr<Grid>> cache;
Grid& grid(double ul,double uh,int mesh){auto key=std::make_tuple(ul,uh,mesh);auto it=cache.find(key);if(it!=cache.end())return *it->second;
 auto g=std::make_unique<Grid>();I u(ul,uh);for(int i=0;i<LEN;++i)g->levels[i]=level(u*std::ldexp(1.,i-12));
 for(int k=0;k<8*mesh;){int step=k<mesh?1:k<2*mesh?2:k<4*mesh?4:8;int next=min(8*mesh,k+step);g->bs.emplace_back((double)k/mesh,(double)next/mesh);k=next;}
 for(I b:g->bs)g->rows.push_back(makeRow(g->levels,b));auto &ret=*g;cache.emplace(key,std::move(g));return ret;}
int count=0,failed=0,attempt=0,maxdepth=0;double worst=1e9,maxD=0,failedWorst=1e9;double shift=3;int baseMesh=256;double req=.015;int allowed=4;
Bounds eval(double ul,double uh,double nl,double nh,int mesh){Grid& g=grid(ul,uh,mesh);I N(nl,nh),integ(0),density(0);
 for(size_t k=0;k<g.bs.size();++k){I b=g.bs[k];Bounds z=verify(g.levels,g.rows[k],b,N,shift);I width=I(b.h)-I(b.l);double mult=z.low>=0?(sq(I(b.l))*I(.99999)).l:sq(I(b.h)).h;integ=integ+I(z.low)*I(mult)*width;density=density+I(z.hi)*width;}
 I a=I(3)*I(N.l)/20;I tail=I(4)*Exp(-I(8)*a)*(I(64)/a+I(16)/sq(a)+I(2)/(a*sq(a)))+I(1e-15);I raw=integ-tail;double lo=(raw*I(N.l,N.h)*Sqrt(I(N.l,N.h))).l;
 I dtail=I(4)*Exp(-I(8)*a)/a+I(1e-15);double hi=((density+dtail)*Sqrt(I(N.h))).h;return {lo,hi};}
bool certify(double ul,double uh,double nl,double nh,int depth){++attempt;int mesh=baseMesh*(1<<(depth/2));Bounds b=eval(ul,uh,nl,nh,mesh);maxdepth=max(maxdepth,depth);
 if(b.low>req && b.hi<2){++count;worst=min(worst,b.low);maxD=max(maxD,b.hi);return true;}
 if(depth>=allowed){++failed;failedWorst=min(failedWorst,b.low);printf("FAIL u=[%.8f,%.8f] N=[%.8f,%.8f] lower=%.9g density=%.9g depth=%d\n",ul,uh,nl,nh,b.low,b.hi,depth);fflush(stdout);return false;}
 double um=(ul+uh)/2,nm=(nl+nh)/2;bool ok=true;
 if(depth%2==0){ok=certify(ul,um,nl,nh,depth+1);if(!ok)return false;ok=certify(um,uh,nl,nh,depth+1);}
 else{ok=certify(ul,uh,nl,nm,depth+1);if(!ok)return false;ok=certify(ul,uh,nm,nh,depth+1);}
 return ok;}
int main(int argc,char**argv){mpfr_init2(tmp,80);int UC=argc>1?atoi(argv[1]):128,first=argc>2?atoi(argv[2]):0,last=argc>3?atoi(argv[3]):UC,Nmin=argc>4?atoi(argv[4]):28,Nmax=argc>5?atoi(argv[5]):48;baseMesh=argc>6?atoi(argv[6]):256;int NS=argc>7?atoi(argv[7]):2;rigorous=argc<=8||atoi(argv[8])!=0;shift=argc>9?atof(argv[9]):3;allowed=argc>10?atoi(argv[10]):4;
 for(int ui=first;ui<last;++ui){double ul=(double)(UC+ui)/(2*UC),uh=(double)(UC+ui+1)/(2*UC);cache.clear();for(int n=Nmin*NS;n<Nmax*NS;++n){if(!certify(ul,uh,(double)n/NS,(double)(n+1)/NS,0)){printf("STOP u=%d, N=%g; passed %d attempts %d\n",ui,(double)n/NS,count,attempt);return 1;}} if(ui%4==0){printf("progress u=%d passed=%d attempts=%d worst=%.9g density=%.9g depth=%d\n",ui,count,attempt,worst,maxD,maxdepth);fflush(stdout);}}
 printf("PASS u %d..%d cells=%d attempts=%d lower=%.12g upper=%.12g depth=%d shift=%g\n",first,last,count,attempt,worst,maxD,maxdepth,shift);mpfr_clear(tmp);}
```
