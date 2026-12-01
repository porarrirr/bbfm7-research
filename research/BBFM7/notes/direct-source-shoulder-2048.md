# Direct-source shoulder at m >= 2048

Root #1; tasks #280, #273, #200. Related #160, #162, #206, #216, #277.
Mathematical improvement and independent directed MPFR interval replay; NOT
a completed Lean proof. The new theorem candidates import the CI-passing
#216 at fa7a48b2b026272cee4728497b203245a85921b9.

## 1. Exact row-cutoff change

The target of this branch is the original numerator P_m=numB(2m), with no
root factor deletions (q=0), rather than a uniform theorem for P_m and the
two positive core families. At 128<=N=m*lambda<=512 and m>=2048,
0<lambda<=1/4. Let w*=2^h be the largest dyadic <=1/lambda. Then
u=lambda*w* satisfies 1/2<u<=1. In particular h>=2: otherwise u<=1/2.
Thus all relative levels j>=-2 have integral stride 2^(h+j); their
capacity is exactly floor(N/(u*2^j)). Counts of zero are harmless even
beyond the last nonempty level. In the 19-level evaluator (j=-12..6),
use a lower count at every i=j+12>=10, not just when the numerical
interval t_lower>=lambda_upper. For earlier i the latter test still
suffices, and otherwise a lower count of zero is safe.

For q=0 the phase and log amplitude lack the unit-factor deletion
terms. The fine/coarse omissions, actual lag law, moment comparison
and clipped signed integration otherwise use the #160 argument.
On beta<=8, lambda*beta<=2<pi. Use the exact signed multiplier
beta^2*(1-(lambda*beta)^2/12) for nonnegative lower integrands, and
beta^2 for negative lower integrands. The new lambda bound is valid
on the entire closed mesh, not just the sampled rows.

## 2. Uniform high-frequency tail, direct source only

At beta>=8, theta=lambda*beta, m*theta=N*beta>=1024, and
lambda<=theta/8. For 0<theta<=1/2 apply #216's arbitrary-depth
suffix_small_angle directly to paths (d+1) m m 1. Unlike a
root-deleted polynomial, the full source may use its root layer.
The result is (4/3)*exp(-3*m*theta/20), less than the factor 4
used in the numerical certificate. The new Lean endpoint
source_small_angle_through_half instantiates that existing theorem.

For theta in [1/2,pi], z=exp(-lambda) lies in [3/4,1].
The exact inequality v=z/(1+z)^2>=6/25 is as in #216.
Also cos(theta)<=cos(1/2)<=22/25, using
sin(1/4)>=95/384 and 1-cos(1/2)=2*sin(1/4)^2.
For the normalized unit factor A=|1+z exp(i theta)|/(1+z),
A^2<=1-36/625<=exp(-36/625), so A<=exp(-18/625).
Let h0=floor(m/4). The bad root event l0>=h0 has probability
<=r^h0 with r=1-2v<=5/8<=exp(-3/8), by the literal conditional
lag-tail lemma. Since h0>=m/8 for m>=8, this is <=exp(-m/30).
On the complementary event at least 3m/2 unit bits survive, hence
the product's normalized modulus is <=exp(-54m/1250)
<=exp(-m/30). All other normalized factors are <=1.
Consequently the full normalized source characteristic function is
bounded by 2 exp(-m/30) on the high arc. This argument is coordinated
with the concurrent #200 high-arc formalization, rather than adding
a competing copy of the entire root lag proof.

For beta<=pi/lambda<=m and m>=2048, both the unweighted and
beta^2-weighted high-arc integrals are bounded by 2*m^3*exp(-m/30).
The latter is decreasing on this range (use 1+x<=exp(x) on
m/2048 and cube). Since exp(7/10)>2 and 97*(7/10)<2048/30,
the bound is <=2*2048^3*2^(-97)=2^(-63)<10^(-11).
The C++ certificate keeps its previous generous 1e-11 tail pad.
The new Lean scalar theorem pays this bound; it is not itself
the characteristic function estimate or an integral theorem.

## 3. Complete external check of the reduced shoulder mesh

Using the #277 necessary mesh: u cells [(64+i)/128,(65+i)/128]
for i=0..63; N from 128 to 384 (19 cells) and from 384 to 512
(5 cells), using next=min(end,n+max(1,n/16)); 320 beta cells.
All 1536 parameter rectangles were evaluated with outward binary64
arithmetic and directed MPFR transcendental calls, including sqrt.
No sampled-row interpolation or stochastic inference was used in
the arithmetic. The analytical link to actual source integrals still
requires formalization and independent review.

Results:
- m>=2048, 128..384: PASS cells 1216 fails 0 lower 0.0360621648178 upper 1.45967384084
- m>=2048, 384..512: PASS cells 320 fails 0 lower 0.213441370121 upper 1.47036328768

These are conservative enclosure results as displayed by the external
program. Acceptance cutoffs were scaled curvature > .015 and scaled
density < 2. Before the guaranteed relative-level correction, the
384..512 replay failed 95 cells, so simply substituting 2048 in the
old presence test does not work. The new presence theorem addresses
the missing information, rather than changing an acceptance threshold.

## 4. Reproducer

Save the following as phase_low_exactlevels.cpp. This is the local
reconstruction of the #160 interval evaluator (always MPFR directed,
explicit clipping of log-modulus uppers, new count test, q=0, and
the checked lower cutoff). Execute exactly the q=0 commands:

```sh
g++ -O3 -std=c++20 -fno-fast-math -ffp-contract=off phase_low_exactlevels.cpp -Wl,-l:libmpfr.so.6 -o phase_low
./phase_low 2048 64 0 64 128 384 128 16 0 3
./phase_low 2048 64 0 64 384 512 128 16 0 3
```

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
typedef long mpfr_prec_t;typedef long mpfr_exp_t;typedef int mpfr_sign_t;typedef int mpfr_rnd_t;
typedef struct{mpfr_prec_t _mpfr_prec;mpfr_sign_t _mpfr_sign;mpfr_exp_t _mpfr_exp;mp_limb_t *_mpfr_d;}__mpfr_struct;
typedef __mpfr_struct mpfr_t[1];typedef __mpfr_struct *mpfr_ptr;typedef const __mpfr_struct *mpfr_srcptr;
void mpfr_init2(mpfr_ptr,mpfr_prec_t);void mpfr_clear(mpfr_ptr);int mpfr_set_d(mpfr_ptr,double,mpfr_rnd_t);double mpfr_get_d(mpfr_srcptr,mpfr_rnd_t);
int mpfr_exp(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_log(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_log1p(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_sin(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_cos(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_atan(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);int mpfr_sqrt(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);
}
using std::min;using std::max;
constexpr double INF=std::numeric_limits<double>::infinity();
double dn(double x){return std::nextafter(x,-INF);}double up(double x){return std::nextafter(x,INF);}
struct I{double l,h;I(double a=0):l(a),h(a){}I(double a,double b):l(a),h(b){assert(a<=b);}};
I operator+(I a,I b){return {dn(a.l+b.l),up(a.h+b.h)};}I operator-(I a){return {-a.h,-a.l};}I operator-(I a,I b){return a+(-b);}I operator*(I a,I b){double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;return {dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}I operator/(I a,I b){assert(b.l>0||b.h<0);return a*I(dn(1/b.h),up(1/b.l));}
I sq(I a){double l=min(a.l*a.l,a.h*a.h),h=max(a.l*a.l,a.h*a.h);return {a.l<=0&&a.h>=0?0:dn(l),up(h)};}
I pos(I a){return {max(0.,a.l),max(0.,a.h)};}I cap(I a,double l,double h){return {max(l,a.l),min(h,a.h)};}
mpfr_t tmp;using Fn=int(*)(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);
double f(Fn fn,double x,bool upper){int rnd=upper?2:3;mpfr_set_d(tmp,x,0);fn(tmp,tmp,rnd);return mpfr_get_d(tmp,rnd);}
I Exp(I a){return {max(0.,f(mpfr_exp,a.l,false)),f(mpfr_exp,a.h,true)};}I Log(I a){assert(a.l>0);return {f(mpfr_log,a.l,false),f(mpfr_log,a.h,true)};}I Log1p(I a){assert(a.l>-1);return {f(mpfr_log1p,a.l,false),f(mpfr_log1p,a.h,true)};}I Atan(I a){return {f(mpfr_atan,a.l,false),f(mpfr_atan,a.h,true)};}I Sqrt(I a){assert(a.l>=0);return {max(0.,f(mpfr_sqrt,a.l,false)),f(mpfr_sqrt,a.h,true)};}
I Sin(I x){if(x.l>=0&&x.h<=1.5)return {f(mpfr_sin,x.l,false),f(mpfr_sin,x.h,true)};double c=(x.l+x.h)*.5,rad=max((I(c)-I(x.l)).h,(I(x.h)-I(c)).h);return cap(I(f(mpfr_sin,c,false),f(mpfr_sin,c,true))+I(-rad,rad),-1,1);}
I Cos(I x){if(x.l>=0&&x.h<=3)return {f(mpfr_cos,x.h,false),f(mpfr_cos,x.l,true)};double c=(x.l+x.h)*.5,rad=max((I(c)-I(x.l)).h,(I(x.h)-I(c)).h);return cap(I(f(mpfr_cos,c,false),f(mpfr_cos,c,true))+I(-rad,rad),-1,1);}
I powInt(double r,int k){I a(r),b(1);while(k){if(k&1)b=I(max(0.,dn(b.l*a.l)),up(b.h*a.h));k>>=1;if(k)a=I(max(0.,dn(a.l*a.l)),up(a.h*a.h));}return b;}
struct Level{I t,p,p2,v,v2,r;};struct Data{I alpha,b,L1,L2,R;};
Level level(I t){I z=Exp(-t),p=z/(1+z),p2=sq(z)/(1+sq(z));I v=cap(p*(1-p),0,.25),v2=cap(p2*(1-p2),0,.25);return {t,p,p2,v,v2,cap(1-I(2)*v,0,1)};}
I arg(I z,I x){return Atan(z*Sin(x)/(1+z*Cos(x)));}
Data data(const Level&a,I beta){I x=a.t*beta,z=Exp(-a.t);I y1=cap(I(4)*a.v*sq(Sin(x/2)),0,1),y2=cap(I(4)*a.v2*sq(Sin(x)),0,1);double low1=sq((1-z)/(1+z)).l,low2=sq((1-sq(z))/(1+sq(z))).l;I M1(max(low1,(1-y1).l),min(1.,(1-y1).h)),M2(max(low2,(1-y2).l),min(1.,(1-y2).h));I L1=y1.h<=.5?Log1p(-y1):Log(M1),L2=(y2.h<=.5?Log1p(-y2):Log(M2))/2;L1.h=min(0.,L1.h);L2.h=min(0.,L2.h);I R=a.r*Sqrt(M2)/M1;I alpha,b;
if(x.h<=.5){I vh=a.v*pos(1-I(2)*a.p);alpha=I(max(0.,(vh*(x*sq(x)/6-x*sq(sq(x))/120)).l),(vh*x*sq(x)/(I(6)*(1-a.v*sq(x)))).h);}else alpha=pos(a.p*x-arg(z,x));
if(x.h<=1.5){I den=1+sq(sq(z))+I(2)*sq(z)*Cos(I(2)*x)+I(2)*z*(1+sq(z))*Cos(x);if(den.l>0)b=Atan(I(2)*z*(1-sq(z))*Sin(x)/den);else b=I(2)*arg(z,x)-arg(sq(z),I(2)*x);}else b=I(2)*arg(z,x)-arg(sq(z),I(2)*x);return {alpha,b,L1,L2,R};}
struct G{I mean,var;};G geom(double r,int K){if(K<=0)return {I(0),I(0)};if(r>=.99)return {I(K),I(0)};if(K>=4096){I a=r;return {a/(1-a),a/sq(1-a)};}I a=r,pk=powInt(r,K),mean=a*(1-pk)/(1-a),e2=a*((1+a)-(I(2*K+1)-I(2*K-1)*a)*pk)/sq(1-a);return {mean,pos(e2-sq(mean))};}
constexpr int LEN=19;struct Bounds{double low,hi;};
int minM=2048;int q=0;double shift=3;
Bounds verify(const std::array<Level,LEN>&levels,const std::array<Data,LEN>&ds,I beta,I N){std::array<int,LEN>capK{};std::array<double,LEN>bpos{};std::array<G,LEN>g{};I h=I(shift)*beta,minus=I(0),alphaHi=I(0),alphaLo=I(0),ampBase=I(0),ampLoss=I(0),ampMin=I(0),ampMax=I(0),lag(4),lam=N/I(minM);
for(int i=0;i<LEN;++i){const auto&a=levels[i];const auto&d=ds[i];I K=N/a.t;int l=(i>=10 || a.t.l>=lam.h)?max(0,(int)std::floor(K.l)):0,u=max(0,(int)std::floor(K.h));capK[i]=u;bpos[i]=max(0.,d.b.h);g[i]=geom(d.R.h,u);alphaHi=alphaHi+I(2*u)*I(d.alpha.h);alphaLo=alphaLo+I(2*l)*I(d.alpha.l);minus=minus+I(u)*I(max(0.,-d.b.l));I L1(d.L1.l),L2(d.L2.l);ampBase=ampBase+I(u)*L1;lag=I(min((double)u,((lag+1)/2+I(min((double)u,a.r.h>=1?(double)u:(I(a.r.h)/(1-I(a.r.h))).h))).h));ampLoss=ampLoss+lag*I(min(0.,(L2-I(d.L1.h)).l));ampMin=ampMin+I(u)*I(min(L1.l,L2.l));ampMax=ampMax+I(l)*I(max(d.L1.h,d.L2.h));}
I lowAmp=-N*sq(beta)/4096-I(1e-12);double aL=Exp(I(max((ampBase+ampLoss+lowAmp).l,(ampMin+lowAmp).l))).l;double aU=min(1.,Exp(I((ampMax+(q?sq(beta*I(lam.h)):I(0))).h)).h);double hLo=(h-alphaHi-(q?beta*I(lam.h):I(0))-N*beta*sq(beta)/I(4096.*4096.)-I(1e-12)).l;double hHi=(h-alphaLo+minus+I(1e-12)).h;double hh=(hLo+hHi)*.5,rad=max((I(hh)-I(hLo)).h,(I(hHi)-I(hh)).h);double best=INF;
for(int cut=-1;cut<=4;++cut){int end=cut+12;I mu(0),var(0),c(0);for(int i=LEN-1;i>end;--i)mu=mu+I(bpos[i])*I(capK[i]);for(int i=end;i>=0;--i){c=I(bpos[i])+c/2;mu=mu+I(bpos[i])+c*g[i].mean;var=var+sq(c)*g[i].var;}I pred=I(5)*c/2+I(10)*beta/I(4096.*4096.)+I(1e-12),m2=sq(I(hh))+sq(mu-I(hh))+var;double rms=(Sqrt(pos(m2))+I(rad)+pred).h;I hmax(max(sq(I(hLo)).h,sq(I(hHi)).h)),m2b=hmax+var+sq(mu-I(hLo));if(hLo<0)m2b=m2b-sq(I(hLo));double rms2=(Sqrt(pos(m2b))+pred).h;rms=min(rms,rms2);best=min(best,up(rms*rms));}double co=max(-1.,(1-I(best)/2).l),low=(I(co)*I(co>=0?aL:aU)).l;return {max(-aU,low),aU};}
int main(int argc,char**argv){mpfr_init2(tmp,80);minM=argc>1?atoi(argv[1]):2048;int UC=argc>2?atoi(argv[2]):64,first=argc>3?atoi(argv[3]):0,last=argc>4?atoi(argv[4]):UC,Nmin=argc>5?atoi(argv[5]):128,Nmax=argc>6?atoi(argv[6]):512,mesh=argc>7?atoi(argv[7]):128,ratio=argc>8?atoi(argv[8]):16;q=argc>9?atoi(argv[9]):0;shift=argc>10?atof(argv[10]):3;assert(Nmax*4<=minM);std::vector<I>ns;for(int n=Nmin;n<Nmax;){int u=min(Nmax,n+max(1,n/ratio));ns.emplace_back(n,u);n=u;}double worst=INF,maxD=0;int cnt=0,fail=0;for(int ui=first;ui<last;++ui){I u=I(UC+ui,UC+ui+1)/I(2*UC);std::array<Level,LEN>levels;for(int i=0;i<LEN;++i)levels[i]=level(u*std::ldexp(1.,i-12));std::vector<I>bs;for(int k=0;k<8*mesh;){int step=k<mesh?1:k<2*mesh?2:k<4*mesh?4:8;int next=min(8*mesh,k+step);bs.emplace_back((double)k/mesh,(double)next/mesh);k=next;}std::vector<std::array<Data,LEN>>all(bs.size());for(size_t k=0;k<bs.size();++k)for(int i=0;i<LEN;++i)all[k][i]=data(levels[i],bs[k]);for(I N:ns){I integ(0),density(0);for(size_t k=0;k<bs.size();++k){I b=bs[k];auto z=verify(levels,all[k],b,N);I width=I(b.h)-I(b.l);double mult=z.low>=0?(sq(I(b.l))*(1-sq(I(b.h)*N/I(minM))/12)).l:sq(I(b.h)).h;integ=integ+I(z.low)*I(mult)*width;density=density+I(z.hi)*width;}I a=I(3)*I(N.l)/20,tail=I(4)*Exp(-I(8)*a)*(I(64)/a+I(16)/sq(a)+I(2)/(a*sq(a)))+I(1e-11),dtail=I(4)*Exp(-I(8)*a)/a+I(1e-11);double dl=((integ-tail)*I(N.l)*Sqrt(I(N.l))).l,du=((density+dtail)*Sqrt(I(N.h))).h;worst=min(worst,dl);maxD=max(maxD,du);++cnt;if(dl<=.015||du>=2){if(fail<20)printf("FAIL u %d N %.0f %.0f lo %.12g hi %.12g\n",ui,N.l,N.h,dl,du);++fail;}}printf("u %d cumulative %d fail %d lower %.12g upper %.12g\n",ui,cnt,fail,worst,maxD);fflush(stdout);}printf("%s cells %d fails %d lower %.12g upper %.12g\n",fail?"FAIL":"PASS",cnt,fail,worst,maxD);mpfr_clear(tmp);return fail?1:0;}
```

## 5. Remaining proof obligations

This changes the **direct-source shoulder candidate** cutoff only.
It does NOT establish the 2048 cutoff for all indices. The outer
large/moderate tilt certificate and its joins to the small edge
still have their existing lower cutoffs. The source-only central
candidate #162 starts at m>=512; the uniform positive-core
margin/count absorption criterion cannot simply be applied to this
source-only shoulder result. Use the direct original-numerator
curvature argument where available and prove local edge transfer
separately. The new result removes one obstacle to lowering the
finite bridge threshold. If all the other regions eventually reach
2048, the number of checked finite triples is approximately a
sixteenth of the existing bridge, up to logarithmic factors;
no new finite bridge cutoff is asserted now.

The local environment has no Lean/Lake/gh, and direct git DNS was
unavailable. Thus the mandatory local pinned check could not be run.
The new Lean module is a candidate for CI, not a kernel acceptance
certificate. Full rational replay and source-integral linkage are
still open. No existing or protected files changed; no new axiom,
admitted proof or native decision shortcut. Keep #280 and root #1
open.
