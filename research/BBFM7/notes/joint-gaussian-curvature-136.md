# BBFM7: joint variance-phase curvature and path-specific Taylor budgets

Follow-up to #154 (the 272 and 208 small-tilt candidates), using the total-variance argument of #153. Mathematical candidate with executed exact scalar arithmetic, NOT a Lean theorem, NOT terminal resolution of #1. This is an analytic improvement, not an enumeration of a larger finite range of rows.

## 1. Proposed result

In the actual source or positive-core path law of #105/#126, at the integral actual tilted mean and 0<lambda<=1/8, put N=m*lambda, L=1/lambda and let V be the unmerged reference variance. For 136<=N<=8192 the proposed relative Turan margin is at least 1/(160 V)>=1/(160 m^2). The outer boundary at N=136 is at least c-7.84m, where c=center(2*m). This overlaps the paper-level outer results of #142 and #147. The central shoulder, feasible finite-row bridge, and kernel formalization remain open. No previous-row LC/PC assumption is used.

## 2. New joint Gaussian inequality

Write a=V_path/V, y=(conditional_mean-actual_mean)^2/V. The exact normalized conditional Gaussian curvature integral divided by sqrt(pi/2) is a^(-3/2) H(y/a), where H(z)=(1-z)exp(-z/2). For all a>=3/5 and y>=0,

    a^(-3/2) H(y/a) >= 1 - (3/2)*(a-1)_+ - (9/5)*y.       (J)

This avoids multiplying the phase cost by the worst possible a^(-5/2). It exploits the increase in the Gaussian curvature amplitude when variance decreases. Here is a proof. Extend H constantly for z>=3; the extension lies below H and is convex (H''(z)=(5-z)exp(-z/2)/4 on [0,3], H'(3)=0). For a>=1 use the tangent at zero and convexity of a^(-3/2): a^(-3/2)H(y/a)>=a^(-3/2)-(3/2)a^(-5/2)y>=1-(3/2)(a-1)-(9/5)y.

For 3/5<=a<=1 put x=1-a and use the tangent at z0=3x. Its intercept after multiplying by a^(-3/2) is

    I(x)=(1-x)^(-3/2) exp(-3x/2)(1+3x/2-9x^2/2).

For x<=1/3 both factors (the exponential times the power, and the polynomial) are at least 1. For x in [1/3,2/5], I is decreasing: the logarithmic derivative of the first factor is (3/2)x/(1-x)<=1, while that of the polynomial is <=-3/2. At x=2/5, the polynomial is 22/25, exp(-3/5)>=68/125 by the alternating cubic series, and (3/5)^(3/2)<(3/5)*(39/50). Thus I(2/5)>1. The magnitude of the tangent slope in y is

    (3/2) exp(-3x/2) (1-x)^(-3/2).

It is increasing in x and at x=2/5 is <= (3/2)/((1+3/5+9/50+9/250)*(3/5)*(77/100)) < 9/5, using the cubic lower bound for exp(3/5). This proves (J).

With A bounding sd(conditional mean)/L, D bounding E(V_path-V)_+/L^2 and v_lo<=V/(N L^2), the integrated Gaussian lower bound is consequently

    G=(6/5)*(1-3D/(2 v_lo N)-9 A^2/(5 v_lo N)),

when positive. No weighted Jensen with a worst-case inverse power is needed. The scalar checker verifies positivity and uses this G.

## 3. Conditional total variance and path-specific Taylor error

Use the conditional tail ratio from the earlier note and #153. If X_i=p_i*l_i, conditional excess Y_i=p_i*e_i has mean at most g_i=r_i/(2(1-p_i)) and variance at most h_i^2=r_i/(4(1-p_i)^2). The law of total variance and the rounding interval of length p_i/2 give

    sd(X_i)^2 <= h_i^2 + (rho_i sd(X_(i-1))+p_i/4+g_i/2)^2.

In particular sd(X_i)<=5/4, E X_i<=3/2, and use cap m_i p_i with sd<=cap/2. The precise mean recursion is E X_i<=rho_i E X_(i-1)+p_i/2+g_i. The checker uses the preceding note's outward interval bounds and geometric tails. It does not assume independence. We do not need the finite-uniform-cap sharpening from the 208 follow-up here.

Let B_J,C_J denote the actual conditional path third/fourth Taylor moment sums (including the Bernoulli factors v(1-2p) and v), normalized by N L^3 and N L^4. Previous bounds B,C took the larger of the pair and merged group moment at every group, regardless of actual lag. Instead let B0,C0 bound the full unmerged reference moment sums:

    B0=sum 2 t_i^2 v_i (1-2p_i),
    C0=sum 2 t_i^3 v_i.

The actual path satisfies B_J<=B0+U_J and C_J<=C0+W_J, where

    U_J=sum t_i^3 [8 v_(i+1)(1-2p_(i+1))/p_i - 2(1-p_i)(1-2p_i)]_+ X_i/N,
    W_J=sum t_i^4 [16 v_(i+1)/p_i - 2(1-p_i)]_+ X_i/N.

These follow by subtracting the two unmerged bits from each actual merged group; q deleted unit bits decrease the sums. Bound their L2 norms by beta, gamma, respectively, via the triangle inequality with ||X_i||_2<=min(cap,sqrt((E X_i)^2+sd(X_i)^2)). The checker uses the exact rational expression for v_(i+1)/p_i as in the earlier note; no division by a vanishing p interval. For omitted t<2^-12 use crude summed bounds 16*sum t^3 and 32*sum t^4 for the pre-N beta/gamma sums; the omitted large strides t>=64 have a geometrically negligible bound <10^-8, using cap and p<=exp(-t).

Let R be the retained-product envelope from the previous actual-centered note, R<=r_det, E R<=r1, sqrt(E R^2)<=r2. Its MGF averaged damping estimates remain unchanged. Since B_J<=B and C_J<=C deterministically, and B_J^2<=B0^2+(B+B0)U_J, we have the simultaneous error payments

    E[R C_J] <= min(r1 C, r1 C0 + r2 gamma),
    E[R B_J^2] <= min(r1 B^2, r1 B0^2 + r2 (B+B0) beta),
    E[R |delta| B_J]/L <= A min(r2 B, r2 B0 + r_det beta).

The last bound uses Cauchy-Schwarz twice, including R<=r_det for the excess. In the actual Fourier error multiply these three budgets by s^4/(24 v_lo^2 N), s^6/(72 v_lo^3 N), and s^4/(6 v_lo^2 N), respectively. This preserves the actual lag dependence of the Bernoulli errors rather than charging all groups as worst case. Integrate with s^2 on [0,16] using upper rectangles as in the earlier note.

## 4. Fourier tail

The deterministic low-level group fraction >=3/10 yields |psi(s)|<=exp(-s^2/10) when |theta|<=1/w*, and the conditional Gaussian mixture is bounded by exp(-3s^2/10). From s>=16 both tails cost <=2 exp(-25) integral_0^infty (16+t)^2 exp(-3t)dt.

For 1/w*<=|theta|<=1/2 choose largest dyadic w<=1/|theta|, so w>=2 and x=w|theta| in (1/2,1]. At level w, each pair/merged group has exponent >=x^2/8, using v(lambda*w)>=3/16, v(2lambda*w)>=8/81, sin bounds. At level w/2 the pair/merged group has exponent >=(x/2)^2/5: for lambda*w/2<=1/2, v(lambda*w/2)>=2/9 (exp(1/2)<2), v(lambda*w)>=3/16; sin lower bounds sin(z)>=z(1-z^2/6) give both group constants >=1/5. Losing floors and up to two unit deletions costs at most 11/40 in the exponent. Thus exponent >= (9/40) m|theta| x - 11/40 >= m|theta|/10 for N>=136 (m|theta|>=N). Since m/sqrt(V)>=sqrt(N/(3/2))>=sqrt(128/(3/2)), this is at least 9s/10. The order-two tail from s>=16 costs exp(-14) integral_0^infty (16+t)^2 exp(-9t/10)dt.

For 1/2<=|theta|<=1, except on l_0>m/4, at least 3m/2-2 unit bits remain. Each has exponent >=2*(3/16)*(23/48)^2 theta^2. For m>=1024 their total is >=m theta^2/8>=m|theta|/16. The exceptional mass <=(5/8)^(m/4)<=exp(-3m/32) by the conditional tail ratio. Therefore averaged modulus <=2 exp(-m|theta|/16). Since s>=4 sqrt(N)>=45, pay 2 exp(-25) integral_0^infty (45+t)^2 exp(-t/2)dt.

For 1<=|theta|<=pi, the same event retains >=3m/2-2 unit bits, with sin(theta/2)^2>=1/5; their damping is <=exp(-m/10). The exceptional mass <=exp(-3m/32). Since pi<15/4, the average modulus <=2 exp(-m|theta|/40), and s>=8 sqrt(N)>=90. Pay 2 exp(-20) integral_0^infty (90+t)^2 exp(-23t/100)dt. These are valid for all N>=136 and 0<lambda<=1/8. All four tail budgets together are <1/1000, by the exact code. The grid multiplier error <1/1000 is unchanged. For the density bound integrate exp(-s^2/10) to infinity, the middle envelope starting at s>=sqrt(N)>=11, and the high envelopes at their start points (no s^2 weight); sum <3.

## 5. Verified scalar calculation, remaining mathematical work

The companion C++ source is exact fixed-point outward arithmetic (2^44 scale, overflow assertions, UBSan). All 24,320 closed parameter boxes and 12,451,840 frequency boxes passed. In particular G-E>1/25, the Fourier tail and grid budgets are both <1/1000. Thus the candidate analytic derivation gives d'>19/500, b'<3 and relative Turan margin >d'/(2V b')>1/(160V). At N=136 the reference center deficit plus expected lag deficit plus the constant unit deletion divided by m is certified <=196/25=7.84. This reaches c-7.84m for sufficiently large m after overlap with #142. The 128 and 112 trials failed sufficient scalar budgets, not the underlying coefficient inequality.

Reproduce with assertions enabled:

    g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined BBFM7_joint_gaussian_certificate_136.cpp -o /tmp/bbfm136
    /tmp/bbfm136

Executed output:

    Fourier tail <= 0.000432563 grid error <= 0.000177299
    reference deficit <= 7.76872 lag deficit <= 0.0641408
    PASS cells=24320 frequency cells=12451840 Gaussian minus error >=0.0426742 min a=0.644628 min low variance=0.303498

This is external arithmetic evidence with a mathematical derivation requiring peer review, not a Lean-certified theorem. The actual non-Gaussian central shoulder, finite bridge, and full analytic formalization are unresolved. No local Lean/Lake/gh, direct git DNS unavailable. No protected sources changed. Keep root #1 open.

## Companion exact C++ source

```cpp
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using I=__int128_t;
const I Q=I(1)<<44;
I min(I a,I b){return a<b?a:b;} I max(I a,I b){return a>b?a:b;}
I times(I a,I b){I z; assert(a>=0&&b>=0&&!__builtin_mul_overflow(a,b,&z)); return z;}
I ceildiv(I a,I b){assert(a>=0&&b>0);return a/b+(a%b!=0);}
I lmul(I a,I b){return times(a,b)/Q;} I umul(I a,I b){return ceildiv(times(a,b),Q);}
I ldiv(I a,I b){return times(a,Q)/b;} I udiv(I a,I b){return ceildiv(times(a,Q),b);}
I L(I a,I b=1){return times(a,Q)/b;} I U(I a,I b=1){return ceildiv(times(a,Q),b);}
I upow(I x,int n){I r=Q; while(n--)r=umul(r,x);return r;}
I lpow(I x,int n){I r=Q; while(n--)r=lmul(r,x);return r;}
I lsqrt(I x){I a=0,b=max(Q,x)+1; I target=times(x,Q);while(b-a>1){I m=(a+b)/2;if(times(m,m)<=target)a=m;else b=m;}return a;}
I usqrt(I x){I a=lsqrt(x);return a+(times(a,a)!=times(x,Q));}
// Exact exponential enclosure by Bernoulli's inequality and repeated squaring.
I elo(I x){assert(x>=0);I a=max(0,Q-ceildiv(x,I(1)<<16));for(int i=0;i<16;i++)a=lmul(a,a);return a;}
I ehi(I x){assert(x>=0);I a=udiv(Q,Q+x/(I(1)<<16));for(int i=0;i<16;i++)a=umul(a,a);return min(Q,a);}
I plo(I y){return ldiv(y,Q+y);} I phi(I y){return udiv(y,Q+y);}
I vlo(I p){return lmul(p,Q-p);} I vhi(I p){return umul(p,Q-p);}
I rlo(I y){return ldiv(lmul(y,Q+y),Q+umul(y,y));}
I rhi(I y){return udiv(umul(y,Q+y),Q+lmul(y,y));}
struct R {int j; I tl,tu,pl,ph,vl,vh,v2l,rho,ratl,diff,vd,b3,b4,ai,mi,b0,c0,be,ce;};
struct T {R r; I floor;};
struct S {I det,gain,loss,rho,ph;};
I poly(int a,I b){return udiv(L(a*a),b)+udiv(L(2*a),lpow(b,2))+udiv(L(2),lpow(b,3));}
long double show(I a){return (long double)a/(long double)Q;}
int main(){
 I worst=Q,lowrat=Q,lowamin=Q,meanDef=0; long long cells=0,freqs=0;
 for(int ui=0;ui<128;ui++){
  std::vector<R> rows;
  for(int j=-12;j<=6;j++){
   I tl=L(128+ui,256),tu=L(129+ui,256);
   if(j<0){tl>>=-j;tu>>=-j;}else{tl<<=j;tu<<=j;}
   I yl=elo(tu),yh=ehi(tl),pl=plo(yl),ph=min(Q/2,phi(yh));
   I p2l=plo(lmul(yl,yl)),p2h=min(Q/2,phi(umul(yh,yh)));
   I vl=vlo(pl),vh=vhi(ph),v2l=vlo(p2l);
   I rho=min(Q/2,ceildiv(rhi(ehi(tl/2)),2));
   I ratl=ldiv(lmul(yl,Q+yl),upow(Q+umul(yh,yh),2));
   I rath=udiv(umul(yh,Q+yh),lpow(Q+lmul(yl,yl),2));
   I diff=umul(2*tu,Q-rlo(yl));
   I vd=umul(2*upow(tu,2),max(0,2*rath-Q+ph));
   I b3=umul(upow(tu,2),max(2*umul(vh,Q-2*pl),8*umul(vhi(p2h),Q-2*p2l)));
   I b4=umul(upow(tu,3),max(2*vh,16*vhi(p2h)));
   I ai=ceildiv(usqrt(Q+upow(udiv(ph,Q-ph),2)),2);
   I mi=min(Q/2,max(udiv(Q,2*(Q-pl))-pl,udiv(Q,2*(Q-ph))-ph));
   I b0=umul(upow(tu,2),2*umul(vh,Q-2*pl)),c0=umul(upow(tu,3),2*vh);
   I be=umul(upow(tu,3),max(0,8*umul(rath,Q-2*p2l)-2*lmul(Q-ph,Q-2*ph)));
   I ce=umul(upow(tu,4),max(0,16*rath-2*(Q-ph)));
   rows.push_back({j,tl,tu,pl,ph,vl,vh,v2l,rho,ratl,diff,vd,b3,b4,ai,mi,b0,c0,be,ce});
  }
  for(int r=6;r<=12;r++)for(int q=0;q<32;q++){
   I n=(I(1)<<r)*(32+q)/32,N=(I(1)<<r)*(33+q)/32;
   if(n<136)continue;
   I Am=U(3,4096)+U(1,100000000); I A=U(4,4096)+U(1,100000000),D=U(6,4096*4096)+U(1,100000000),B=U(4,4096*4096)+U(1,100000000),C=U(8,I(4096)*4096*4096)+U(1,100000000);
   I B0=U(4,4096*4096)+U(1,100000000),C0=U(8,I(4096)*4096*4096)+U(1,100000000),BE=U(16,I(4096)*4096*4096)+U(1,100000000),CE=U(32,I(4096)*4096*4096*4096)+U(1,100000000);
   I rad=U(5,4),mean=3*Q/2,vl=0,vh=U(1,8192)+U(1,100000000),det=0,low=0;
   std::vector<T> rr;
   for(auto x:rows){
    I cap=udiv(N*x.ph,x.tl);
    rad=min(U(5,4),min(usqrt(upow(x.ai,2)+upow(umul(x.rho,rad)+ceildiv(x.ph,4)+ceildiv(x.mi,2),2)),ceildiv(cap,2)));
    mean=min(3*Q/2,min(umul(x.rho,mean)+ceildiv(x.ph,2)+x.mi,cap));
    I nx=min(cap,usqrt(upow(mean,2)+upow(rad,2))); B0+=x.b0;C0+=x.c0;BE+=umul(x.be,nx);CE+=umul(x.ce,nx);
    A+=umul(x.diff,rad);Am+=umul(x.diff,mean);D+=umul(x.vd,mean);B+=x.b3;C+=x.b4;vh+=umul(2*x.tu,x.vh);
    if(x.j>=-3){I floor=Q-ceildiv(x.tu,n),w=lmul(x.tl,floor),d=lmul(w,min(2*x.vl,4*x.v2l));
     vl+=lmul(w,2*x.vl);det+=d;if(x.j<=0)low+=d;rr.push_back({x,floor});}
   }
   if(n==136)meanDef=max(meanDef,ceildiv(Am,136));
   assert(Q<=vl&&vl<=vh&&vh<=3*Q/2);
   I amin=ldiv(det-U(1,128*n),vh); assert(amin>=U(3,5));lowamin=min(lowamin,amin);
   I lr=ldiv(low-U(6,5*n),vh);assert(lr>=U(3,10));lowrat=min(lowrat,lr);
   I base=Q-udiv(3*D,2*vl*n);assert(base>0);
   I phase=udiv(9*umul(A,A),5*vl*n);
   assert(base>phase);I G=lmul(L(6,5),base-phase);
   I cc4=udiv(C,24*lmul(vl,vl)*n),cp4=udiv(umul(A,B),6*lmul(vl,vl)*n),cc6=udiv(umul(B,B),72*lpow(vl,3)*n);
   I be=ceildiv(BE,n),ce=ceildiv(CE,n);
   I cc40=udiv(C0,24*lmul(vl,vl)*n),cc4e=udiv(ce,24*lmul(vl,vl)*n);
   I cp40=udiv(umul(A,B0),6*lmul(vl,vl)*n),cp4e=udiv(umul(A,be),6*lmul(vl,vl)*n);
   I cc60=udiv(umul(B0,B0),72*lpow(vl,3)*n),cc6e=udiv(umul(B+B0,be),72*lpow(vl,3)*n);
   I E=0;
   for(int si=0;si<16*32;si++){
    I sl=L(si,32),su=L(si+1,32),s2=upow(su,2),s6=upow(su,6),s8=upow(su,8);
    I t2=udiv(s2,vl*n),sl2=lpow(sl,2);
    std::vector<S> sr;I ds=0;
    for(auto y:rr){auto x=y.r;I x2=umul(upow(x.tu,2),t2);
     I s1=lpow(max(0,Q-ceildiv(x2,24)),2),s2d=lpow(max(0,Q-ceildiv(x2,6)),2);
     I w=lmul(x.tl,y.floor),un=lmul(lmul(w,2*x.vl),s1),db=lmul(lmul(w,4*x.v2l),s2d),d=min(un,db);
     I loss=umul(umul(upow(x.tu,2),max(0,Q-x.pl-lmul(2*x.ratl,s2d))),t2);
     ds+=d;sr.push_back({d,un-d,loss,x.rho,x.ph});
    }
    I penalty=U(6,5*n);
    I dbase=lmul(ldiv(max(0,ds-penalty),2*vh),sl2);
    I es[2]={ehi(dbase),ehi(2*dbase)};
    for(int pow=1;pow<=2;pow++)for(int cut=2;cut<=4;cut++){
     I coef=0,rho=0,drift=0,prod=Q,gain=0;bool ok=true;
     for(int j=cut;j>=-3;j--){auto x=sr[j+3];coef=pow*x.loss+umul(rho,coef);gain+=x.gain;
      I w=udiv(coef,2*(Q-x.ph));if(w>=Q){ok=false;break;}
      prod=lmul(prod,Q-w);drift+=ceildiv(umul(coef,x.ph),2);rho=x.rho;
     }
     if(!ok||prod==0)continue;
     I h=umul(rho,coef);if(h>Q/2)continue;drift+=ceildiv(9*h,2);
     I ebase=pow*lmul(ldiv(max(0,ds+gain-penalty),2*vh),sl2);
     if(ebase<=drift)continue;I v=ehi(ebase-drift);if(v>=prod)continue;
     es[pow-1]=min(es[pow-1],udiv(v,prod));
    }
    I er=es[0],er2=min(usqrt(es[1]),ehi(dbase)),rd=ehi(dbase);
    I e4=min(umul(er,cc4),umul(er,cc40)+umul(er2,cc4e));
    I e6=min(umul(er,cc6),umul(er,cc60)+umul(er2,cc6e));
    I ep=min(umul(er2,cp4),umul(er2,cp40)+umul(rd,cp4e));
    I term=umul(e4+ep,s6)+umul(e6,s8);
    E+=ceildiv(term,32);freqs++;
   }
   if(!(G>E+U(1,25))){std::cerr<<"FAIL "<<ui<<" "<<(long long)n<<" G="<<(double)G/Q<<" E="<<(double)E/Q<<"\n";return 1;}worst=min(worst,G-E);cells++;
  }
  if(ui%8==0)std::cerr<<ui<<" cells "<<cells<<" lower "<<show(worst)<<"\n";
 }
 I ref=0;for(int i=0;i<18;i++){I t=U(136,I(1)<<i),y=elo(t);ref+=udiv(Q-y,Q+y);}
 ref+=U(136,I(1)<<18);assert(ref+meanDef+U(1,1088)<=L(196,25));
 I tail=2*umul(ehi(L(25)),poly(16,L(3)))+umul(ehi(L(14)),poly(16,L(9,10)))+2*umul(ehi(L(25)),poly(45,L(1,2)))+2*umul(ehi(L(20)),poly(90,L(23,100)));
 assert(tail<U(1,1000)); I grid=ceildiv(4*upow(U(5,3),3),12*136*64);assert(grid<U(1,1000));
 std::cout<<"Fourier tail <= "<<show(tail)<<" grid error <= "<<show(grid)<<"\n";
 std::cout<<"reference deficit <= "<<show(ref)<<" lag deficit <= "<<show(meanDef)<<"\n";
 std::cout<<"PASS cells="<<cells<<" frequency cells="<<freqs<<" Gaussian minus error >="<<show(worst)<<" min a="<<show(lowamin)<<" min low variance="<<show(lowrat)<<"\n";
}

```
