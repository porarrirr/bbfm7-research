# BBFM7: capped conditional variance and two-level Fourier tail, 208 <= N <= 272

Ref #1; continuation of actual-centered-gaussian-saddle.md (#154). Incorporates #153's conditional-variance recursion and adds finite-cap variance via a mixture of discrete uniforms plus a stronger two-level Fourier-tail budget. This is a mathematical proof candidate with executed exact external arithmetic, not a Lean proof. No terminal claim.

## Conditional capped moments (new)

Let E be the conditional lag excess, with support 0,...,M and nonincreasing masses f(e), as follows from the actual completion weights and r^e. Set f(M+1)=0. Define weights w_K=(K+1)(f(K)-f(K+1)) for K=0,...,M. They are nonnegative and sum to 1. The mixture of uniforms on {0,...,K} with those weights is exactly f, by telescoping. Consequently, writing Z for the mixture's K,

    E[E]=E[Z]/2 <= M/2,
    E[E^2]=E[Z^2]/3+E[Z]/6,
    Var(E)<= (M/3+1/6) E[Z] - (E[Z])^2/4 <= (M/3+1/6)^2.

This improves the usual deterministic interval standard-deviation bound near high dyadic strides, without assuming independence or equality with an untruncated geometric law.

Let p=p_i, X=p*l_i, Y=p*E. For a parameter box take cap>=m_i*p_i. In addition to the tail-ratio bounds mu_i and R_i from the main note, the conditional mean of Y is in [0,cm], cm=min(mu_i,cap/2), and conditional sd<=ca=min(R_i,cap/3+p/6). The conditional rounding correction has sd<=p/4. By law of total variance (as in #153),

    sd(X_i)^2 <= ca^2+(rho_i sd(X_(i-1))+p_i/4+cm/2)^2.

The other cap is sd(X_i)<=cap/2. Since R_i^2<=1/2 and rho<=1/2, cm<=1/2, p<=1/2, the new uniform recursion cap is 5/4: 1/2+(5/8+1/8+1/4)^2=3/2<25/16. For the mean let oldmean>=E[p_i L_i] from rho*mean+p_i/2. Using conditional E[Y]<=p_i(m_i-L_i)/2, obtain

    E X_i <= min(3/2, cap, oldmean+mu_i, (cap+oldmean)/2).

The 208..272 certificate uses both improvements along with the main note's centered Gaussian integration and MGF damping. It uses 256 u-boxes, 64 dyadic subdivisions for N, and frequency width 1/64. Coarser 160/192 trials or the finer 192 trial failed their sufficient error budgets; these are not counterexamples to BBFM7.

## Stronger tail for the lower N band

The low-frequency region up to |theta|<=1/w* has the same exp(-s^2/10) bound; the Gaussian mixture has exp(-3s^2/10). Starting at s>=16, pay their combined tails by 2 exp(-25) integral_0^infty (16+t)^2 exp(-3t)dt.

For 1/w*<=|theta|<=1/2 choose the largest dyadic w<=1/|theta|. Both w and w/2 exist, w<=w*, and w|theta|>1/2. Each group at either stride damps by exp(-(stride*theta)^2/8), since v(lambda*stride)>=3/16 and v(2lambda*stride)>=8/81. Use at least (1-3/N)m/stride groups after deletions. The product over the TWO levels damps by

    exp(-(1-3/N) * 3 m |theta|/32) <= exp(-s)

because N>=208 and V<=3 N L^2/2. (This is substantially stronger than using a single level.) The tail s>=16 costs exp(-16) integral_0^infty (16+t)^2 exp(-t)dt.

For 1/2<=|theta|<=pi, sin(theta/2)^2>=|theta|/10: on [1/2,1] use sin(theta/2)>=(23/24)*theta/2; on [1,pi] use sin(theta/2)>=theta/pi. Since lambda<=1/8, v(lambda)>=6/25 (exp(1/8)<4/3). Except on l_0>m/2, there are m-2 >= 15m/16 unit bits. Their total exponent is >= m|theta|/24, and the exceptional probability <= (5/8)^(m/2)<=exp(-3m/16)<=exp(-m|theta|/24), since pi<4. Thus modulus <=2 exp(-m|theta|/24)<=2 exp(-2s/5). This part starts at s>=4 sqrt(208)>56, so pay 2 exp(-22) integral_0^infty (56+t)^2 exp(-2t/5)dt.

The summed order-two tail budget is <1/1000. The grid multiplier correction remains <1/1000. The density bound b'<3 follows by integrating the low Gaussian envelope to infinity and the medium exponential envelope starting at s>=sqrt(N)>=14, plus the high-frequency bound above with the s^2 weight removed.

## Candidate result and evidence

All boxes certify G-E>1/20. Hence d'>1/20-1/1000-1/1000=6/125; b'<3; AM-GM gives relative Turan margin >1/(128 V)>=1/(128 m^2). This joins the previous 272..8192 band at a common endpoint, giving the same proposed margin on 208<=N<=8192 and 0<lambda<=1/8. The actual-mean endpoint at N=208 is at least c-8.5m: exact reference deficit plus lag deficit plus 1/1664 for deletions is <=17/2. This covers farther toward the center than our previous c-8.81m, and than #155's c-8.75m paper-level endpoint. It does NOT close the remaining shoulder or the finite bridge. Analytic source-level formalization and Lean kernel verification remain open. #153's conditional variance is used as a mathematical argument, not as an assumed verified theorem.

Executed exact-arithmetic output, using the command below with assertions and UBSan:

    Fourier tail <= 3.75016e-05 grid error <= 0.000115926
    reference deficit <= 8.38171 lag deficit <= 0.0400746
    PASS cells=7168 frequency cells=7340032 G-E=0.063307 min a=0.6492 min low variance=0.307159

The combined two certificates cover 27392 continuous parameter boxes and 17694720 frequency boxes. Save the source below as BBFM7_phase_certificate_208.cpp:

    g++ -O2 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined BBFM7_phase_certificate_208.cpp -o /tmp/bbfm208
    /tmp/bbfm208

No Lean/Lake/gh in this execution environment. No protected files changed, no terminal claim, keep #1 open. Next: a genuinely non-Gaussian exact shoulder argument (effective counts around 10 to 208), feasible finite closure, and full formalization.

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
struct R {int j; I tl,tu,pl,ph,vl,vh,v2l,rho,ratl,diff,vd,b3,b4,ai,mi;};
struct T {R r; I floor;};
struct S {I det,gain,loss,rho,ph;};
// Decimal conversion is used only for reporting; all checks use integers.
// Integral of (a+t)^2 exp(-b*t), using a lower bound b.
I poly(int a,I b){return udiv(L(a*a),b)+udiv(L(2*a),lpow(b,2))+udiv(L(2),lpow(b,3));}
long double show(I a){return (long double)a/(long double)Q;}
int main(){
 I worst=Q,lowrat=Q,lowamin=Q,meanDef=0; long long cells=0,freqs=0;
 for(int ui=0;ui<256;ui++){
  std::vector<R> rows;
  for(int j=-12;j<=6;j++){
   I tl=L(256+ui,512),tu=L(257+ui,512);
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
   rows.push_back({j,tl,tu,pl,ph,vl,vh,v2l,rho,ratl,diff,vd,b3,b4,ai,mi});
  }
  for(int r=7;r<=12;r++)for(int q=0;q<64;q++){
   I n=(I(1)<<r)*(64+q)/64,N=(I(1)<<r)*(65+q)/64;
   if(n<208||n>=272)continue;
   I Am=U(3,4096)+U(1,100000000); I A=U(4,4096)+U(1,100000000),D=U(6,4096*4096)+U(1,100000000),B=U(4,4096*4096)+U(1,100000000),C=U(8,I(4096)*4096*4096)+U(1,100000000);
   I rad=U(5,4),mean=3*Q/2,vl=0,vh=U(1,8192)+U(1,100000000),det=0,low=0;
   std::vector<T> rr;
   for(auto x:rows){
    I cap=udiv(N*x.ph,x.tl);
    I cm=min(x.mi,ceildiv(cap,2)); I ca=min(x.ai,ceildiv(cap,3)+ceildiv(x.ph,6));
    rad=min(U(5,4),min(usqrt(upow(ca,2)+upow(umul(x.rho,rad)+ceildiv(x.ph,4)+ceildiv(cm,2),2)),ceildiv(cap,2)));
    I oldmean=umul(x.rho,mean)+ceildiv(x.ph,2);mean=min(3*Q/2,min(min(oldmean+x.mi,ceildiv(cap+oldmean,2)),cap));
    A+=umul(x.diff,rad);Am+=umul(x.diff,mean);D+=umul(x.vd,mean);B+=x.b3;C+=x.b4;vh+=umul(2*x.tu,x.vh);
    if(x.j>=-3){I floor=Q-ceildiv(x.tu,n),w=lmul(x.tl,floor),d=lmul(w,min(2*x.vl,4*x.v2l));
     vl+=lmul(w,2*x.vl);det+=d;if(x.j<=0)low+=d;rr.push_back({x,floor});}
   }
   if(n==208)meanDef=max(meanDef,ceildiv(Am,208));
   assert(Q<=vl&&vl<=vh&&vh<=3*Q/2);
   I amin=ldiv(det-U(1,128*n),vh); assert(amin>=U(3,5));lowamin=min(lowamin,amin);
   I lr=ldiv(low-U(6,5*n),vh);assert(lr>=U(3,10));lowrat=min(lowrat,lr);
   I base=Q-udiv(3*D,2*vl*n);assert(base>0);
   I wz=udiv(umul(A,A),lmul(lpow(amin,2),lsqrt(amin)));wz=udiv(wz,vl*n);
   I z=udiv(wz,base);assert(z<Q);
   I G=lmul(lmul(lmul(L(6,5),base),Q-z),elo(ceildiv(z,2)));
   I cc4=udiv(C,24*lmul(vl,vl)*n),cp4=udiv(umul(A,B),6*lmul(vl,vl)*n),cc6=udiv(umul(B,B),72*lpow(vl,3)*n);
   I E=0;
   for(int si=0;si<16*64;si++){
    I sl=L(si,64),su=L(si+1,64),s2=upow(su,2),s6=upow(su,6),s8=upow(su,8);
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
    I term=umul(es[0],umul(cc4,s6)+umul(cc6,s8))+umul(min(usqrt(es[1]),ehi(dbase)),umul(cp4,s6));
    E+=ceildiv(term,64);freqs++;
   }
   if(!(G>E+U(1,20))){std::cerr<<"FAIL "<<ui<<" "<<(long long)n<<" G="<<(double)G/Q<<" E="<<(double)E/Q<<"\n";return 1;}worst=min(worst,G-E);cells++;
  }
  if(ui%8==0)std::cerr<<ui<<" cells "<<cells<<" lower "<<show(worst)<<"\n";
 }
 I ref=0;for(int i=0;i<18;i++){I t=U(208,I(1)<<i),y=elo(t);ref+=udiv(Q-y,Q+y);}
 ref+=U(208,I(1)<<18);assert(ref+meanDef+U(1,1664)<=L(17,2));
 I tail=2*umul(ehi(L(25)),poly(16,L(3)))+umul(ehi(L(16)),poly(16,L(1)))+2*umul(ehi(L(22)),poly(56,L(2,5)));
 assert(tail<U(1,1000)); I grid=ceildiv(4*upow(U(5,3),3),12*208*64);assert(grid<U(1,1000));
 std::cout<<"Fourier tail <= "<<show(tail)<<" grid error <= "<<show(grid)<<"\n";
 std::cout<<"reference deficit <= "<<show(ref)<<" lag deficit <= "<<show(meanDef)<<"\n";
 std::cout<<"PASS cells="<<cells<<" frequency cells="<<freqs<<" G-E="<<show(worst)<<" min a="<<show(lowamin)<<" min low variance="<<show(lowrat)<<"\n";
}
```
