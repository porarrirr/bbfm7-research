# Exact centered-Gaussian scalar certificate

Companion to `actual-centered-gaussian-saddle.md`. Save the fenced source as `BBFM7_phase_certificate.cpp`. Compile with assertions enabled:

    g++ -O2 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined BBFM7_phase_certificate.cpp -o /tmp/bbfm7_phase_certificate
    /tmp/bbfm7_phase_certificate

Executed output:

    Fourier tail <= 0.00294541 grid error <= 8.86495e-05
    reference deficit <= 8.76872 lag deficit <= 0.036422
    PASS cells=20224 frequency cells=10354688 Gaussian minus error >=0.0726712 min a=0.64674 min low variance=0.306935

External exact-integer scalar certificate only; analytical and Lean verification remain open.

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
   rows.push_back({j,tl,tu,pl,ph,vl,vh,v2l,rho,ratl,diff,vd,b3,b4,ai,mi});
  }
  for(int r=7;r<=12;r++)for(int q=0;q<32;q++){
   I n=(I(1)<<r)*(32+q)/32,N=(I(1)<<r)*(33+q)/32;
   if(n<272)continue;
   I Am=U(3,4096)+U(1,100000000); I A=U(4,4096)+U(1,100000000),D=U(6,4096*4096)+U(1,100000000),B=U(4,4096*4096)+U(1,100000000),C=U(8,I(4096)*4096*4096)+U(1,100000000);
   I rad=U(5,3),mean=3*Q/2,vl=0,vh=U(1,8192)+U(1,100000000),det=0,low=0;
   std::vector<T> rr;
   for(auto x:rows){
    I cap=udiv(N*x.ph,x.tl);
    rad=min(U(5,3),min(umul(x.rho,rad)+ceildiv(x.ph,4)+x.ai,ceildiv(cap,2)));
    mean=min(3*Q/2,min(umul(x.rho,mean)+ceildiv(x.ph,2)+x.mi,cap));
    A+=umul(x.diff,rad);Am+=umul(x.diff,mean);D+=umul(x.vd,mean);B+=x.b3;C+=x.b4;vh+=umul(2*x.tu,x.vh);
    if(x.j>=-3){I floor=Q-ceildiv(x.tu,n),w=lmul(x.tl,floor),d=lmul(w,min(2*x.vl,4*x.v2l));
     vl+=lmul(w,2*x.vl);det+=d;if(x.j<=0)low+=d;rr.push_back({x,floor});}
   }
   if(n==272)meanDef=max(meanDef,ceildiv(Am,272));
   assert(Q<=vl&&vl<=vh&&vh<=3*Q/2);
   I amin=ldiv(det-U(1,128*n),vh); assert(amin>=U(3,5));lowamin=min(lowamin,amin);
   I lr=ldiv(low-U(6,5*n),vh);assert(lr>=U(3,10));lowrat=min(lowrat,lr);
   I base=Q-udiv(3*D,2*vl*n);assert(base>0);
   I wz=udiv(umul(A,A),lmul(lpow(amin,2),lsqrt(amin)));wz=udiv(wz,vl*n);
   I z=udiv(wz,base);assert(z<Q);
   I G=lmul(lmul(lmul(L(6,5),base),Q-z),elo(ceildiv(z,2)));
   I cc4=udiv(C,24*lmul(vl,vl)*n),cp4=udiv(umul(A,B),6*lmul(vl,vl)*n),cc6=udiv(umul(B,B),72*lpow(vl,3)*n);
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
    I term=umul(es[0],umul(cc4,s6)+umul(cc6,s8))+umul(min(usqrt(es[1]),ehi(dbase)),umul(cp4,s6));
    E+=ceildiv(term,32);freqs++;
   }
   if(!(G>E+U(1,15))){std::cerr<<"FAIL "<<ui<<" "<<(long long)n<<" G="<<(double)G/Q<<" E="<<(double)E/Q<<"\n";return 1;}worst=min(worst,G-E);cells++;
  }
  if(ui%8==0)std::cerr<<ui<<" cells "<<cells<<" lower "<<show(worst)<<"\n";
 }
 I ref=0;for(int i=0;i<18;i++){I t=U(272,I(1)<<i),y=elo(t);ref+=udiv(Q-y,Q+y);}
 ref+=U(272,I(1)<<18);assert(ref+meanDef+U(1,2176)<=L(881,100));
 I tail=2*umul(ehi(L(25)),poly(16,L(3)))+umul(ehi(L(12)),poly(16,L(3,4)))+2*umul(ehi(L(20)),poly(128,L(4,25)));
 assert(tail<U(1,100)); I grid=ceildiv(4*upow(U(5,3),3),12*272*64);assert(grid<U(1,1000));
 std::cout<<"Fourier tail <= "<<show(tail)<<" grid error <= "<<show(grid)<<"\n";
 std::cout<<"reference deficit <= "<<show(ref)<<" lag deficit <= "<<show(meanDef)<<"\n";
 std::cout<<"PASS cells="<<cells<<" frequency cells="<<freqs<<" Gaussian minus error >="<<show(worst)<<" min a="<<show(lowamin)<<" min low variance="<<show(lowrat)<<"\n";
}
```
