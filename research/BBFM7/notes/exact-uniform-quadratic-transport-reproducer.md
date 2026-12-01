# Exact three-uniform transport reproducer

Companion to exact-uniform-quadratic-transport.md. The executed final run covered every M=256,...,511, all 33 actual coarse prefixes per tilt, and all their coefficient indices including the exterior neighboring indices.

    g++ -O3 -std=c++17 mask_full.cpp -lgmpxx -lgmp -o mask_full
    ./mask_full 256 511

Use a 64-bit GMP build with 64-bit limbs, no nails, and a C++ compiler with 128-bit integer support. Extract the C++ block below into mask_full.cpp. The explicit arguments are required.

Executed final summary:

    TOTAL checks=4948437054 certs=23508 fail=0 gap=0 lowfail=0 highfail=0 minh8=85 minB=65536

256 rows completed. The counts include proposed tilts that were rejected and retried; an accepted envelope exists at every chosen step, with no gap or endpoint failure. The program prints all row summaries. The earlier separate shoulder-only run starting near N=4 rather than y=1 also passed 4,379,116,104 coefficient lower-bound constructions and 20,480 proposed tilts, but the final y=1 run supersedes it. No finite sampling of the original unbounded rows is involved.

## Exactness and rounding proof

The literal polynomial recurrence used is P_0=1 and

    P_m=J_m P_(m-1)+(1+X)^(2m) P_floor(m/2)(X^2),
    J_m=sum_(j=0..2 lowbit(m)-1) X^(2j).

The binomial and sparse convolutions are exact GMP integer computations. Packed multiplication uses a digit base strictly greater than the product of the total coefficient masses, so every coefficient fits in a digit and the multiplication has no cross-digit carry. The tail prefix Q_(M,a) is computed by the literal intervening jumps, not by a recurrence for a different polynomial.

For each nonzero positive integer coefficient the program retains its leading 62-bit mantissa and an exact signed power of two. The truncation is downward and has relative loss <2^-61. Each power y^j is produced by exact 128-bit multiplication by the integer numerator, followed by downward normalization. The loss relative to its exact value is <=j*2^-61. Multiplying by the coefficient and normalizing costs at most two additional such losses. Thus each stored positive tilted weight is a lower bound with relative loss <=(D+2)*2^-61, where D is the common degree. Aligning all weights to the largest stored exponent discards <1 unit per weight, and the largest aligned mantissa is >=2^61. The total relative mass loss is therefore <=(2D+3)*2^-61. Normalizing the lower array changes the probability vector by l1 at most twice this fraction. Flooring to units 2^-60 adds <1 unit coordinatewise. In particular the exact probability at each index differs from its integer fixed-point representation by at most (4D+16)*2^-60.

The integer lower bound on Delta_a(j)*2^60 is computed as 2p[j]-p[j-1]-p[j+1]-4*(4D+16). The program collects the minimum of these lower bounds for each distance |j-xi_a| over all cutoffs. For a proposed integer R2, the inequality

    lower_bound >= B_integer*(R2-distance^2)

gives an integer upper bound on B_integer when the second factor is positive, a lower bound when it is negative and the lower bound is negative, and requires a nonnegative left side when it is zero. Integer division in each case rounds in the conservative direction. The interval of feasible B_integer must be nonempty and intersect [2^16,2^60] near y=1 or [2^22,2^60] elsewhere. The actual B is B_integer/2^60. Checking j=-1 and D+1 also certifies every farther outside index because the second factor is already negative there and decreases with distance.

All square-root bounds are integer square roots corrected by exact squaring. The candidate h8 is 8h, with

    h8=floor(sqrt(64(R2-2)))-ceil(sqrt(64 S0))-4.

The bounds on S0 and the interval overlap are the explicit ones in the companion proof. Floating point only selects trial rational tilts and initial square-root guesses, never accepts an inequality. The start is exactly y=1 and endpoint comparisons use GMP rationals. The tested exponents y are at least 3/8 and at most 1.

For M<=511, D<=2*511*9=9198; the doubling search has R2<2D^2<10^9. Signed second-difference numerators fit in int64 since each normalized integer probability is at most 2^60. Aligned integer sums fit in 128 bits since there are at most D+1 mantissas less than 2^62; the shifted probability numerator has at most 122 bits. Products of two mantissas have at most 124 bits. The integer S0 numerator fits int32 even using the coarse bounds Dplus,Dminus<=D and gamma<=D+3: its largest two square terms are bounded by 4(2D+3)^2+(2D+8)^2, whose sum plus 2(M+1)+8 is less than 2^31. Interval comparisons and root corrections use signed 64-bit arithmetic. The reported checks count uses signed 64-bit arithmetic.

The scalar bad-event budgets are independently reproducible in Python:

```python
from fractions import Fraction as F
from math import comb
for p,r,C,probden,errden in [
    (F(3,8), F(4,7), 33, 10**13, 10**12),
    (F(9,10), F(10,19), 100, 10**15, 10**14),
]:
    assert 8*r**256 < F(1,2)
    T = C*r**65 + sum(comb(128,j)*p**j*(1-p)**(128-j) for j in range(3)) + 16*C*r**257
    assert T < F(1,probden)
    assert 4*T/p**3 < F(1,errden)
    B = F(1,2**(44 if p==F(9,10) else 38))
    assert B*(2-10**9*T)-4*T/p**3 > B
    print(float(T), float(4*T/p**3))
```

## C++ reproducer (executed version, with comments clarified)

```cpp
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <cmath>
#include <algorithm>
using Z=mpz_class; using V=std::vector<Z>;
V jump(V const &p,int m){int L=2*(m&-m);V q(p.size()+2*(L-1));for(int k=0;k<(int)q.size();k++){if(k>=2)q[k]=q[k-2];if(k<(int)p.size())q[k]+=p[k];if(k>=2*L && k-2*L<(int)p.size())q[k]-=p[k-2*L];}return q;}
V conv(V const &p,V const &q){Z a=0,b=0,A=0,B=0;for(auto &x:p)A+=x;for(auto &x:q)B+=x;A*=B;int bits=mpz_sizeinbase(A.get_mpz_t(),2)+1;int limbs=(bits+GMP_NUMB_BITS-1)/GMP_NUMB_BITS;int shift=limbs*GMP_NUMB_BITS;std::vector<mp_limb_t> pa(p.size()*limbs),pb(q.size()*limbs),pc((p.size()+q.size()-1)*limbs);size_t count;for(size_t i=0;i<p.size();i++)mpz_export(pa.data()+i*limbs,&count,-1,sizeof(mp_limb_t),0,0,p[i].get_mpz_t());for(size_t i=0;i<q.size();i++)mpz_export(pb.data()+i*limbs,&count,-1,sizeof(mp_limb_t),0,0,q[i].get_mpz_t());mpz_import(a.get_mpz_t(),pa.size(),-1,sizeof(mp_limb_t),0,0,pa.data());mpz_import(b.get_mpz_t(),pb.size(),-1,sizeof(mp_limb_t),0,0,pb.data());a*=b;mpz_export(pc.data(),&count,-1,sizeof(mp_limb_t),0,0,a.get_mpz_t());V r(p.size()+q.size()-1);for(size_t i=0;i<r.size();i++)mpz_import(r[i].get_mpz_t(),limbs,-1,sizeof(mp_limb_t),0,0,pc.data()+i*limbs);return r;}
std::vector<V> rows(int n){std::vector<V>P(1,V(1,1));for(int m=1;m<=n;m++){auto A=jump(P.back(),m);V B(2*P[m/2].size()-1);for(size_t j=0;j<P[m/2].size();j++)B[2*j]=P[m/2][j];V C(2*m+1);C[0]=1;for(int k=1;k<=2*m;k++){C[k]=C[k-1]*(2*m-k+1);C[k]/=k;} B=conv(B,C);if(A.size()!=B.size())abort();for(size_t k=0;k<A.size();k++)A[k]+=B[k];P.push_back(std::move(A));}return P;}
#include <cstdint>
#include <limits>
#include <cassert>
#include <cstdlib>
#include <tuple>
using U=uint64_t; using I=__int128_t; using W=__uint128_t;
constexpr int Q=4096; constexpr U SCALE=U(1)<<60, BMIN=U(1)<<16;
struct F{U m;int e;};
int bits(W a){U h=(U)(a>>64);if(h)return 128-__builtin_clzll(h);U l=(U)a;return l?64-__builtin_clzll(l):0;}
F normal(W a,int e){int k=bits(a)-62;if(!a)return {0,0};return {(U)(k>=0?a>>k:a<<(-k)),e+k};}
F exact(Z const& a){if(a==0)return {0,0};int k=mpz_sizeinbase(a.get_mpz_t(),2)-62; Z b;if(k>0)mpz_fdiv_q_2exp(b.get_mpz_t(),a.get_mpz_t(),k);else mpz_mul_2exp(b.get_mpz_t(),a.get_mpz_t(),-k);return {b.get_ui(),k};}
F mul(F a,F b){return normal(W(a.m)*b.m,a.e+b.e);}
std::vector<F> powers(int D,int num){std::vector<F> r(D+1);r[0]={U(1)<<61,-61};for(int j=1;j<=D;j++)r[j]=normal(W(r[j-1].m)*num,r[j-1].e-12);return r;}
struct Prefix{std::vector<F> c;};
std::vector<Prefix> pref(std::vector<V> const&P,int m){std::vector<Prefix> out;for(int a=m-32;a<=m;a++){V q=P[a];for(int l=a+1;l<=m;l++)q=jump(q,l);Prefix r;for(auto &v:q)r.c.push_back(exact(v));out.push_back(std::move(r));}return out;}
int mode(Prefix const& q,std::vector<F>const&p){F mx{0,-100000};int mode=0;for(int j=0;j<(int)p.size();j++){auto v=mul(q.c[j],p[j]);if(v.m&&(v.e>mx.e||(v.e==mx.e&&v.m>mx.m))){mx=v;mode=j;}}return mode;}
int isqrt(int64_t a){int v=(int)std::sqrt((long double)a);while((int64_t)(v+1)*(v+1)<=a)v++;while((int64_t)v*v>a)v--;return v;}
struct Cert{int mode=0,gamma=0,h8=0,R2=0;U B=0;int dplus=0,dminus=0;long long checks=0;};
Cert cert(std::vector<Prefix> const& ps,int m,int num){
 int D=ps.back().c.size()-1;auto pow=powers(D,num);std::vector<int> modes;std::vector<int64_t> minD(D+2,std::numeric_limits<int64_t>::max());
 std::vector<F>w(D+1);std::vector<U> r(D+3);long long checks=0;
 for(auto&q:ps){int imax=0;F mx{0,-100000};for(int j=0;j<=D;j++){w[j]=mul(q.c[j],pow[j]);auto v=w[j];if(v.m&&(v.e>mx.e||(v.e==mx.e&&v.m>mx.m))){mx=v;imax=j;}}
  modes.push_back(imax);W sum=0;for(int j=0;j<=D;j++){int sh=mx.e-w[j].e;r[j+1]=w[j].m&&sh<64?w[j].m>>sh:0;sum+=r[j+1];}r[0]=r[D+2]=0;assert(sum>0);for(int j=1;j<=D+1;j++)r[j]=(U)((W(r[j])<<60)/sum);
  // indices -1..D+1 (zero padded neighbors). Each probability error <= (4D+16)/SCALE.
  int64_t err=4LL*(4LL*D+16);for(int j=-1;j<=D+1;j++){int64_t d=2*(int64_t)r[j+1]-(j>=0?(int64_t)r[j]:0)-(j<=D?(int64_t)r[j+2]:0)-err;int x=abs(j-imax);minD[x]=std::min(minD[x],d);checks++;}
 }
 int dplus=0,dminus=0;for(int a=0;a<=32;a++){int loss=modes.back()-modes[a];dplus=std::max(dplus,loss-(32-a));dminus=std::max(dminus,-loss);}
 // s4 = 4 S0, with gamma selected by the exact integer minimum.
 int s4=INT32_MAX,gamma=0;for(int g=0;g<=dplus+3;g++){int n=std::max(0,2*dplus+1-2*g)+7;int s=2*(m+1)+8+4*(dminus+g)*(dminus+g)+n*n;if(s<s4){s4=s;gamma=g;}}
 int su8=isqrt(16LL*s4);if(1LL*su8*su8<16LL*s4)su8++;
 const U bmin=10*num>=9*Q?BMIN:(U(1)<<22);
 auto test=[&](int R2)->U{U lb=bmin,ub=SCALE;for(int x=0;x<(int)minD.size();x++){if(minD[x]==std::numeric_limits<int64_t>::max())continue;int64_t d=minD[x],q=R2-1LL*x*x;if(q>0){if(d<0)return 0;ub=std::min(ub,(U)(d/q));}else if(q==0){if(d<0)return 0;}else if(d<0)lb=std::max(lb,(U)((-d-q-1)/(-q)));if(lb>ub)return 0;}return ub;};
 int lo=0,hi=1;while(hi<D*D && test(hi))hi*=2;while(hi-lo>1){int mid=(hi+lo)/2;if(test(mid))lo=mid;else hi=mid;}U b=test(lo);int h8=lo>=2?isqrt(64LL*(lo-2))-su8-4:-100000;
 return {modes.back(),gamma,h8,lo,b,dplus,dminus,checks};
}
int main(int argc,char**argv){int lo=argc>1?atoi(argv[1]):128,hi=argc>2?atoi(argv[2]):255;auto P=rows(hi);long long total=0,certs=0;int minh=100000;long long gaps=0,lowfail=0,highfail=0;U minB=SCALE;int fail=0;for(int m=lo;m<=hi;m++){auto ps=pref(P,m);int D=P[m].size()-1;
 // Start at y=1. End near N=132. Choices can use floating point; verification does not.
 int start=Q,end=std::max(3*Q/8,(int)std::floor(Q*std::exp(-132.0/m)));int y=start;auto c=cert(ps,m,y);total+=c.checks;certs++;int ncert=1;int mh=c.h8;bool ok=c.B>=BMIN&&c.h8>=4;minB=std::min(minB,c.B);int firstMode=c.mode,firstG=c.gamma,firstH=c.h8;
 // The first interval contains the true center, including q=1,2.
 if(8LL*(abs(D/2-c.mode+c.gamma)+1)>c.h8)lowfail++;
 while(y>end && ok){
  int step=std::min(y-end, std::max(1,(int)((1.3*std::max(c.h8,4)/8.0)*y/(2.0*m))));
  auto rough=[&](int s){int yy=y-s;int mm=mode(ps.back(),powers(D,yy));return std::abs(c.mode-mm)+(m+1)*double(s)/(2*yy);};
  while(step<y-end && rough(std::min(y-end,step*2))<1.5*c.h8/8.0)step=std::min(y-end,step*2);
  Cert n;while(true){int yy=y-step;n=cert(ps,m,yy);total+=n.checks;certs++;ncert++;
   int diff=abs(c.mode-c.gamma-n.mode+n.gamma);bool overlap=8LL*diff*yy+4LL*(m+1)*step<=1LL*(c.h8+n.h8)*yy;
   if(n.B>=BMIN&&n.h8>=4&&overlap){y=yy;c=n;mh=std::min(mh,c.h8);minB=std::min(minB,c.B);break;}
   if(step<=1){ok=false;gaps++;std::cout<<"FAIL GAP m="<<m<<" y="<<y<<" next="<<yy<<" h8="<<c.h8<<","<<n.h8<<" d="<<diff<<" R2="<<n.R2<<" dp="<<n.dplus<<" dm="<<n.dminus<<std::endl;break;}step=std::max(1,step/2);
  }
 }
 if(!ok){fail++;}else {minh=std::min(minh,mh);
  mpq_class x(Q-y,Q),t=0,p=1;x.canonicalize();for(int j=1;j<=12;j++){p*=x;t+=p/j;}bool tilt=t>=mpq_class(128,m);
  mpq_class mu=0,zz(y,Q);zz.canonicalize();for(int w=1;w<=m;w*=2){mu+=2*(m/w)*w*zz/(1+zz);zz*=zz;}
  bool shoulder=mpq_class(8*(c.mode-c.gamma)-c.h8,8)<=mu-mpq_class(5*(m+1),128);
  if(!tilt||!shoulder){highfail++;std::cout<<"END NO m="<<m<<" y="<<y<<" tilt="<<tilt<<" shoulder="<<shoulder<<" xi="<<c.mode<<" g="<<c.gamma<<" h8="<<c.h8<<" delta="<<mpq_class(mu-mpq_class(8*(c.mode-c.gamma)-c.h8,8)).get_d()<<std::endl;}
 }
 std::cout<<"ROW "<<m<<" ok="<<ok<<" start/end="<<start<<","<<y<<" certs="<<ncert<<" minh8="<<mh<<" first="<<firstMode<<","<<firstG<<","<<firstH<<" last="<<c.mode<<","<<c.gamma<<","<<c.h8<<" B="<<c.B<<std::endl;
 }
 std::cout<<"TOTAL checks="<<total<<" certs="<<certs<<" fail="<<fail<<" gap="<<gaps<<" lowfail="<<lowfail<<" highfail="<<highfail<<" minh8="<<minh<<" minB="<<minB<<std::endl;
}
```

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
