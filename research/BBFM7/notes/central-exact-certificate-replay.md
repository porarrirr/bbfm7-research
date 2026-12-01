# Exact signed integer central-certificate replay

Root #1, task #178, central route #162, companion source path #174/#175/#176. Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. This is an independently checked arithmetic replacement for the central certificate, not a terminal proof or a claim that the full original certificate has been kernel-replayed.

## Mathematical result

For actual coarse prefix coefficients c_j>=0 of degree D, and rational y=n/q>0, form integer weights w_j=c_j n^j q^(D-j) on 0<=j<=D, zero elsewhere. T=sum w_j>0. Then p_j=w_j/T is exactly the normalized tilted coefficient; the common multiplier q^D cancels. Let S=2^60, B an integer numerator, R2 an integer square budget, xi in [0,D]. The condition in #162 is equivalent, at every integer j, to the signed integer inequality

    S*(2*w_j-w_(j-1)-w_(j+1)) >= B*(R2-(j-xi)^2)*T.

There is no rounding or sign ambiguity even when the RHS is negative. Checking j=-1..D+1 suffices. At j=-1, the left is -S*w_0<=0, hence R2<=(xi+1)^2; analogously R2<=(D+1-xi)^2 at D+1. The exterior RHS becomes only more negative and the exterior left is zero. This proves the entire infinite coefficient-index envelope. The executable checker in BBFM7CentralExactCertificate.lean recomputes T, checks the finite range with a bounded decidable proposition, and proves the normalized real inequality. Its rational-tilt normalization is explicit. No assumption of exact mode maximality is used for soundness.

Certificate search can use exact floor r_j=floor(S*w_j/T). Then S*Delta p >= 2*r_j-r_(j-1)-r_(j+1)-2, with two units rather than #162's mantissa error padding. Every accepted proposal in the test below is additionally replayed by the exact signed integer inequality, independently of floor correctness. This removes the central mantissa normalization and negative-tail proof obligations for an exact-integer replay; it does not make full replay cheap. For the original fast directed rounding method, the coordinate error of normalizing one-sided weights is <= epsilon when their total relative loss is <= epsilon: A(p-q)=(w-v)-(A-B)q, with 0<=w-v<=A-B<=epsilon*A and 0<=q<=1. This is stronger than the l1 factor-two estimate for each individual coordinate.

The exact rational tail budgets in #162 section 4 are also instantiated as closed propositions (outer_bad_budget, central_bad_budget, using decide +kernel, not native_decide). Independently recomputed with Python Fraction:
- p=3/8: T=5.26066657935394e-15, 4T/p^3=3.990313020191433e-13.
- p=9/10: T=7.603541804787727e-17, 4T/p^3=4.1720393990604813e-16.
Both full curvature-payment inequalities passed exactly.

## Independent executed test

Exact GMP rows and actual prefix jumps as in #162, no mantissa truncation. All 33 prefixes a=224..256, every index -1..D+1 (D=4608), for each of four rational tilts. In each case an integer R2,B,h8 and the true mode of exact weights were selected by the same scalar moment budget in #162. Each of the following includes 152163 signed exact comparisons:

    PASS M=256 y=4096 checks=152163 h8=590 R2=7456 B=65542 mode=2304 gamma=1
    PASS M=256 y=3687 checks=152163 h8=339 R2=3074 B=512016156 mode=901 gamma=3
    PASS M=256 y=3072 checks=152163 h8=161 R2=1076 B=6913310247 mode=567 gamma=2
    PASS M=256 y=2450 checks=152163 h8=85 R2=541 B=38250265966 mode=386 gamma=1
    TOTAL 608652

The denominator of each printed tilt is 4096, and B is in units 2^-60. The y=2450 endpoint also passes the exact 12-term log lower bound and shoulder inequality; endpoint slack about 8.6198271362. The first endpoint satisfies the center inclusion. Four tilts do NOT constitute an overlapping chain. No claim to reproduce #162's 4.9 billion checks, verify its whole 256-row certificate, or prove a new infinite region unconditionally.

### Reproducer

Copy the first C++ block of the immutable #162 companion note at c7a346bbd7b284d83f864ba81e6546bd1a46ab24 (exact-uniform-quadratic-transport-reproducer.md) through the definition of rows(int n), inclusive. Retain its Z/V, jump, conv, rows definitions. Replace everything after rows with the block below; compile with g++ -O3 -std=c++17 exact_central.cpp -lgmpxx -lgmp -o exact_central (do not use -DNDEBUG). Execute ./exact_central 256. The integer floor is only used to find proposed B and R2; the full exact cross-product is replayed independently.

```cpp
#include <numeric>
#include <cstdint>
#include <limits>
#include <cassert>
#include <cstdlib>
using I=int64_t;
constexpr int Q=4096;constexpr I S=I(1)<<60;
std::vector<V> pref(std::vector<V>const&P,int m){std::vector<V>ps;for(int a=m-32;a<=m;a++){auto c=P[a];for(int l=a+1;l<=m;l++)c=jump(c,l);ps.push_back(std::move(c));}return ps;}
struct Data {V w;Z sum;int mode;};
Data weights(V const&c,int num){int D=c.size()-1,g=std::gcd(num,Q),n=num/g,q=Q/g; Z v;mpz_ui_pow_ui(v.get_mpz_t(),q,D);Data r{V(D+3),0,0};for(int j=0;j<=D;j++){r.w[j+1]=c[j]*v;r.sum+=r.w[j+1];if(r.w[j+1]>r.w[r.mode+1])r.mode=j;if(j<D){mpz_divexact_ui(v.get_mpz_t(),v.get_mpz_t(),q);v*=n;}}return r;}
int isqrt(I a){int v=(int)std::sqrt((long double)a);while(I(v+1)*(v+1)<=a)v++;while(I(v)*v>a)v--;return v;}
struct Cert{int xi,gamma,h8,R2;I B,checks;};
Cert cert(std::vector<V>const&ps,int m,int num){int D=ps.back().size()-1;std::vector<Data>ds;std::vector<I>mn(D+2,std::numeric_limits<I>::max());std::vector<int>modes;I checks=0;for(auto&c:ps){auto d=weights(c,num);std::vector<I>r(D+3);for(int j=1;j<=D+1;j++){Z tmp=(d.w[j]<<60)/d.sum;r[j]=tmp.get_si();}for(int j=-1;j<=D+1;j++){I del=2*r[j+1]-(j>=0?r[j]:0)-(j<=D?r[j+2]:0)-2;int x=abs(j-d.mode);mn[x]=std::min(mn[x],del);}modes.push_back(d.mode);ds.push_back(std::move(d));}
int dp=0,dm=0;for(int a=0;a<=32;a++){int loss=modes.back()-modes[a];dp=std::max(dp,loss-(32-a));dm=std::max(dm,-loss);}int s4=INT32_MAX,gamma=0;for(int g=0;g<=dp+3;g++){int n=std::max(0,2*dp+1-2*g)+7;int s=2*(m+1)+8+4*(dm+g)*(dm+g)+n*n;if(s<s4){s4=s;gamma=g;}}int su8=isqrt(16LL*s4);if(I(su8)*su8<16LL*s4)su8++;I bmin=10*num>=9*Q?1LL<<16:1LL<<22;
auto test=[&](int R2)->I{I lb=bmin,ub=S;for(int x=0;x<(int)mn.size();x++){I d=mn[x];if(d==std::numeric_limits<I>::max())continue;I q=R2-I(x)*x;if(q>0){if(d<0)return 0;ub=std::min(ub,d/q);}else if(q==0){if(d<0)return 0;}else if(d<0)lb=std::max(lb,(-d-q-1)/(-q));if(lb>ub)return 0;}return ub;};int lo=0,hi=1;while(hi<D*D&&test(hi))hi*=2;while(hi-lo>1){int mid=(hi+lo)/2;if(test(mid))lo=mid;else hi=mid;}I b=test(lo);int h8=lo>=2?isqrt(64LL*(lo-2))-su8-4:-100000;assert(b>=bmin&&h8>=4);
for(auto&d:ds){Z bsum=d.sum*long(b);for(int j=-1;j<=D+1;j++){Z delta=2*d.w[j+1];if(j>=0)delta-=d.w[j];if(j<=D)delta-=d.w[j+2];long x=j-d.mode;assert((delta<<60)>=bsum*(lo-x*x));checks++;}}
return {modes.back(),gamma,h8,lo,b,checks};}
int main(int argc,char**argv){int m=argc>1?atoi(argv[1]):256;auto P=rows(m);auto ps=pref(P,m);I checks=0;for(int y:{4096,3687,3072,2450}){auto c=cert(ps,m,y);checks+=c.checks;std::cout<<"PASS M="<<m<<" y="<<y<<" checks="<<c.checks<<" h8="<<c.h8<<" R2="<<c.R2<<" B="<<c.B<<" mode="<<c.xi<<" gamma="<<c.gamma<<std::endl;}std::cout<<"TOTAL "<<checks<<std::endl;}
```

## Verification boundary

The Lean module is now kernel-verified locally: `python3 scripts/check_research.py --base origin/main` completed successfully (3243 jobs; `leanchecker` replayed every contribution and the audit reported no added axioms). The exact integer checker may be computationally expensive for a full replay. Need source-identified coefficient arrays for every prefix, store accepted rational tilt chains and xi_a,B,R2,gamma,h8, verify all envelope checks and overlap/endpoint inequalities in the kernel, then compose with the source moment and exact transport theorems. A hybrid approach using checked small chunks, or directed mantissas with a source-linked weight enclosure, may be necessary. The existing original-row replay in #179 is a distinct task. The actual normalized law and global signed inequality checker here target the central certificate, not a new path around the established candidates. No protected or pre-existing file changed. Keep #1 and #178 open until their actual acceptance criteria are met.

Pre-PR recheck: concurrent #182 now supplies a much more complete candidate for the fast rounded-array error proof, including the coordinate normalization estimate. Accordingly this branch removes its duplicate scalar rounding lemma and concentrates on the distinct, exact signed-integer fallback checker, the rational tilt identity, closed bad-event budgets, and independently replayed actual coarse prefixes. Prefer #182 for fast rounded arrays if verified. #181 addresses exact transport and #179 the original-row finite replay; do not duplicate either.
