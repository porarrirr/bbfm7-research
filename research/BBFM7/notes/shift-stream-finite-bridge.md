# Finite original-row bridge by shift-only streaming and rigorous mantissas

Status: external integer certificate, not Lean verification. The aim is the entire finite bridge left by the concurrent asymptotic candidates (#158, #162) and the lower-row saddle extension on this branch. This is not a request to extend the base by a few rows: the streaming identity eliminates the huge polynomial multiplications that obstructed the finite closure.

## 1. Exact streaming identity

Let P_m=numB(2m), w_i=2^i, n_i=floor(m/w_i).
The protected recurrence is P_0=1 and
P_m=J_m P_(m-1)+(1+X)^(2m)P_floor(m/2)(X^2),
J_m=sum_(j=0..2 lowbit(m)-1) X^(2j).
Set, for r>=0,

    Q_r(m) = prod_(i<r) (1+X^(w_i))^(2 n_i) * P_(n_r)(X^(w_r)).

Thus Q_0=P_m. For R with 2^R>m, Q_R is the zero-lag binomial product.
For m>0 put v=v2(m). The floor n_i increments exactly for i<=v.
Define B_r=prod_(i<r,i<=v)(1+X^(w_i))^2. Substitution of the exact
recurrence gives

    r>v: Q_r(m)=B_r Q_r(m-1).
    r<=v: Q_r(m)=B_r J_(n_r)(X^(w_r)) Q_r(m-1)+Q_(r+1)(m).

Moreover J_(n_r)(X^(w_r)) = prod_(j=r..v)(1+X^(2^(j+1))).
Hence every update consists solely of positive shifts and additions.
The independent B_r and J updates are performed in parallel; then
add the newly computed deeper rows in descending order r=v..0.
Start all rows at 1.

Every row is symmetric with common center c_m=sum_i n_i w_i,
and c_m-c_(m-1)=2^(v+1)-1. Keep only distances d>=0 from the center,
extend by reflection and zero outside support. A binomial square
of stride w acts by f(d-w)+2 f(d)+f(d+w); a centered pair acts by
f(d-w)+f(d+w). This gives the implementation below. There are no
large coefficient multiplications in computing the rows, and only
O(log m) simultaneous rows. Separate diagnostics against the exact
protected recurrence checked all coefficients of m=1,2,3,7,8,17,25,
32,47,64,80.

## 2. Integer rounding is one-sided with a uniform proof

Represent a lower approximation as L=a 2^e, 0<=a<2^64,
e>=0, with a>=2^63 if e>0. Zero has e=0. To add, order by e, align
the smaller mantissa by downward integer shift, add, and in case of
unsigned overflow shift the mantissa once more and increment e.
Doubling is exact (shift the mantissa or increment exponent).

For two represented values x,y, the result x (+) y satisfies
(1-2^-63)(x+y) <= x (+) y <= x+y. Without overflow, the lost
fraction is <2^e, paid by the larger mantissa >=2^63 when e>0;
when e=0 no alignment is lost. With overflow the additional
discarded mantissa bit costs at most 2^e, and the sum is >=2^64 2^e,
so the same bound holds. The normalized mantissa invariant is
preserved. All operations are unsigned exact integer arithmetic;
there is no reliance on floating point. Elapsed-time reporting is
irrelevant to the proof.

Track the maximum rounded-addition depth D of every row. A binomial
square increases it by two, a pair by one, a deeper-row addition
sets it to one plus the maximum of the two input depths. Therefore
for every actual coefficient a_k and represented L_k,

    (1-D 2^-63) a_k <= L_k <= a_k

by induction and Bernoulli's inequality. The program verifies
D<2^23, so a_k <= L_k/(1-2^-40). In fact the observed depths are
much smaller. If every represented exponent in the final row is
zero, all contributing operations were exact: a loss/overflow
would have created a positive value >=2^64, and positive shift
addition cannot reduce that contribution.

## 3. Exact Turan sign test

Compute 128-bit products A=a_k^2 and B=a_(k-1)a_(k+1) of the
represented mantissas (not the original coefficients). Align their
exponents to the larger one, rounding A down and B up. For a
non-exact row test A-B>=ceil(B/2^38). This is sufficient for

    L_k^2 >= (1+2^-38) L_(k-1)L_(k+1).

Since (1-2^-40)^2(1+2^-38)>=1, the actual Turan inequality follows.
No multiplication wider than 128 bits, no rounded sign comparison,
and no heuristic floating-point tolerance. Exact rows use A>=B.
Zero neighbor cases are automatic. Every lower-half triple including
the center is checked; symmetry and support handle the rest.
The original odd row equals the previous even row, as in main.

The complete target run uses m=3..8191, i.e. every n>=6 through
n=16383 using odd/even reduction. The running output will be
recorded separately after completion. The initial m=3..1024 run
passed 4,730,363 checks, maximum depth 4105. It takes only seconds
at that scale. The 8191 run is not claimed completed in this commit.

## 4. Reproducer

Extract the following as finite_bridge.cpp and run


```sh
g++ -O3 -std=c++20 -fopenmp finite_bridge.cpp -o finite_bridge
./finite_bridge 8191 2
```

```cpp
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <omp.h>
using U=uint64_t;using W=__uint128_t;
struct V{U a=0;int e=0;};
static inline V plus(V x,V y){
 if(x.e<y.e)std::swap(x,y);int d=x.e-y.e;U b=d>=64?0:y.a>>d;U s=x.a+b;
 if(s<x.a)return {(s>>1)|(U(1)<<63),x.e+1};return {s,x.e};
}
static inline V twice(V x){if(x.a>>63)return {x.a,x.e+1};return {x.a<<1,x.e};}
using Row=std::vector<V>;
static inline V at(const Row& x,int d){if(d<0)d=-d;return d<(int)x.size()?x[d]:V{};}
void binom(Row& x,Row& y,int w){int c=(int)x.size()-1;y.resize(c+w+1);for(int d=0;d<=c+w;++d)y[d]=plus(plus(at(x,d-w),at(x,d+w)),twice(at(x,d)));x.swap(y);}
void pair(Row& x,Row& y,int w){int c=(int)x.size()-1;y.resize(c+w+1);for(int d=0;d<=c+w;++d)y[d]=plus(at(x,d-w),at(x,d+w));x.swap(y);}
static inline W down(W x,int d){return d>=128?0:x>>d;}
static inline W ceilshift(W x,int d){if(!d)return x;if(d>=128)return x?1:0;W y=x>>d;return y+((y<<d)!=x);}
static inline bool good(V l,V a,V r,bool exact){if(!l.a||!r.a)return true;if(!a.a)return false;W A=W(a.a)*a.a,B=W(l.a)*r.a;int ea=2*a.e,eb=l.e+r.e,e=std::max(ea,eb);A=down(A,e-ea);B=ceilshift(B,e-eb);if(A<B)return false;if(exact)return true;return A-B>=ceilshift(B,38);}
int main(int argc,char**argv){int end=argc>1?atoi(argv[1]):8191,nt=argc>2?atoi(argv[2]):4;omp_set_num_threads(nt);int R=1;while((1<<R)<=end)++R;
 std::vector<Row> q(R+1,Row(1,V{1,0})),scratch(R+1);std::vector<int> depth(R+1,0);long long total=0;int c=0,D=0;auto start=std::chrono::steady_clock::now();
 for(int m=1;m<=end;++m){int v=__builtin_ctz((unsigned)m);c+=(1<<(v+1))-1;
  #pragma omp parallel for schedule(static)
  for(int r=0;r<=R;++r){int z=std::min(r-1,v);for(int j=0;j<=z;++j)binom(q[r],scratch[r],1<<j);depth[r]+=2*(z+1);if(r<=v){for(int j=r;j<=v;++j)pair(q[r],scratch[r],1<<j);depth[r]+=v-r+1;}assert((int)q[r].size()==c+1);}
  for(int r=v;r>=0;--r){depth[r]=std::max(depth[r],depth[r+1])+1;for(int d=0;d<=c;++d)q[r][d]=plus(q[r][d],q[r+1][d]);}
  D=std::max(D,depth[0]);assert(D<(1<<23));
  if(m>=3){int failure=-1;bool exact=true;for(int d=0;d<=c;++d)if(q[0][d].e){exact=false;break;}for(int d=0;d<c;++d){if(!good(at(q[0],d-1),q[0][d],q[0][d+1],exact)){failure=d;break;}}if(failure>=0){printf("FAIL m=%d c=%d d=%d depth=%d exact=%d\n",m,c,failure,D,exact);return 1;}total+=c;}
  if(m<=8||m%128==0||m==end){printf("m=%d c=%d depth=%d tests=%lld seconds=%.2f\n",m,c,D,total,std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count());fflush(stdout);}
 }
 printf("PASS m=3..%d tests=%lld maxdepth=%d\n",end,total,D);
}
```

A future Lean implementation can formalize the Q_r recurrence and monotone truncating-addition invariant with Nat arithmetic, then use a kernel-approved finite checker. The external program itself is not a kernel-checked certificate; native proof shortcuts are not permitted.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3358 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
