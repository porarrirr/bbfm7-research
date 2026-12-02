# Exact half-word finite bridge and bounded-product verification

Root #1, task #166, claim 7301346233. Dependencies: #296 pinned head
f3a8979044818d08858ebeb6a3abbf70e35de67b (Research 46557862807 success);
unchanged exact cache module from #294 pinned head
a46e89add001eeacffbcde9d34d0db3e56dfb054 (Research 46568586167 success).
Main inspected: 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

## Executed exact finite computation

The complete reduced finite bridge, every m=3..2047 and every
1<=k<=center(2m), passed in the following independent C++ GMP
implementation. 20,972,539 lower-half Turan inequalities, no failures,
no exact-product fallback. The first 128 rows were cross-checked against
the independently generated exact large-radix convolution recurrence:
100,608 compared coefficients all equal. Elapsed 161.046 seconds for the
complete run (external C++ only, no Lean benchmark). This is NOT new
mathematical coverage beyond the earlier full external scan #160; the new
result is a much cheaper exact computation for the reduced analytic cutoff,
and a different source-linked kernel-checker candidate.

| m | cumulative lower-half inequalities | elapsed seconds |
|---:|---:|---:|
| 128 | 50235 | 0.348177 |
| 256 | 231803 | 0.452672 |
| 512 | 1053947 | 1.36499 |
| 1024 | 4730363 | 14.5615 |
| 1536 | 11551483 | 71.955 |
| 1920 | 18419899 | 136.569 |
| 2047 | 20972539 | 161.046 |

Same-container comparison against #294's exact fixed-radix
multiplication/cache implementation, compiled with the same
g++ -O3 -march=native options: 1,053,947 lower-half comparisons
through m=512 in 16.5542 seconds versus 1.36499 seconds on this
run (12.13-fold). The new time includes the independent first-128
coefficient audit, unlike the baseline. The two runs were sequential;
no claim about Lean speed is made.

## Why the algorithm is exact

Let C=center(4094)=20481. The ring homomorphism to polynomials modulo
X^(C+2) preserves every coefficient required for the reduced finite bridge,
including the right neighbor of every checked center. Work throughout with
exact nonnegative coefficient lanes. At each row m the literal mass is
A_m=P_m(1), computed by A_0=1,
A_m=2^(v2(m)+1) A_(m-1)+2^(2m) A_floor(m/2).
Use radix B=2^(64*p), where p=ceil(bit_length(A_m)/64). Every layer of
ShiftStream.row is nonnegative and coefficientwise bounded by P_m:
row_step with the always-present root carry, or directly the nested
all-even summand expansion at the successive dyadic child, shows this
by iterating row r m >= row (r+1) m (the base source recurrence at
the relevant half-index gives its first step). Each intermediate
positive shift factor has constant coefficient one, so its coefficients
are also bounded by the completed layer. Thus all lane values are
strictly below B, even while forming the masks and carries.
When p grows, insert zero high limbs in each lane; this does not change
a coefficient. Process each shift-add in descending disjoint chunks
of at most the shift distance, so no overwritten input is read.
The carry addition uses the already updated next layer. No integer
polynomial multiplication is required. No high coefficient can enter
a lower coefficient through a nonnegative polynomial shift or addition.
The full-degree data of old rows are kept only until the fixed cap,
not incorrectly truncated at their smaller current center.

For a coefficient a>0 put e=max(0,bit_length(a)-48), l=floor(a/2^e),
u=l if e=0, otherwise l+1. For a=0 set both to zero.
Then l*2^e <= a <= u*2^e. The sufficient test for neighboring a,b,c is

    u_a u_c 2^(e_a+e_c) <= l_b^2 2^(2e_b).

It is exact: it implies a*c<=b^2, and any inconclusive comparison falls
back to the full exact products. Cancel the common power of two.
The implementation uses unsigned 128-bit products and division/remainder
by powers of two instead of overflowing shifts. Every tested triple
passed the 48-bit test, so the fallback was never needed. This is not
floating point and does not assume a lower bound on the Turan margin.

## New Lean candidate and verification boundary

BBFM7WholewordFinite.lean uses the CI-verified #294 cache (not yet the
external modular layer implementation). Its new checker discards the upper
word at the true row center plus two digits, then recursively divides
the lower word into two pieces, keeping two overlapping digits on the left.
For a block of h centers, the left contains h+2 coefficients; the right
begins at coefficient h. The proof checkTree_sound covers every triple,
including the two adjacent to each split. digit_mod and digit_div prove
that the input bits correspond to the original digit positions, and
source_digit identifies these with the protected numB coefficients.
The binary-search shift uses ordinary kernel Nat shift reduction rather
than a per-bit log2 recursion. bounds and quickCheck_sound are general
exact outward integer interval comparisons. The full fallback is retained.
rowCheck_sound reflects the lower half through the protected shape.
certificate_sound uses #294's audited exact cache and the new checker.
The additional module BBFM7ModularFiniteStream.lean now implements the
actual fixed-radix modular shift-only layer recurrence, using #296's
maskOps_poly and row_step. value_eval identifies each layer with its
exact integer evaluation. pairWord_spec and next_rep prove the modular
invariant, where intermediate carries do not matter at all: only the
final source coefficient digit identity needs a bound on the mass.
A separate radix-one exact stream computes that mass. rowCheck_mod
proves that once-truncated data give exactly the same source Boolean.
BBFM7WholewordFiniteBase.lean exposes the soundness interface for a
certificate 96 384 642 8=true hypothesis. The certificate equality itself
is intentionally not asserted here: direct kernel replay exceeded the
compiler memory budget, so an optimized later certificate must supply it.
The complete source endpoint finite_through4095 likewise requires only
certificate 2047 8192 20483 12=true. Neither equality is established.

The external implementation also uses adaptive radix width and disjoint
GMP limb blocks. Those extra execution optimizations are NOT implemented
in the Lean checker; fixed-radix modular arithmetic is. No measured
Lean speedup or full kernel acceptance is claimed.
Do not use the external result as a proof premise. No local Lean/Lake/gh,
direct git DNS failed; mandatory local check_research.py and local axiom
audit could not run. Pinned CI and independent review required. No new
unconditional finite interval claimed before that CI. Keep #166/#1 open.

## Reproducer (executed)

Save as half_stream.cpp, compile with a 64-bit GMP build:

    g++ -O3 -march=native half_stream.cpp -lgmpxx -lgmp -o half_stream
    ./half_stream 2047

```cpp
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <chrono>
#include <cassert>
#include <cstring>
#include <algorithm>
using namespace std;
using L=mp_limb_t; using V=vector<L>;
static_assert(GMP_NUMB_BITS==64 && GMP_NAIL_BITS==0);
unsigned v2(unsigned n){return __builtin_ctz(n);}
unsigned center(unsigned m){unsigned c=0;for(unsigned w=1;w<=m;w*=2)c+=(m/w)*w;return c;}
void shiftadd(V &a,size_t w,size_t p,size_t cap){
 size_t old=a.size()/p, len=min(cap,old+w); if(w>=len)return;
 a.resize(len*p); size_t count=min(old,len-w), off=w*p;
 while(count){size_t n=min(count,w), start=count-n;
  L cy=mpn_add_n(a.data()+off+start*p,a.data()+off+start*p,a.data()+start*p,n*p);
  assert(cy==0); count=start;
 }
}
void widen(V &a,size_t oldp,size_t newp){
 if(oldp==newp)return;size_t n=a.size()/oldp; a.resize(n*newp);
 for(size_t i=n;i--;){memmove(a.data()+i*newp,a.data()+i*oldp,oldp*sizeof(L));memset(a.data()+i*newp+oldp,0,(newp-oldp)*sizeof(L));}
}
void add(V&a,const V&b){assert(a.size()==b.size());assert(mpn_add_n(a.data(),a.data(),b.data(),a.size())==0);}
size_t used(const L*x,size_t n){while(n&&!x[n-1])--n;return n;}
struct Mant{L lo,hi;size_t e;};
Mant mant(const L*x,size_t n){n=used(x,n);if(!n)return{0,0,0};size_t bits=(n-1)*64+(64-__builtin_clzl(x[n-1]));if(bits<=48)return{x[0],x[0],0};size_t e=bits-48,i=e/64,s=e%64;L y=x[i]>>s;if(s&&i+1<n)y|=x[i+1]<<(64-s);return{y,y+1,e};}
bool compare(Mant a,Mant b,Mant c){using U=__uint128_t;U x=U(a.hi)*c.hi,y=U(b.lo)*b.lo;size_t e=a.e+c.e,f=2*b.e;if(e>f){size_t d=e-f;return d>=128?x==0:x<=(y>>d);}size_t d=f-e;if(d>=128)return x==0||y!=0;U q=x>>d;return q<y||(q==y&&((q<<d)==x));}
struct Entry {mpz_class val=1,smooth=1;};
void independent(vector<Entry>&E,unsigned q,unsigned r,unsigned p){if((q&1)&&r+1<E.size())independent(E,q/2,r+1,p);auto&s=E[r];unsigned long d=(unsigned long)p<<r;for(unsigned j=0;j<=v2(q+1);j++){mpz_class t=s.val<<(d<<(j+1));s.val+=t;}mpz_class old=s.smooth;s.smooth+=(old<<(d+1))+(old<<(2*d));s.val+=s.smooth*(r+1<E.size()?E[r+1].val:mpz_class(1));}
int main(int argc,char**argv){unsigned M=argc>1?atoi(argv[1]):2047;size_t cap=center(M)+2,levels=2+(31-__builtin_clz(M));vector<mpz_class> mass(M+1);mass[0]=1;for(unsigned m=1;m<=M;m++)mass[m]=(mass[m-1]<<(v2(m)+1))+(mass[m/2]<<(2*m));size_t p=1;vector<V> rows(levels,V(1,1));vector<Entry> ref(9);auto start=chrono::steady_clock::now();size_t tests=0,fallback=0,matches=0;mpz_class x,y,z;vector<Mant> ms;
 for(unsigned m=1;m<=M;m++){
  size_t np=(mpz_sizeinbase(mass[m].get_mpz_t(),2)+63)/64;if(np>p){for(auto &a:rows)widen(a,p,np);p=np;}
  unsigned v=v2(m);
  for(size_t r=0;r<levels;r++){
   auto &a=rows[r];for(unsigned j=0;j<min<size_t>(r,v+1);j++){shiftadd(a,1ULL<<j,p,cap);shiftadd(a,1ULL<<j,p,cap);}
   if(r<=v)for(unsigned j=r;j<=v;j++)shiftadd(a,1ULL<<(j+1),p,cap);
  }
  for(int r=v;r>=0;r--)add(rows[r],rows[r+1]);
  unsigned c=center(m);assert(rows[0].size()/p==min<size_t>(cap,2*c+1));
  if(m<=min(128u,M)){independent(ref,m-1,0,1024);auto &a=rows[0];auto ptr=mpz_limbs_read(ref[0].val.get_mpz_t());size_t n=mpz_size(ref[0].val.get_mpz_t());for(size_t i=0;i<a.size()/p;i++){for(size_t j=0;j<p;j++){size_t off=i*16+j;assert(a[i*p+j]==(off<n?ptr[off]:0));}matches++;}}
  if(m>=3){auto &a=rows[0];ms.resize(c+2);for(unsigned i=0;i<=c+1;i++)ms[i]=mant(a.data()+i*p,p);for(unsigned k=1;k<=c;k++){if(!compare(ms[k-1],ms[k],ms[k+1])){fallback++;mpz_import(x.get_mpz_t(),p,-1,sizeof(L),0,0,a.data()+(k-1)*p);mpz_import(y.get_mpz_t(),p,-1,sizeof(L),0,0,a.data()+k*p);mpz_import(z.get_mpz_t(),p,-1,sizeof(L),0,0,a.data()+(k+1)*p);if(x*z>y*y){cerr<<"FAIL "<<m<<" "<<k<<endl;return 2;}}tests++;}}
  if(m%128==0||m==M)cerr<<"m="<<m<<" p="<<p<<" c="<<c<<" tests="<<tests<<" exact_fallback="<<fallback<<" independent_matches="<<matches<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
}
```

The reproducer assumes M>=3 and the recorded 2047 upper endpoint. In
particular the first-128 comparison uses its own 1024-bit reference
radix (the actual coefficients in these rows fit that radix). Do not
compile with NDEBUG because the checked GMP carry additions use assert.
