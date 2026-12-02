# Exact reflected half-word finite certificate

Root #1, task #166, claim 7301351246. Stacked on the verified #296
head f3a8979044818d08858ebeb6a3abbf70e35de67b
(Research run 46557862807 success). Independent of the concurrent
whole-word shift replay: the stored integer contains only the left
half, and no operation reconstructs the complete word.

## Arithmetic invariant

For a nonnegative integer polynomial P supported on [0,2c] and
symmetric about c, choose radix B=2^p above its total mass. Write
V=P(B), A=V mod B^(c+1). The digits of A are exactly a_0,...,a_c.
For any w>=0, let h=min(w,c). Reverse the lowest h radix digits
of floor(A/B^(c-h)); call this small integer H. Then

    V mod B^(c+w+1) = E = A + B^(c+1) H.

The reason is that the extra digits are a_(c-1), a_(c-2), ...,
a_0, followed by zeros. The reversal is of the short extracted
slice only. For the actual symmetric mask 1+t X^w+X^(2w)
(t=0 for a pair; t=2 for a square), the NEW left half is

    (E + B^(2w)*(A mod B^(max(c+1-w,0))) + t B^w A)
      mod B^(c+w+1).

The middle and far shifted terms require no coefficient from the
old right half: for output index k<=c+w, their input indices
are respectively <=c and <=c-w. This is an exact congruence,
not an approximation. The far term is clipped before shifting.
If w>c, the extra halo is zero-padded automatically. The
unshifted term is the only one that ever reads reflected digits.
For equal-radius sums, add the two words modulo B^(c+1).
No giant polynomial-by-polynomial multiplication occurs.
Mass and radius guards reject any possible radix overflow or
invalid sum; their success is checked by execution, not assumed.

BBFM7HalfPackedArithmetic.lean supplies digit_mod, halo_eq,
extend_correct, maskWord_correct and fastMaskWord_eq.
The executable uses ordinary Nat shifts and bitwise masks.
BBFM7HalfPackedSource.lean identifies the exact digits with
the literal integer polynomial via the protected coefficient-list
encoding; it propagates nonnegativity, support, reflection,
actual mass, exact evaluation modulo the left-half radix power,
and the rejection flag. It assumes neither unimodality nor
LC of intermediate layer polynomials.
BBFM7HalfPackedReplay.lean uses #296 row_step, maskOps_poly,
and carry_false_of_lt, proves the layer invariant and a balanced
triple range check with only two boundary digits overlapping.
The exact center is already covered by protected unimodality,
and the right half and zero tail follow from source symmetry.
finite_through2047 is conditional ONLY on the literal Boolean
certificate 2047 8192 12 = true. The smaller certificate 128 512 9 is
now kept as an explicit hypothesis of the soundness transport theorem:
ordinary kernel replay exceeded the compiler memory budget, so no closed
acceptance certificate is asserted in this module.

## External reproducible exact arithmetic

The GMP diagnostic implements the same half-mask identity with
direct limb copy for the short reflected halo and exact bit shifts.
It checks mass < B after EVERY mask and carry, compares the root
mass with the independent protected packedEven mass recurrence,
checks the root radius, cross-checks all layer words against
full-word updates for the initial 64 rows, and checks all lower-half
triples including the center. The C++ implementation differs from
Lean in using direct GMP limbs, so timings are not kernel timings.

Completed initial runs:
- m<=128, p=512: 50235 triples, 9207 reflected halo digits, 2550
  mask/carry operations, 576 independent full-word layer checks,
  0 failures, 0.0278 s.
- m<=256, p=1024: 231803 triples, 23030 halo digits, 5621 operations,
  640 independent full-word layer checks, 0 failures, 0.299 s.
- FULL cutoff run completed: m=3..2047, p=8192, 12 layers,
  20972539 lower-half triples, all exact products, zero failures;
  245760 reflected halo digits and 53079 mask/carry operations;
  768 independent full-word layer checks at m<=64. Root mass and
  radius guards passed throughout. Wall 506.82 s, max RSS 515964 KiB.
  Final center 20481. Output:
  
      m=2047 p=8192 c=20481 triples=20972539 halo=245760 operations=53079 fullchecks=768 sec=506.806
      DONE m=2047 triples=20972539 halo=245760 operations=53079 exact_full_crosschecks=768 half_lane_updates=543330159 full_lane_updates=1086607239
      wall=506.82 maxrss=515964
  
  Log SHA256 69bfbc55c59199497678a51f4275c23cdccad9c466c04b6392d7944501e432d2.
  Source SHA256 e417d301e103b76c2275311064fcb8ba89c8499ab0e6e926340c3bbeacb96c4b
  (the local source contains two additional explanatory comments).
  The radius-only independent simulation matched all final geometry
  counts. Half-word upper bit bound 167788544 vs full 335568896.
  Lane-update counts are geometry, not measured memory bandwidth or
  runtime reductions. #377 uses a different faster approximate-
  interval comparison with exact fallback; no speed advantage over
  #377 is asserted.
- Independent direct packedEven recurrence cross-check (not the
  layered recurrence): through m=256 all 232064 lower-half digits
  match the exact multi-radix cache, with 231803 exact triples.
  Wall 1.86 s including the direct recurrence. To reproduce, add
  the following cache to the C++ program, initialize a vector of
  Cache of length d and call directStep(cache,m-1,0,p) after each
  row; compare cache[0].value modulo B^(s[0].c+1) to s[0].word.

      struct Cache {Z value=1,smooth=1;};
      static void directStep(std::vector<Cache>& e,unsigned q,unsigned r,size_t p){
        if((q&1)&&r+1<e.size())directStep(e,q/2,r+1,p);
        auto& s=e[r]; size_t w=p<<r;
        for(unsigned j=0;j<=v2(q+1);j++){Z sh=s.value<<(w<<(j+1));s.value+=sh;}
        Z old=s.smooth;s.smooth+=(old<<(w+1))+(old<<(2*w));
        if(r+1<e.size())s.value+=s.smooth*e[r+1].value;else s.value+=s.smooth;
      }

The full cutoff 2048 remains an analytic candidate, not yet a
kernel-proved all-region threshold. A successful external run
does NOT discharge the Boolean equality in Lean.

Reproducer (C++17, GMP). Save as half_packed.cpp; compile
g++ -O3 -std=c++17 half_packed.cpp -lgmpxx -lgmp -o half_packed
and run ./half_packed 2047.

```cpp
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <vector>
using Z=mpz_class;
struct State {Z word=1, mass=1; size_t c=0;};
static unsigned v2(unsigned x){assert(x);return __builtin_ctz(x);}
struct Op{size_t w; bool square;};
static void masks(std::vector<Op>& out,unsigned r,unsigned m,size_t w){
 if(!r){for(unsigned j=0;j<=v2(m+1);j++)out.push_back({w*(size_t(1)<<j),false});}
 else{out.push_back({w,true});if(m%2) masks(out,r-1,m/2,2*w);}
}
static void apply(State& s, Op op, size_t p, const Z& B, unsigned long long& halo){
 size_t c=s.c, w=op.w, lane=p/GMP_NUMB_BITS;
 s.mass <<= op.square?2:1;
 assert(s.mass<B);
 const size_t n=(c+w+1)*lane;
 Z ext=s.word, shift, twice;
 const size_t old=mpz_size(s.word.get_mpz_t());
 auto ptr=mpz_limbs_modify(ext.get_mpz_t(),n);
 std::fill(ptr+old,ptr+n,0);
 const auto src=mpz_limbs_read(s.word.get_mpz_t());
 for(size_t j=1;j<=std::min(w,c);j++){
   size_t a=(c-j)*lane,d=(c+j)*lane;
   if(a<old)std::memcpy(ptr+d,src+a,std::min(lane,old-a)*sizeof(mp_limb_t));
 }
 halo+=std::min(w,c);
 size_t used=n;while(used&&ptr[used-1]==0)--used;
 mpz_limbs_finish(ext.get_mpz_t(),used);
 if(c>=w){
   mpz_fdiv_r_2exp(shift.get_mpz_t(),s.word.get_mpz_t(),p*(c-w+1));
   mpz_mul_2exp(shift.get_mpz_t(),shift.get_mpz_t(),p*2*w);
   ext+=shift;
 }
 if(op.square){mpz_mul_2exp(twice.get_mpz_t(),s.word.get_mpz_t(),p*w+1);ext+=twice;}
 s.word=std::move(ext);s.c+=w;
 assert(mpz_sizeinbase(s.word.get_mpz_t(),2)<=(s.c+1)*p);
}
static void digit(const State& s,size_t k,size_t p,Z& out){
 if(k>2*s.c){out=0;return;} k=std::min(k,2*s.c-k);
 size_t n=p/GMP_NUMB_BITS,off=k*n,used=mpz_size(s.word.get_mpz_t());
 if(off>=used){out=0;return;}
 mpz_import(out.get_mpz_t(),std::min(n,used-off),-1,sizeof(mp_limb_t),0,GMP_NAIL_BITS,mpz_limbs_read(s.word.get_mpz_t())+off);
}
static unsigned center(unsigned m){unsigned c=0;for(unsigned w=1;w<=m;w*=2)c+=(m/w)*w;return c;}
int main(int argc,char**argv){
 unsigned M=argc>1?std::atoi(argv[1]):256;
 std::vector<Z> mass(M+1);mass[0]=1;
 for(unsigned m=1;m<=M;m++)mass[m]=(mass[m-1]<<(v2(m)+1))+(mass[m/2]<<(2*m));
 size_t p=((mpz_sizeinbase(mass[M].get_mpz_t(),2)+GMP_NUMB_BITS-1)/GMP_NUMB_BITS)*GMP_NUMB_BITS;
 Z B=Z(1)<<p;
 unsigned d=2;while((size_t(1)<<(d-1))<=M)++d;
 std::vector<State> s(d);std::vector<Z> full(d,1);unsigned long long cnt=0,halo=0,ops=0,fullchecks=0,writeFull=0,writeHalf=0;
 auto start=std::chrono::steady_clock::now();
 for(unsigned m=1;m<=M;m++){
   for(unsigned r=0;r<d;r++){
     std::vector<Op> v;masks(v,r,m-1,1);
     for(Op op:v){
       if(m<=64){Z orig=full[r],sh=orig<<(p*2*op.w);full[r]+=sh;if(op.square){sh=orig<<(p*op.w+1);full[r]+=sh;}}
       apply(s[r],op,p,B,halo);++ops;writeHalf+=s[r].c+1;writeFull+=2*s[r].c+1;
     }
   }
   for(int r=(int)d-1;r>=0;r--)if(m%(size_t(1)<<r)==0){
     assert(r+1<(int)d&&s[r].c==s[r+1].c);
     s[r].word+=s[r+1].word;s[r].mass+=s[r+1].mass;assert(s[r].mass<B);
     if(m<=64)full[r]+=full[r+1];
     ++ops;writeHalf+=s[r].c+1;writeFull+=2*s[r].c+1;
   }
   assert(s[0].mass==mass[m]&&s[0].c==center(m));
   if(m<=64){
     for(unsigned r=0;r<d;r++){
       Z tmp;mpz_fdiv_r_2exp(tmp.get_mpz_t(),full[r].get_mpz_t(),p*(s[r].c+1));assert(tmp==s[r].word);++fullchecks;
     }
   }
   if(m>=3){Z l,a,b;digit(s[0],0,p,l);digit(s[0],1,p,a);
     for(size_t k=1;k<=s[0].c;k++){digit(s[0],k+1,p,b);if(l*b>a*a){std::cerr<<"FAIL "<<m<<" "<<k<<"\n";return 2;}++cnt;l.swap(a);a.swap(b);}
   }
   if(m%128==0||m==M)std::cerr<<"m="<<m<<" p="<<p<<" c="<<s[0].c<<" triples="<<cnt<<" halo="<<halo<<" operations="<<ops<<" fullchecks="<<fullchecks<<" sec="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
 }
 std::cout<<"DONE m="<<M<<" triples="<<cnt<<" halo="<<halo<<" operations="<<ops<<" exact_full_crosschecks="<<fullchecks<<" half_lane_updates="<<writeHalf<<" full_lane_updates="<<writeFull<<"\n";
}
```

## Verification boundary

Local pinned Lean/Lake/gh unavailable and git ls-remote DNS failed.
Mandatory local check_research.py could not run; request exact-head
Research CI and independent review. All files added relative to main,
no protected or existing base source edits. No native shortcuts or
additional axioms. The full finite acceptance and analytic endpoints
remain open. Keep #166 and #1 open.
