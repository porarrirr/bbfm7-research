# Exact dyadic cached packed numerator replay

Refs #1, #166, #46, #179, #269, #276, #286, #290, #291. New mathematical replay construction and external GMP integer computation; not yet a verified Lean theorem or terminal result.

## Change of algorithm

The protected `BinaryCertificate.packedEven` and `numB_eq_of_packed` already prove exact radix evaluation determines the actual coefficient polynomial if the total mass is below the base. Re-evaluating packedEven recursively for every row, however, duplicates child evaluations. The scalar and block interval streams #179/#290 also advance all layers on every step.

Instead maintain a cache at scale r: q=floor(m/2^r), B=b^(2^r), V=P_q(B), S=(1+B)^(2q). Advance this entry only when q changes. When going from q to q+1, the child floor((q+1)/2) changes iff q is odd. First advance the child if needed. Then

    S' = S + 2 B S + B^2 S
    V' = V product_(j=0..v2(q+1)) (1+B^(2^(j+1))) + S' Vchild.

This is the exact protected recurrence, with the NEW child. Multiply each jump factor by shifted addition, not by constructing all coefficients or re-enumerating partitions. No rounding, mantissa exponent alignment, trusted certificate file, or global rounding-error budget. The cache at radix 1 simultaneously computes the exact mass; require mass < b for each checked row. The finite cap is explicit and prevents use of a missing nontrivial child. All shifts of dyadic radix powers are exact ordinary Nat arithmetic.

In `BBFM7LazyExactPacked.lean`, `step_rep` proves the candidate cache invariant for arbitrary capacities, `decode_value` proves exact balanced radix extraction, and `certificate_sound` connects a literal executable Boolean to every original source coefficient triple. Balanced extraction recursively divides at the halfway power, so the total significant input-word volume at any depth is bounded by that of the original word plus padding (as opposed to repeatedly extracting individual digits from the entire word). The Lean checker checks the whole decoded row, including padding. All code uses ordinary kernel operations. The closed `acceptance64` candidate is kept in `BBFM7LazyExactPacked.lean` itself, uses ordinary `decide +kernel`, and extends source coverage through n=129 when kernel-verified. Keeping it in the same module avoids an extra all-import kernel-replay environment. `finite_through2047` is conditional on the explicitly unproved `certificate 2047 8192 11 = true`. The lower cutoff is motivated by #286 and #291; those do not yet establish every analytic region above 2048.

## Independent GMP computation

The following C++17 program computes the exact carry-free word with a fixed power-of-two radix chosen from the exact mass at the final row. At small rows it verifies the extracted digits sum to the independently computed mass. The mass recurrence is monotone, so this choice of radix suffices for every row. Coefficient comparisons use GMP integer multiplication, not a floating-point tolerance. Use the optional full flag for all interior coefficients rather than just the lower half. GMP limb extraction here is an external implementation, not the Lean balanced decoding algorithm.

```cpp
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <chrono>
#include <cstdlib>
#include <cassert>
using namespace std;
struct Entry {mpz_class val=1, smooth=1;};
unsigned v2(unsigned n){return __builtin_ctz(n);}
void update(vector<Entry>& E,unsigned q,unsigned r,unsigned p){
 if((q&1)&&r+1<E.size()) update(E,q/2,r+1,p);
 auto &s=E[r]; unsigned long d=(unsigned long)p<<r;
 for(unsigned j=0;j<=v2(q+1);j++){
   mpz_class tmp=s.val<<(d<<(j+1)); s.val+=tmp;
 }
 mpz_class old=s.smooth;
 s.smooth += (old<<(d+1))+(old<<(2*d));
 if(r+1<E.size()) s.val+=s.smooth*E[r+1].val;
 else s.val+=s.smooth;
}
unsigned center(unsigned m){
 unsigned c=0;for(unsigned w=1;w<=m;w*=2)c+=m/w*w;return c;
}
int main(int argc,char** argv){
 unsigned M=argc>1?atoi(argv[1]):128;
 bool full=argc>2&&atoi(argv[2]);
 vector<mpz_class> mass(M+1); mass[0]=1;
 for(unsigned m=1;m<=M;m++)
   mass[m]=(mass[m-1]<<(v2(m)+1))+(mass[m/2]<<(2*m));
 unsigned p=mpz_sizeinbase(mass[M].get_mpz_t(),2);
 p=((p+63)/64)*64;
 vector<Entry> E(2+__builtin_clz(1)-__builtin_clz(M));
 auto now=chrono::steady_clock::now();
 size_t checks=0;unsigned long peak=0;mpz_class x,y,z;
 for(unsigned m=1;m<=M;m++){
  update(E,m-1,0,p);
  unsigned c=center(m);auto &V=E[0].val;
  if(m<=16){
   mpz_class v=V,sum=0;
   for(unsigned k=0;k<=2*c;k++){
    mpz_class a;mpz_fdiv_r_2exp(a.get_mpz_t(),v.get_mpz_t(),p);
    sum+=a;v>>=p;
   }
   assert(sum==mass[m]&&v==0);
  }
  if(m>=3){
   auto digit=[&](unsigned k,mpz_class& a){
    unsigned long off=(unsigned long)k*p/GMP_NUMB_BITS,n=p/GMP_NUMB_BITS;
    auto ptr=mpz_limbs_read(V.get_mpz_t());size_t used=mpz_size(V.get_mpz_t());
    if(off>=used){a=0;return;}n=min(n,used-off);
    mpz_import(a.get_mpz_t(),n,-1,sizeof(mp_limb_t),0,GMP_NAIL_BITS,ptr+off);
   };
   digit(0,x);digit(1,y);
   for(unsigned k=1;k<=(full?2*c-1:c);k++){
    digit(k+1,z);
    if(x*z>y*y){cerr<<"FAIL "<<m<<" "<<k<<endl;return 2;}
    x.swap(y);y.swap(z);checks++;
   }
  }
  peak=max(peak,(unsigned long)mpz_sizeinbase(V.get_mpz_t(),2));
  if(m%32==0||m==M)cerr<<"m="<<m<<" p="<<p<<" c="<<c<<" tests="<<checks
    <<" bits="<<peak<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 }
}
```

Compile `g++ -O3 bbfm_lazy.cpp -lgmpxx -lgmp -o bbfm_lazy`. Independent runs (original code used separate full-loop compilation):

- `./bbfm_lazy 128 0`: 50,235 lower-half comparisons, 0.145 s, 1,048,596 peak bits.
- `./bbfm_lazy 256 1`: 463,352 full interior comparisons, 1.656 s, 4,718,617 peak bits.
- `./bbfm_lazy 512 0`: 1,053,947 lower-half comparisons, 17.740 s, 20,971,552 peak bits.
- No failure in the tested rows. These are machine-specific external timings, not Lean kernel speed measurements. They do not extend the already completed external scan of #160.

For m=2047, exact mass bit length is 8174 and c=20481. The rounded-up lane width p=8192 gives a maximum complete coefficient-word bound of (2c+1)*p=335,568,896 bits (about 40 MiB). Balanced decoding padding can reach 65536 digits, whose power-of-two split limit is 64 MiB; these particular numerals fit the pinned kernel's default 128 MB limit described in #290. This says nothing about kernel multiplication, division, sharing, memory or elapsed time. For larger cutoffs exact packed replay may exceed practical resources. The full m=2047 run was NOT performed in this session.

## Remaining obligations and verification

- Verify the cache and decoding theorems and the closed m=64 candidate under pinned Research CI. Then measure resources and extend using separate checked checkpoints rather than assuming the giant final equality is inexpensive.
- Actual proof of all finite rows through m=2047, and actual proof of all direct-source analytical regions beginning at m=2048, remain unresolved. The full conditional endpoint is not a terminal theorem.
- Main base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27; no dependency on #290 or other unverified PRs, no protected source changes. Local Lean/Lake/gh absent; mandatory local check_research.py cannot execute. GitHub connector equivalents used for branch and board actions. Keep #166 and #1 open.
