# [BBFM7] Split the literal accept128 decision, without changing its statement

Refs #1, #166, #392, #394. Claim 7309771773. Base is exact #394 repair b83161b8c341a4bfa2c27a1e4ac7ad152d4601bf, whose Research 46635499164 built the source recurrence and rangeCertificate_sound (standard axiom list only) but failed at accept128: the Decidable instance did not reduce to isTrue or isFalse. This is a simplification failure, not a false certificate or a confirmed memory-limit event.

The new proof candidates advance_append_checked, replay_append_checked and join_range_checked compose adjacent checks with identical p,N,d. The source state at the right-hand interval is exactly the state obtained by advancing the left-hand state, by structural induction. Boolean conjunction is associative. Therefore checking every one of (0,8],(8,16],...,(120,128] implies the original rangeCertificate 0 128 512 1026 8 = true, without external assumptions. The existing accept128, source_through257 and source_through4095 statements are preserved verbatim. Later ranges are unchanged. Distinct theorem declarations delimit kernel work; the largest new subrange contains 6,356 triple checks versus 50,235 in the original monolithic decision. This is not a measured reduction in kernel RSS; the 16 prefix regenerations perform 1,088 row advances rather than 128. Prefix regeneration remains a scaling obstacle beyond the pilot.

## Executed diagnostic

On the actual fixed radix 2^512, modulus 2^(512*1026), depth 8, independent C++/GMP execution of the lazy carry updates reproduced a single traversal at every visited root. Each split tested its own lower-half coefficients (including the center halo), with the same leading 48-bit directed test and exact fallback. Output: 50,235 comparisons, zero failures, zero exact fallbacks, 1,088 independent-segment row advances, wall 1.0008 s, peak RSS 10,104 KiB. This is not Lean runtime or new coefficient coverage. The aggregate proof and all 16 decisions remain uncompiled locally.

The following reproducer uses exact GMP shifts and products. It shares the same batched recurrence as the existing #394 executable; comparison with the single traversal tests the split schedule, not independent correctness of that recurrence (its Lean soundness was compiled in the previous CI).

```cpp
#include <gmpxx.h>
#include <cassert>
#include <chrono>
#include <iostream>
#include <vector>
#include <algorithm>
using Z=mpz_class;
static const unsigned p=512,N=1026,d=8,cap=p*N;
static const Z b=Z(1)<<p;
Z clip(const Z& x){Z y;mpz_fdiv_r_2exp(y.get_mpz_t(),x.get_mpz_t(),cap);return y;}
Z powz(const Z& x,unsigned n){Z y;mpz_pow_ui(y.get_mpz_t(),x.get_mpz_t(),n);return y;}
unsigned center(unsigned m){unsigned c=0;for(unsigned w=1;w<=m;w*=2)c+=m/w*w;return c;}
Z jump(Z x,unsigned stride,unsigned q){for(unsigned j=0;j<=unsigned(__builtin_ctz(q+1));++j){Z y=x<<(stride<<(j+1));x=clip(x+y);}return x;}
struct S{Z root=1;std::vector<Z> cache,fac;S():cache(d,1),fac(d,1){for(unsigned r=0;r<d;r++)for(unsigned j=0;j<=r;j++)fac[r]=clip(fac[r]*powz(1+(Z(1)<<(p<<j)),1u<<(r+1-j)));}
void update(unsigned r,unsigned q){assert(r<d);if(q&1)update(r+1,q/2);cache[r]=clip(cache[r]*fac[r]);if(q&1)cache[r]=clip(jump(cache[r],p<<(r+1),q/2)+cache[r+1]);}
void step(unsigned m){update(0,m);root=clip(jump(root,p,m)+cache[0]);}};
Z digit(const Z& x,unsigned i){Z y;mpz_fdiv_q_2exp(y.get_mpz_t(),x.get_mpz_t(),p*i);mpz_fdiv_r_2exp(y.get_mpz_t(),y.get_mpz_t(),p);return y;}
unsigned expn(const Z& x){unsigned bits=mpz_sizeinbase(x.get_mpz_t(),2);return bits>48?bits-48:0;}
Z low(const Z& x,unsigned e){return x>>e;}
Z high(const Z& x,unsigned e){return (x>>e)+(e!=0);}
bool triple(const Z& a,const Z& b,const Z& c,bool& fallback){unsigned ea=expn(a),eb=expn(b),ec=expn(c);Z l=high(a,ea)*high(c,ec),r=low(b,eb)*low(b,eb);unsigned e=ea+ec,f=2*eb;bool pass=e<=f?l<=(r<<(f-e)):(l<<(e-f))<=r;if(pass)return true;fallback=true;return a*c<=b*b;}
int main(){auto start=std::chrono::steady_clock::now();std::vector<Z> mass(129);mass[0]=1;for(unsigned m=1;m<=128;m++)mass[m]=(mass[m-1]<<(1+__builtin_ctz(m)))+(mass[m/2]<<(2*m));std::vector<Z> root(129);S all;root[0]=all.root;for(unsigned m=1;m<=128;m++){all.step(m-1);root[m]=all.root;assert(mass[m]<b&&center(m)+2<=N);}
size_t count=0,fallbacks=0,advances=0;for(unsigned lo=0;lo<128;lo+=8){S s;size_t checks=0;for(unsigned m=1;m<=lo+8;m++){s.step(m-1);advances++;assert(s.root==root[m]);if(m<=lo||m<3)continue;for(unsigned k=1;k<=center(m);k++){bool fallback=false;assert(triple(digit(s.root,k-1),digit(s.root,k),digit(s.root,k+1),fallback));fallbacks+=fallback;checks++;}}std::cout<<lo<<".."<<lo+8<<": "<<checks<<" comparisons\n";count+=checks;}
std::cout<<"DONE checks="<<count<<" fallback="<<fallbacks<<" row_advances="<<advances<<" wall="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";}
```

Compile with `g++ -O3 -std=c++17 split128.cpp -lgmpxx -lgmp -o split128` and run `/usr/bin/time -f 'rss_kib=%M' ./split128`.

Local lean, lake, elan, gh are unavailable, GitHub and installer DNS failed again. Mandatory local verification and final audit cannot be performed here. No new PR. If the existing #394 head is unchanged, submit the isolated split repair as a fast-forward for Research CI; do not interpret a running CI or external scan as a proof. If the composition module fails, repair its exact diagnostics; if a subrange fails, isolate the first one and distinguish kernel reduction error from actual memory failure. Keep #166 and #1 open.
