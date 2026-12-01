# [BBFM7] Reflected 77-bit checkpoints: complete external diagnostic

Refs #1, #166, #269, #296, #394. Independent resource diagnostic; no Lean theorem or new PR. Main pinned 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. #394 repair b83161b8c341a4bfa2c27a1e4ac7ad152d4601bf is already undergoing Research 46635499164; do not interrupt it. The active rounded checkpoint attempt on #166 (7309590108) can reuse this reflection/serialization diagnostic.

## Why the present exact range split can still be expensive

The pinned Lean v4.34.0-rc2 source (src/kernel/type_checker.cpp, type_checker::whnf and reduce_nat) caches numeric simplifications in m_st->m_whnf. Each #394 range regenerates the prefix. Let c(m)=sum over dyadic w<=m of floor(m/w)*w. Every coefficient of P_m=numB(2m) from 0 through 2c(m) is positive: induct on m using the nonnegative recurrence and the term (1+X)^(2m)*P_floor(m/2)(X^2), whose intervals of positive coefficients overlap and cover the whole support. The constant coefficient strictly increases by the positive constant coefficient of the child. With B=2^p above mass and truncation at B^N, distinct root words have at least p*min(2c(m),N-1)+1 bits. For the final literal range (lo,hi,p,N,d)=(1920,2047,8192,20483,11), sum over m=1..2046 of floor(p*min(2c(m),N-1)/8)+1 = about 29,679 MiB; the prefix alone is about 27,159 MiB. This is a lower bound on aggregate distinct root numeral payload, not a measured RSS or a proof that all values are live simultaneously. If retained in a single kernel cache it exceeds the CI's -M6144 setting, even before other intermediate words and tree checks. Smaller independent intervals that regenerate the whole prefix cannot solve that particular aggregate cost.

## Reuse existing verified checkpoint soundness

#296 exact head 0b2ffc1e9e9edfa9705f8a9526a4c9683caaf535 (Research 46581197240 success) supplies the actual shift-only recurrence, Mantissa.addDown and directed comparison soundness. #269 exact head 70904270cf9611ba10ac5903686200b7e60d8b89 (Research 46570374574 success) supplies CheckedCheckpoints.accept_sound: a successful chunk check from a represented source snapshot verifies the complete destination snapshot, propagates LayerRep, and proves the original coefficient inequality on the chunk. No trust in external snapshots is needed if each equality and check is actually discharged by the kernel.

Each layer's array is symmetric about c(m). The initial arrays are symmetric; applying a pair mask 1+X^(2w) or square (1+X^w)^2 shifts the center by w. In centered coordinates the two end inputs are exchanged by reflection, and the middle stays fixed. addDown is commutative: if the exponents differ the larger exponent is selected in either order; if equal the sum is the same. The literal square order is addDown(addDown(end1,end2),doubleExact(mid)), so swapping the ends does not alter rounding. Equal-center layer addition preserves symmetry. This establishes a bit-for-bit reflected representation of the rounded recurrence, not merely symmetry of exact coefficients.

Store the left half of each of 12 layers, with lane a+2^64*e (a<2^64, e<2^13), plus radius and depth. The exact full snapshot can be reconstructed by mirroring the left half without duplicating the center. A lean implementation can decode the packed snapshot to the existing CheckedCheckpoints.Snapshot type and use the existing accept_sound directly; the existing chunk comparison checks the entire destination. Thus even an erroneous external compressed snapshot cannot be trusted into a proof. This is an implementation route, not a completed Lean declaration. Existing #269's full-array chunk implementation may need smaller chunks or more efficient packed/block checks; no Lean resource bound has been established. If a reflected executable is added later, prove exact equality to the verified full-array operations before using it.

## Executed complete external test

C++17, no floating point used for coefficient arithmetic. All m=1..2047; check m>=3. Exact same directed mantissa arithmetic, including local exact triple test and 2^-38 margin. Independently keep the full-array and reflected-array states in parallel and compare every entry at every row (all 12 layers). Snapshot encode/decode every 16 rows plus final row, 128 snapshots. Restart from the decoded m=2016 checkpoint and compare all states through m=2047.

Output:
- 20,972,539 lower-half triple guards, zero failures.
- 503,365,620 full-array versus reflected-array entry comparisons, zero differences.
- Maximum depth 8177, maximum observed center exponent 8099; all serialized exponents <8192.
- Max binary snapshot 2,365,768 bytes; total binary snapshot payload 153,426,163 bytes (headers included). These are byte counts for this compact external format, not Lean source size or kernel memory.
- Complete full/half crosscheck run wall 15.60s, max RSS 27,432 KiB. Half-only with independent full comparison through m=128 wall 5.47s. External C++ timings only.

No additional source coverage claimed beyond prior exact external scans. No kernel acceptance, axiom audit, PR, or issue closure. Local Lean, Lake, Elan and gh absent; git/installer DNS failed. Next: on a pinned Lean-capable checkout, implement the lossless compact decoder on verified #269, prove a closed pilot chunk acceptance, then measure memory and split into bounded chunks. Every checkpoint transition must be verified; no external Boolean premise is acceptable. Keep #166/#1 open.

## Reproducer

Compile with g++ -O3 -std=c++17 reflected.cpp -o reflected, then run ./reflected 2047.

```cpp
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
#include <limits>
using U=__uint128_t;
using u64=uint64_t;
struct M{u64 a=0; uint32_t e=0; bool operator==(const M& x)const{return a==x.a&&e==x.e;}};
static inline M add(M x,M y){if(x.e<y.e)std::swap(x,y);unsigned d=x.e-y.e;U s=U(x.a)+(d>=64?0:y.a>>d);if(s>>64)return{u64(s>>1),x.e+1};return{u64(s),x.e};}
static inline M twice(M x){if(x.a>>63){++x.e;return x;}x.a*=2;return x;}
static inline U floorShift(U x,unsigned d){return d>=128?0:x>>d;}
static inline U ceilShift(U x,unsigned d){if(!d)return x;if(d>=128)return x!=0;return (x>>d)+((x&((U(1)<<d)-1))!=0);}
static inline bool good(M l,M a,M r){if(!l.a||!r.a)return true;if(!a.a)return false;U A=U(a.a)*a.a,B=U(l.a)*r.a;if(!l.e&&!a.e&&!r.e)return B<=A;unsigned ea=2*a.e,eb=l.e+r.e,e=std::max(ea,eb);A=floorShift(A,e-ea);B=ceilShift(B,e-eb);return A>=B && A-B>=ceilShift(B,38);}
struct S{std::vector<M> a{{1,0}};unsigned c=0,depth=0;bool operator==(const S& s)const{return c==s.c&&depth==s.depth&&a==s.a;}};
static inline M read(const S& s,int64_t k,bool half){if(k<0||k>2*s.c)return {};if(half&&k>s.c)k=2*s.c-k;return s.a[k];}
static inline void apply(S& s,unsigned w,bool square,bool half){unsigned nc=s.c+w;std::vector<M> a((half?nc:2*nc)+1);for(unsigned k=0;k<a.size();++k){M v=add(read(s,k,half),read(s,int64_t(k)-2*w,half));if(square)v=add(v,twice(read(s,int64_t(k)-w,half)));a[k]=v;}s.c=nc;s.depth+=square?2:1;s.a.swap(a);}
static void masks(S& s,unsigned r,unsigned m,unsigned w,bool half){if(!r){for(unsigned j=0;j<=unsigned(__builtin_ctz(m+1));j++)apply(s,w<<j,false,half);}else{apply(s,w,true,half);if(m&1)masks(s,r-1,m/2,2*w,half);}}
static void step(std::vector<S>& s,unsigned m,bool half){for(unsigned r=0;r<s.size();++r)masks(s[r],r,m,1,half);for(int r=int(s.size())-2;r>=0;--r)if((m+1)%(1u<<r)==0){assert(s[r].c==s[r+1].c);for(unsigned k=0;k<s[r].a.size();++k)s[r].a[k]=add(s[r].a[k],s[r+1].a[k]);s[r].depth=1+std::max(s[r].depth,s[r+1].depth);}}
static unsigned center(unsigned m){unsigned c=0;for(unsigned w=1;w<=m;w*=2)c+=m/w*w;return c;}
// 77 bit lane = a + 2^64 e; packed little endian, exactly (77n+7)/8 bytes.
struct Writer{std::vector<uint8_t> bytes;U buf=0;unsigned n=0;void put(U x,unsigned w){assert(w<128&&x<(U(1)<<w));buf|=x<<n;n+=w;while(n>=8){bytes.push_back(uint8_t(buf));buf>>=8;n-=8;}}void finish(){if(n){bytes.push_back(uint8_t(buf));buf=0;n=0;}}};
struct Reader{const std::vector<uint8_t>& b;size_t i=0;U buf=0;unsigned n=0;U get(unsigned w){while(n<w){assert(i<b.size());buf|=U(b[i++])<<n;n+=8;}U x=buf&((U(1)<<w)-1);buf>>=w;n-=w;return x;}};
static std::vector<uint8_t> encode(const std::vector<S>& ss){Writer w;w.put(ss.size(),8);for(const auto& s:ss){w.put(s.c,32);w.put(s.depth,32);for(auto x:s.a){assert(x.e<8192);w.put(U(x.a)|(U(x.e)<<64),77);}}w.finish();return std::move(w.bytes);}
static std::vector<S> decode(const std::vector<uint8_t>& b){Reader rd{b};std::vector<S> ss(unsigned(rd.get(8)));for(auto& s:ss){s.c=rd.get(32);s.depth=rd.get(32);s.a.resize(s.c+1);for(auto& x:s.a){U v=rd.get(77);x={u64(v),uint32_t(v>>64)};}}return ss;}
int main(int argc,char**argv){unsigned hi=argc>1?atoi(argv[1]):2047,depth=12;std::vector<S> half(depth),full(depth),restart;uint64_t count=0,agree=0,totalBytes=0;unsigned maxE=0,maxD=0;size_t maxSnap=0;auto begin=std::chrono::steady_clock::now();for(unsigned m=1;m<=hi;m++){step(half,m-1,true);if(m<=hi){step(full,m-1,false);for(unsigned r=0;r<depth;r++){assert(full[r].c==half[r].c&&full[r].depth==half[r].depth);for(unsigned k=0;k<full[r].a.size();++k){assert(full[r].a[k]==read(half[r],k,true));++agree;}}}if(!restart.empty()){step(restart,m-1,true);assert(restart==half);}for(auto& s:half){assert(s.c==center(m));assert(s.depth<=(1<<23));maxD=std::max(maxD,s.depth);assert(s.a.back().e<8192);maxE=std::max(maxE,s.a.back().e);}if(m>=3)for(unsigned k=1;k<=half[0].c;++k){if(!good(read(half[0],k-1,true),read(half[0],k,true),read(half[0],k+1,true))){std::cerr<<"FAIL "<<m<<" "<<k<<"\n";return 2;}++count;}if(m%16==0||m==hi){auto data=encode(half);assert(decode(data)==half);maxSnap=std::max(maxSnap,data.size());totalBytes+=data.size();if(m==hi-(hi%16)-16)restart=decode(data);}if(m%256==0||m==hi)std::cerr<<"m="<<m<<" checks="<<count<<" sec="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()<<" maxSnapshot="<<maxSnap<<"\n";}std::cout<<"DONE hi="<<hi<<" comparisons="<<count<<" fullHalfAgreements="<<agree<<" maxDepth="<<maxD<<" maxCenterExponent="<<maxE<<" maxSnapshotBytes="<<maxSnap<<" totalSnapshotBytes="<<totalBytes<<" restart="<<!restart.empty()<<"\n";}
```

Root payload calculation:

```python
def center(m):
    c=0; w=1
    while w<=m:
        c+=(m//w)*w
        w*=2
    return c
p,N=8192,20483
root=[(p*min(2*center(m),N-1))//8+1 for m in range(1,2048)]
print(sum(root[:-1])/2**20, sum(root[:1920])/2**20)
```
