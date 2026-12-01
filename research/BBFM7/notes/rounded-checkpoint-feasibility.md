# Rounded checkpoint feasibility and exact state-reuse diagnostic

Refs #1, #166, #296, #392, #394. Claim 7309590108. Main at 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. This is an external diagnostic and proof design, NOT a new Lean theorem or a kernel-accepted interval. No new PR; the existing #394 repair b83161b8c341a4bfa2c27a1e4ac7ad152d4601bf is running Research 46635499164 and must not be interrupted.

## Exact representation improvements

Reuse the audited #296 head 0b2ffc1e9e9edfa9705f8a9526a4c9683caaf535 (RowState, LayerRep, nextLayers_rep, runCheck_sound). The literal rounded operations are invariant under reflection:
- addDown is commutative: unequal exponents select the same ordered pair; equal exponents add the same mantissas with no alignment shift. doubleExact is pointwise.
- pairArray and squareArray preserve reflection about the new center; the two outer terms merely exchange places. Compute ceil(size/2) entries and reflect. sumArray also preserves reflection when its input sizes agree.
- All layer array sizes agree at every row: the length increment of maskOps r m 1 is 2^(v2(m+1)+2)-2, independent of r (induct on r and parity). The carry addition therefore combines equal lengths. Initial size is 1. In particular the root size is twice the source center plus one.
- At row m, layers r and r+1 have identical rounded states, including depth, whenever m<2^r. At m=0 all states equal. For the successor m+1<2^r, old states agree by induction, both carry flags are false, and the mask recursion stops at an even index before exhausting r: both maskOps lists agree. This is an identity of the actual rounded states, stronger than merely equal exact source polynomials. For each successor row j, update only layers 0..bit_length(j), then share the stable top state. No altered rounding order or numerical tolerance.

## Executed results

A separate C++17 implementation reproduces the exact natural-number #296 operations (64-bit mantissa, 128-bit temporary arithmetic with explicit large-shift handling, directed margin comparison, full arrays and actual descending carry order). The optimized half/alias implementation was compared against the full implementation at EVERY row and EVERY layer, not only the final LC flag. All 587259890 state entries and depths agree; carry input lengths always agree; all 41945078 full-row comparisons (20972539 lower-half centers) pass for m=3..2047. This duplicates coverage of the known external computation; it is a new check of the actual rounded checker and state reuse, not a new source range. Exact row flags are true for 15 checked rows. Maximum exponent 8099, depth 8177 (<2^23).

64-row checkpoints: 32 snapshots. Serialize each distinct state by 8 bytes mantissa and 2 bytes exponent per entry, 8 bytes size/depth and a tag, storing first ceil(size/2) entries and one tag for consecutive identical states. Decode and compare every state, then use decoded state as next input. Uncompressed payload total 96059544 bytes; compressed 40275204 bytes; max snapshot 2457951 bytes. Original full scalar addDown calls 2257968983; half/alias 937861261; max 64-row chunk 58216816 vs 136631916. Mask/sum passes 49062 vs 61245. Wall 11.78 s for both implementations plus exact state comparison, peak RSS 38364 KiB (C++ only). Direct unoptimized run 7.72 s, peak RSS 26100 KiB; 16-row checkpoints max chunk 35517463 additions, total compact payload 155646888 bytes. These are not Lean timings, and the compressed payload excludes Lean syntax and elaboration overhead. The remaining scalar count is still enormous.

## Sound checkpoint composition (mathematical design, unformalized)

Use a bounded executable segment returning the final state and the conjunction of all actual row checks (exactly the definitions in runCheck). Prove by induction using nextLayers_rep and runCheck_sound that if its input satisfies LayerRep, and its output equals a specified state with flag true, then the output satisfies LayerRep at the next row and every row in the segment satisfies the original LC. For fixed decoded snapshots s_i, prove each closed segment equality by the kernel independently; chain the invariant from initialLayers. Snapshots may be generated externally but are NOT trusted: every transition, including initial and final boundaries, is checked. Do not replace equality by hashes. The reflection/alias identities above would permit reducing the evaluator without changing its output. Still requires a real Lean environment and resource profiling; no assertion that 64-row segments are feasible.

The ongoing #394 CI is the priority. The existing #296 infrastructure is kernel-verified only with its explicit acceptance premise; this diagnostic neither discharges that premise nor the #394 closed decisions. No protected file or Lean module changed. Local Lean/Lake/Elan/gh unavailable; git and elan installer DNS failed. No local verifier or axiom audit.

## Reproduction

Save this standalone program as rounded-checkpoint.cpp, then compile and run:
~~~sh
g++ -O3 -std=c++17 rounded-checkpoint.cpp -o rounded-checkpoint
/usr/bin/time -v ./rounded-checkpoint 2047 64
~~~

~~~cpp
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=uint64_t; using W=__uint128_t;
struct M { U a=0; uint16_t e=0; bool operator==(const M& x) const {return a==x.a&&e==x.e;} };
struct Row { std::vector<M> v{{1,0}}; unsigned depth=0; bool operator==(const Row& r) const {return depth==r.depth&&v==r.v;} };
using State=std::vector<Row>;
static uint64_t nadd=0, nops=0, ncmp=0, nhalf=0, exactRows=0, maxe=0,maxdepth=0;
static M add(M x,M y){++nadd;if(x.e<y.e)std::swap(x,y);unsigned d=x.e-y.e;W s=W(x.a)+(d<64?(y.a>>d):0);if(s>>64){s>>=1;++x.e;} x.a=U(s);maxe=std::max(maxe,uint64_t(x.e));return x;}
static M twice(M x){if(x.a>>63){++x.e;maxe=std::max(maxe,uint64_t(x.e));}else x.a*=2;return x;}
static M rd(const std::vector<M>& v,size_t i){return i<v.size()?v[i]:M{};}
static void pair(Row& s,unsigned w){++nops;auto &v=s.v;std::vector<M> out(v.size()+w);for(size_t i=0;i<out.size();++i)out[i]=add(rd(v,i),i>=w?rd(v,i-w):M{});v.swap(out);++s.depth;}
static void square(Row& s,unsigned w){++nops;auto &v=s.v;std::vector<M> out(v.size()+2*w);for(size_t i=0;i<out.size();++i)out[i]=add(add(rd(v,i),i>=2*w?rd(v,i-2*w):M{}),twice(i>=w?rd(v,i-w):M{}));v.swap(out);s.depth+=2;}
static void sum(Row& s,const Row& t){++nops;auto &v=s.v;std::vector<M> out(std::max(v.size(),t.v.size()));for(size_t i=0;i<out.size();++i)out[i]=add(rd(v,i),rd(t.v,i));v.swap(out);s.depth=std::max(s.depth,t.depth)+1;}
static unsigned val2(unsigned x){assert(x>0);return __builtin_ctz(x);}
static void mask(Row& s,unsigned r,unsigned m,unsigned w=1){if(!r){unsigned n=val2(m+1)+1;for(unsigned j=0;j<n;++j)pair(s,w<<(j+1));}else{square(s,w);if(m&1)mask(s,r-1,m/2,2*w);}}
static void next(State& state,unsigned m){unsigned v=val2(m+1);for(int r=int(state.size())-1;r>=0;--r){mask(state[r],unsigned(r),m);if(unsigned(r)<=v){if(size_t(r+1)>=state.size())throw std::runtime_error("carry outside state");sum(state[r],state[r+1]);}maxdepth=std::max(maxdepth,uint64_t(state[r].depth));}}
static void pairHalf(Row& s,unsigned w){++nops;auto &v=s.v;std::vector<M> out(v.size()+w);for(size_t i=0;i<(out.size()+1)/2;++i)out[i]=out[out.size()-1-i]=add(rd(v,i),i>=w?rd(v,i-w):M{});v.swap(out);++s.depth;}
static void squareHalf(Row& s,unsigned w){++nops;auto &v=s.v;std::vector<M> out(v.size()+2*w);for(size_t i=0;i<(out.size()+1)/2;++i)out[i]=out[out.size()-1-i]=add(add(rd(v,i),i>=2*w?rd(v,i-2*w):M{}),twice(i>=w?rd(v,i-w):M{}));v.swap(out);s.depth+=2;}
static void sumHalf(Row& s,const Row& t){++nops;auto &v=s.v;if(v.size()!=t.v.size())throw std::runtime_error("carry rows have unequal sizes");std::vector<M> out(v.size());for(size_t i=0;i<(out.size()+1)/2;++i)out[i]=out[out.size()-1-i]=add(v[i],t.v[i]);v.swap(out);s.depth=std::max(s.depth,t.depth)+1;}
static void maskHalf(Row& s,unsigned r,unsigned m,unsigned w=1){if(!r){unsigned n=val2(m+1)+1;for(unsigned j=0;j<n;++j)pairHalf(s,w<<(j+1));}else{squareHalf(s,w);if(m&1)maskHalf(s,r-1,m/2,2*w);}}
static void nextHalf(State& state,unsigned m){unsigned v=val2(m+1);unsigned top=32-__builtin_clz(m+1);assert(top<state.size());for(size_t r=top+1;r<state.size();++r)if(!(state[r]==state[top]))throw std::runtime_error("top input not stable");for(int r=int(top);r>=0;--r){maskHalf(state[r],unsigned(r),m);if(unsigned(r)<=v)sumHalf(state[r],state[r+1]);maxdepth=std::max(maxdepth,uint64_t(state[r].depth));}for(size_t r=top+1;r<state.size();++r)state[r]=state[top];}
static W floorShift(W x,unsigned d){return d>=128?0:x>>d;}
static W ceilShift(W x,unsigned d){if(!d)return x;if(d>=128)return x!=0;return (x>>d)+((x&((W(1)<<d)-1))!=0);}
static bool good(M l,M a,M r,bool exact){if(!l.a||!r.a)return true;if(!a.a)return false;W A=W(a.a)*a.a,B=W(l.a)*r.a;if(exact)return B<=A;unsigned ea=2*a.e,eb=l.e+r.e,e=std::max(ea,eb);A=floorShift(A,e-ea);B=ceilShift(B,e-eb);return A>=B && A-B>=ceilShift(B,38);}
static bool symmetric(const Row& r){return std::equal(r.v.begin(),r.v.begin()+r.v.size()/2,r.v.rbegin());}
static void check(const Row& s,unsigned m){if(s.depth>(1u<<23))throw std::runtime_error("depth");bool exact=std::all_of(s.v.begin(),s.v.end(),[](M x){return x.e==0;});exactRows+=exact;for(size_t k=1;k<s.v.size();++k){if(!good(s.v[k-1],s.v[k],rd(s.v,k+1),exact)){std::cerr<<"FAIL "<<m<<" "<<k<<"\n";std::exit(2);}++ncmp;}nhalf+=(s.v.size()-1)/2;}
static void put(std::vector<uint8_t>& b,U x,unsigned n){for(unsigned i=0;i<n;++i){b.push_back(uint8_t(x));x>>=8;}assert(x==0);}
static U get(const std::vector<uint8_t>& b,size_t& i,unsigned n){U x=0;assert(i+n<=b.size());for(unsigned j=0;j<n;++j)x|=U(b[i++])<<(8*j);return x;}
static std::vector<uint8_t> encode(const State& st){std::vector<uint8_t>b;put(b,st.size(),1);for(size_t r=0;r<st.size();++r){const Row&s=st[r];if(r&&s==st[r-1]){put(b,0,1);continue;}put(b,1,1);put(b,s.v.size(),4);put(b,s.depth,4);assert(symmetric(s));for(size_t k=0;k<(s.v.size()+1)/2;++k){put(b,s.v[k].a,8);put(b,s.v[k].e,2);}}return b;}
static State decode(const std::vector<uint8_t>& b){size_t i=0;size_t n=get(b,i,1);State st;for(size_t r=0;r<n;++r){if(!get(b,i,1)){assert(r);st.push_back(st.back());continue;}Row s;size_t z=get(b,i,4);s.depth=get(b,i,4);s.v.resize(z);for(size_t k=0;k<(z+1)/2;++k){M x{get(b,i,8),uint16_t(get(b,i,2))};s.v[k]=s.v[z-1-k]=x;}st.push_back(std::move(s));}assert(i==b.size());return st;}
int main(int argc,char**argv){unsigned Mmax=argc>1?unsigned(atoi(argv[1])):2047,step=argc>2?unsigned(atoi(argv[2])):64;assert(Mmax<=8191&&step);State st(14), ref(14);auto start=std::chrono::steady_clock::now();uint64_t bytes=0,fullbytes=0,maxbytes=0,prevadd=0,maxsegadd=0,prevops=0,maxsegops=0,checkpoints=0,refadds=0,refops=0,checked_entries=0;
for(unsigned m=1;m<=Mmax;++m){uint64_t a=nadd,o=nops;next(ref,m-1);refadds+=nadd-a;refops+=nops-o;nadd=a;nops=o;nextHalf(st,m-1);if(st!=ref)throw std::runtime_error("optimized state differs");for(const auto& s:st)checked_entries+=s.v.size();if(m>=3)check(st[0],m);if(m%step==0||m==Mmax){for(const Row& r:st)if(!symmetric(r))throw std::runtime_error("asymmetric rounded state");uint64_t full=0;for(const Row& r:st)full+=10*r.v.size()+8;auto b=encode(st);State recovered=decode(b);if(st!=recovered)throw std::runtime_error("checkpoint mismatch");st.swap(recovered);bytes+=b.size();fullbytes+=full;maxbytes=std::max(maxbytes,uint64_t(b.size()));maxsegadd=std::max(maxsegadd,nadd-prevadd);prevadd=nadd;maxsegops=std::max(maxsegops,nops-prevops);prevops=nops;++checkpoints;std::cout<<"checkpoint m="<<m<<" bytes="<<b.size()<<" add_total="<<nadd<<" checks="<<ncmp<<"\n"<<std::flush;}}
std::cout<<"DONE m="<<Mmax<<" chunks="<<checkpoints<<" full_checks="<<ncmp<<" lower_half="<<nhalf<<" exact_rows="<<exactRows<<" rounded_additions="<<nadd<<" reference_additions="<<refadds<<" max_chunk_additions="<<maxsegadd<<" mask_and_sum_passes="<<nops<<" reference_passes="<<refops<<" checked_state_entries="<<checked_entries<<" max_chunk_passes="<<maxsegops<<" full_checkpoint_bytes="<<fullbytes<<" compact_checkpoint_bytes="<<bytes<<" max_checkpoint_bytes="<<maxbytes<<" max_exponent="<<maxe<<" max_depth="<<maxdepth<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";}
~~~

Expected final counters (wall clock varies):
~~~text
DONE m=2047 chunks=32 full_checks=41945078 lower_half=20972539 exact_rows=15 rounded_additions=937861261 reference_additions=2257968983 max_chunk_additions=58216816 mask_and_sum_passes=49062 reference_passes=61245 checked_state_entries=587259890 max_chunk_passes=1690 full_checkpoint_bytes=96059544 compact_checkpoint_bytes=40275204 max_checkpoint_bytes=2457951 max_exponent=8099 max_depth=8177
~~~
