# One-time coarse LC and exact geometric-window replay

Refs #1, #162, #178, #320, #345, #360. Follow-up to accepted witness generation. These are independently executed external integer checks, not a kernel proof.

All 8448 actual coarse prefix polynomials Q_(M,a), 256<=M<=511, M-32<=a<=M, passed the exact coefficient log-concavity check: 54,067,200 comparisons, zero failures. The positive source recurrence ensures every coefficient up to its degree is positive: P_m has the positive binomial convolution term (1+X)^(2m)P_floor(m/2)(X^2), whose support intervals overlap, and multiplication by the even-step jump similarly preserves interval support. This is independent of the unbounded original-row conjecture.

Positive tilting preserves LC exactly. For each accepted witness and prefix, choose a window [l,h] about its stored mode xi. If the exact adjacent exterior/inside ratio is <=1-1/K, log-concavity propagates this bound through the entire tail, so the omitted mass is <=(K-1)*w_boundary. The downward 62-bit weights have relative loss <=(D+2)*2^-61; the test computes a conservative upward mantissa before alignment, allowing the ratio to be certified even if the aligned mantissa is zero. Aligned integer weight bounds [A_j,U_j] follow by directed division; the window sum gives a lower mass, and upper window sum plus geometric tails gives an upper mass. For a signed raw curvature lower bound dl=2*A_j-U_(j-1)-U_(j+1), use the upper mass if B*(R2-distance^2)>=0 and lower mass otherwise. No probability divisions or all-array normalization needed. For farther indices the two neighbors are bounded by the boundary weight, so check 2*U_boundary <= B*(distance_boundary^2-R2)*lowerMass once per tail. Positive signed products have checked overflow guards (if a product exceeds 2^126 it already dominates the other side, which is below 2^124).

All 6,399 accepted witnesses and all 33 prefixes passed with these independent interval checks. The accepted windows contain 187,002,229 point checks (max width 3307), plus 54,067,200 one-time LC checks. This reduces the repeated curvature checks by 85.99% relative to the already accepted-only full 1,334,456,673 point replay. Including one-time LC, 241,069,429 comparisons remain, about 4.87% of #162's 4,948,437,054 proposed coefficient constructions; operation costs differ. Search trials are not needed for replay; the exact accepted radii are emitted in .windows files. The full execution had 1,984,913 window proposals and 941,843,459 coefficient evaluations including retry work. No claimed actual Lean runtime.

The assembly module gives a candidate conversion from localCheck and the actual source coefficient envelope to the literal CoarseEnvelope of #345, and independent exact geometric-tail and signed-cross-product lemmas. Remaining: implement source coefficient generation and positive LC/weight/ratio/window checks in Lean, replay concrete accepted windows in kernel, finish scalar-to-coverage assembly and apply actual_central_band_turan. No terminal theorem claimed; local Lean/Lake/gh unavailable. Current-head Research CI and review required.

## Reproduction

# Log-concave prefix geometric-window replay

The first block is prefix_lc.cpp, the second is window.cpp. Both include the replay.cpp of the accepted-central reproducer.

```cpp
#define main generator_main
#include "replay.cpp"
#undef main
int main(){auto P=rows(511);long long fails=0,all=0,rowsfail=0;int minfail=512;
#pragma omp parallel for schedule(dynamic) reduction(+:fails,all,rowsfail) reduction(min:minfail)
for(int m=256;m<=511;m++){long long f=0,c=0;for(int a=m-32;a<=m;a++){V q=P[a];for(int l=a+1;l<=m;l++)q=jump(q,l);bool ok=true;for(size_t j=1;j+1<q.size();j++){c++;if(q[j]*q[j]<q[j-1]*q[j+1]){f++;ok=false;break;}}if(!ok)minfail=min(minfail,m);}fails+=f;all+=c;rowsfail+=f!=0;
#pragma omp critical
cout<<m<<" failed_prefixes="<<f<<" tested="<<c<<endl;}
cout<<"TOTAL failed_prefixes="<<fails<<" rowsfail="<<rowsfail<<" minfail="<<minfail<<" tested="<<all<<endl;}
```

```cpp
#define main generator_main
#include "replay.cpp"
#undef main
#include <sstream>
using I=__int128_t;
struct Bound{U lo,hi;};
U ceildiv(W n,U d){return (U)((n+d-1)/d);}
// End-to-end raw-weight interval: loss <= (D+2)*2^-61 before alignment;
// the positive exact tilted weight lies in [lo*u,hi*u].
Bound bound(F c,F p,int e,int D){F f=mul(c,p);if(!f.m)return {0,0};int sh=e-f.e;if(sh<0)throw 1;U lo=sh>=62?0:f.m>>sh;U den=(U(1)<<61)-(D+2);U hi=ceildiv(W(lo+1)*(U(1)<<61),den);return{lo,hi};}
struct Counts{long long window=0,trials=0,computed=0;int maxwidth=0;};
bool verifyWindow(Prefix const& p,vector<F>const& pw,int D,int xi,U B,int R,int rad,Counts& c){int l=max(0,xi-rad),h=min(D,xi+rad);int em=mul(p.c[xi],pw[xi]).e;vector<Bound>v;v.reserve(h-l+3);for(int j=l-1;j<=h+1;j++){v.push_back(j<0||j>D?Bound{0,0}:bound(p.c[j],pw[j],em,D));if(j>=0&&j<=D)c.computed++;}W tl=0,th=0;for(int j=l;j<=h;j++){auto w=v[j-l+1];tl+=w.lo;th+=w.hi;}
// LC gives a geometric series upper bound for each omitted tail, including the adjacent term.
auto pay=[&](int i,int o,Bound in,Bound out)->bool{
 if(o<0||o>D||!out.hi)return true;
 F fi=mul(p.c[i],pw[i]),fo=mul(p.c[o],pw[o]);if(!fo.m)return true;
 if(!fi.m||fo.e>fi.e)return false;
 int sh=fi.e-fo.e;U om=fo.m+4ULL*(D+2)+2;
 // Upper bound fo.m/(1-eps) <= om. Check r <= 1-1/K before alignment,
 // even when the aligned boundary weight rounded to zero.
 for(U K=2;K<=65536;K*=2){if(sh>=3||W(om)*K<=(W(fi.m)*(K-1)<<sh)){th+=W(in.hi)*(K-1);return true;}}
 return false;
};
if(!tl||!pay(l,l-1,v[1],v[0])||!pay(h,h+1,v[h-l+1],v[h-l+2]))return false;
// Tail delta >= -2*boundary weight/mass by monotonicity. The exterior indices are included.
auto tail=[&](int j,Bound edge)->bool{I d=j-xi;I neg=d*d-R;if(neg<0)return false;I rhs=I(B)*neg; if(rhs && I(tl)>((I(1)<<126)-1)/rhs)return true; return rhs*I(tl)>=I(2)*S*edge.hi;};
if(!tail(l-1,v[1])||!tail(h+1,v[h-l+1]))return false;
// Raw integer cross-products, no normalized-coordinate division. Positive RHS
// uses upper mass; negative RHS uses lower mass. Wider products fit in signed
// 128 bits for these literal rows (check below using bounds).
for(int j=l;j<=h;j++){auto x=v[j-l],y=v[j-l+1],z=v[j-l+2];I d=j-xi;I rhs=I(B)*(R-d*d);I dl=I(2)*y.lo-x.hi-z.hi; // rhs can be enormous in far tails, avoid overflow by skipping via sign and safe inequality
 I mass=I(rhs>=0?th:tl);if(rhs>=0){if(dl<0)return false; if(rhs && mass>((I(1)<<126)-1)/rhs)return false; if(I(S)*dl<rhs*mass)return false;}else if(dl<0){I a=-rhs,b=-dl;if(a && mass>((I(1)<<126)-1)/a)continue;if(I(S)*b>a*mass)return false;}}
c.window+=h-l+1;c.maxwidth=max(c.maxwidth,h-l+1);return true;}
int main(int argc,char**argv){int lo=atoi(argv[1]),hi=atoi(argv[2]);string dir=argv[3];auto P=rows(hi);int failed=0;long long nwindow=0,ntrial=0,ncomputed=0,ncert=0;int maxwidth=0;
#pragma omp parallel for schedule(dynamic) reduction(+:failed,nwindow,ntrial,ncomputed,ncert) reduction(max:maxwidth)
for(int M=lo;M<=hi;M++){auto ps=pref(P,M);int D=P[M].size()-1;ifstream f(dir+"/"+to_string(M)+".csv");string line;Counts cnt;int certs=0;bool ok=true;ofstream out(dir+"/"+to_string(M)+".windows");while(getline(f,line)){replace(line.begin(),line.end(),',',' ');istringstream in(line);Cert c;in>>c.n>>c.B>>c.R2>>c.gamma>>c.h8>>c.dm>>c.dp;int x;while(in>>x)c.modes.push_back(x);auto pw=powers(D,c.n);out<<c.n;for(int a=0;a<33;a++){int xi=c.modes[a];int rad=max(2,isqrt(c.R2)+1);bool pass=false;while(true){cnt.trials++;try{pass=verifyWindow(ps[a],pw,D,xi,c.B,c.R2,rad,cnt);}catch(int){pass=false;break;}if(pass)break;if(rad>=D)break;rad=min(D,rad+max(8,rad/5));}if(!pass){ok=false;break;}out<<','<<rad;}out<<'\n';if(!ok)break;certs++;}if(!ok)failed++;nwindow+=cnt.window;ntrial+=cnt.trials;ncomputed+=cnt.computed;ncert+=certs;maxwidth=max(maxwidth,cnt.maxwidth);
#pragma omp critical
cout<<M<<" ok="<<ok<<" certs="<<certs<<" window="<<cnt.window<<" trials="<<cnt.trials<<" computed="<<cnt.computed<<" maxwidth="<<cnt.maxwidth<<endl;}
cout<<"TOTAL failed="<<failed<<" certs="<<ncert<<" windows="<<nwindow<<" trials="<<ntrial<<" computed="<<ncomputed<<" maxwidth="<<maxwidth<<endl;return failed?1:0;}
```

Commands:

```sh
g++ -O3 -march=native -fopenmp -std=c++17 prefix_lc.cpp -lgmpxx -lgmp -o prefix_lc
g++ -O3 -march=native -fopenmp -std=c++17 window.cpp -lgmpxx -lgmp -o window
OMP_NUM_THREADS=4 ./prefix_lc
OMP_NUM_THREADS=4 ./window 256 511 chains
```

Results:

```text
TOTAL failed_prefixes=0 rowsfail=0 minfail=512 tested=54067200
TOTAL failed=0 certs=6399 windows=187002229 trials=1984913 computed=941843459 maxwidth=3307
```