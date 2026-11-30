# Reproducer for eight-uniform variance shoulder

Companion to eight-uniform-variance-shoulder.md. Executed locally with GNU C++ and GMP, 5 OpenMP threads. Result:

    TOTAL cells 986368 miss 0 max4 186041

The largest reported fourth-derivative rounding slack was 0.272328 and the largest reported absolute second-derivative envelope of an original coarse row was 346.211. The smallest rational tilt numerator was 819828 (denominator 1048576). This is a bounded-roundoff numerical certificate, not an exact-integer checker or a Lean certificate.

## Certificate layout and rounding budget

For each candidate rational y, use centered splines on cells v=l-4+t, l=0..7 and 0<=t<=1. The degree-seven Bernstein coefficient of (l-v+t)^7 is (l-v)^(7-i)(l+1-v)^i. This gives the rational arrays A, and successive differences and degree elevation give the derivatives through order four. The exact weight for g^(j), j=2,4, apart from the common positive multiplier y^t, is

    N^(j+1) y^(l-4) sum_(a=0..j) choose(j,a) (log y)^(j-a) A[a][l][i].

For a cell h=floor(Nx+c_M+4), sum the weights against p(h-l). Max over the eight Bernstein coefficients gives a pointwise upper bound; for j=4 use max absolute value. For j=2 negative upper bounds multiply by y (since y<=y^t<=1); nonnegative bounds are unchanged. Coarse prefixes Q_(M,a) are positive normalized tilted convolutions with J_(a+1)..J_M; hence their fourth derivative sup norm is no larger than the largest bound for P_a, a in [M-32,M]. The second-derivative upper envelopes are propagated by these exact normalized positive convolution kernels and coordinatewise maxima. Each group starting at a multiple of eight minus 32 includes every required prefix, sometimes more. At the end a contiguous run of cells lying below -1-V F4/2 is checked against the entire mean-error interval, padded outwards by at least one cell. The tilts are merely candidates: success is based on the actual enclosures and all required target cells must be marked.

Rounding assumptions for reproducing this run: IEEE binary64 and at least 64-bit significand long double with the binary80 exponent range (normal exponents from -16382 to +16383), nearest rounding, no fast-math. The program chooses y using a floating exp only to propose the integer numerator; every actual tilt thereafter is that rational number. For y>=3/4 the atanh-series log remainder after 17 terms is <=2^-100: r=(1-y)/(1+y)<=1/7. All Bernstein coefficients and the truncated-log matrix are computed by GMP rationals. A crude bound for the sensitivity of each matrix entry to log error is 2^75 (use N^5, binomial coefficients, y^-4, and the absolute Bernstein derivative coefficients), so this truncation costs less than 2^-25 per entry; the added absolute slacks cover the dot products and logarithm truncation.

The raw coefficient recurrence uses only positive sums and products. For m<=1023, the total mass is <=2^(4m+100), e.g. from the dyadic path count <=(m+1)^(floor(log2(m))+1) and each path having at most 4m bits. Nonzero raw entries are >=1 and degrees <=20460. With long-double unit roundoff <=2^-64, each coefficient has multiplicative error enclosed by (1+-2^-64)^(20m): a step of the jump costs at most log2(2 lowbit(m)) positive sums; the binomial recurrence, convolution products and sum cost at most 5m+4 operations on the path coming from floor(m/2). Thus the exponent 20m follows by induction along either recurrence branch, including the final addition. Tilt powers y^j are normal and positive, at least 2^(-10230) since y>=3/4 and j<=20460. Forming them and normalizing the tilted arrays costs fewer than 143224 such multiplicative factors even after counting the denominator error, so conversion to double gives relative error less than 2^-45 (plus at most 2^-1074 absolute underflow error). No long-double underflow or overflow is needed for the stated bounds. A double dot product of eight terms uses at most 15 rounded operations; rational-to-double conversion and norm evaluation are covered by the 2^-43 times max probability times absolute row-norm allowance, plus 1e-5 for second and 1e-3 for fourth derivatives, which also pay the preceding log truncation.

For each binary jump convolution, the repeated squaring for the weight y^w has relative error below 2^-41 (w<=2048). The two normalized probabilities have absolute errors below 2^-40. The observed raw envelope absolute bound <350, plus convexity of each convolution and its +1e-7 slack, keeps propagated entries within 400 (a group propagates at most 39 jumps). The +1e-7 per binary factor safely covers rounding of its weights, two products and sum. Values outside support may be taken as zero before each propagation. The final scalar threshold uses an additional 1e-5 inward slack and the mean interval 1e-6 outward slack plus the extra integer-cell padding. The log truncation error is negligible compared to these slacks. The observed maximum F4 is <200000, hence certainly below the analytic budget 10^6. This audit is a mathematical error budget for the numerical program, not an independently formalized floating-point proof.

## C++ source (executed)

Save the following fenced block as shoulder.cpp. Compile with g++ -O3 -std=c++17 -fopenmp -fno-fast-math shoulder.cpp -lgmpxx -lgmp -o shoulder and run OMP_NUM_THREADS=5 ./shoulder. No external data are required.

```cpp
#include <bits/stdc++.h>
#include <gmpxx.h>
#include <omp.h>
#include <cfenv>
using namespace std;using LD=long double;using V=vector<LD>;using D=vector<double>;using Q=mpq_class; constexpr int N=512,S=8,MAX=1023,MIN=472,H=1<<20;constexpr int RLOW=-6656-16,RHIGH=-4*N+16,WIDTH=RHIGH-RLOW+1; const double EPS=ldexp(1.,-43);
int C(int n,int k){if(k<0||k>n)return 0;int a=1;for(int i=1;i<=k;i++)a=a*(n-i+1)/i;return a;}long pw(int n,int k){long r=1;while(k--)r*=n;return r;}int deg(int m){int c=0;for(int w=1;w<=m;w*=2)c+=(m/w)*w;return 2*c;}
vector<V> P(MAX+1);Q A[5][S][S];
void init(){for(int j=0;j<S;j++)for(int i=0;i<S;i++){long n=0;for(int v=0;v<=j;v++)n+=(v%2?-1:1)*C(S,v)*pw(j-v,S-1-i)*pw(j+1-v,i);A[0][j][i]=Q(n,5040);A[0][j][i].canonicalize();}for(int r=1;r<=4;r++)for(int j=0;j<S;j++){vector<Q>b(S);for(int i=0;i<S;i++)b[i]=A[0][j][i];for(int k=0;k<r;k++){for(int i=0;i<(int)b.size()-1;i++)b[i]=(int(b.size())-1)*(b[i+1]-b[i]);b.pop_back();}while(b.size()<S){int n=b.size();vector<Q>c(n+1);for(int i=0;i<n;i++){Q x(n-i,n),y(i+1,n);x.canonicalize();y.canonicalize();c[i]+=x*b[i];c[i+1]+=y*b[i];}b=move(c);}for(int i=0;i<S;i++)A[r][j][i]=b[i];}}
Q qpow(Q x,int n){Q a=1;while(n--)a*=x;return a;}
void build(){P[0]={1};for(int m=1;m<=MAX;m++){V a=P[m-1];int J=2*(m&-m);for(int w=2;w<2*J;w*=2){V b(a.size()+w);for(int i=0;i<(int)b.size();i++)b[i]=(i<(int)a.size()?a[i]:0)+(i>=w?a[i-w]:0);a=move(b);}V bin(2*m+1);bin[0]=1;for(int j=1;j<=2*m;j++)bin[j]=bin[j-1]*(2*m-j+1)/j;auto &q=P[m/2];V cur(a.size());assert((int)a.size()==deg(m)+1);int sz=cur.size();
#pragma omp parallel for schedule(static) if(m>=128)
for(int k=0;k<sz;k++){LD sum=0;int lo=max(0,(k-2*m+1)/2),hi=min((int)q.size()-1,k/2);for(int j=lo;j<=hi;j++)sum+=q[j]*bin[k-2*j];cur[k]=sum+a[k];}P[m]=move(cur);if(m%128==0)fprintf(stderr,"build %d\n",m);}}
D conv(D a,int m,double y){int J=2*(m&-m);double b=y*y;for(int w=2;w<2*J;w*=2){double w1=b/(1+b),w0=1/(1+b);D c(a.size()+w);for(int i=0;i<(int)c.size();i++)c[i]=w0*(i<(int)a.size()?a[i]:0)+w1*(i>=w?a[i-w]:0)+1e-7;a=move(c);b*=b;}return a;}
struct Res{int num;double max4=0,maxabs2=0,maxerr4=0;long long covered=0;vector<vector<uint8_t>> cover;Res():cover(N,vector<uint8_t>(WIDTH)){};};
Res tilt(int T){Res res;int den=1<<20,num=lround(exp(-T/double(N))*den);res.num=num;Q y(num,den);y.canonicalize();Q r=(1-y)/(1+y),q=0,rr=r;for(int i=0;i<17;i++){q+=2*rr/(2*i+1);rr*=r*r;}
 double yd=y.get_d(),tau=N*q.get_d();assert(tau<130&&yd>=.75);double W[2][S][S],errW[2]={};for(int t=0;t<2;t++){int j=2+2*t;for(int i=0;i<S;i++){double norm=0;for(int l=0;l<S;l++){Q v=0;for(int a=0;a<=j;a++)v+=C(j,a)*qpow(-q,j-a)*A[a][l][i];if(l>=4)v*=qpow(y,l-4);else v/=qpow(y,4-l);v*=qpow(Q(N),j+1);W[t][i][l]=v.get_d();norm+=abs(W[t][i][l]);}errW[t]=max(errW[t],norm);}}
 deque<pair<int,D>> env;deque<pair<int,double>> b4;V powy(deg(MAX)+1);powy[0]=1;for(int i=1;i<(int)powy.size();i++)powy[i]=powy[i-1]*(LD)num/den;
 for(int m=MIN;m<=MAX;m++){auto &a=P[m];int n=a.size();V b(n);LD z=0;for(int k=0;k<n;k++){b[k]=a[k]*powy[k];z+=b[k];}D p(n+2*S);double pm=0;for(int k=0;k<n;k++){p[k+S]=(double)(b[k]/z);pm=max(pm,p[k+S]);}
 double er2=EPS*pm*errW[0]+1e-5,er4=EPS*pm*errW[1]+1e-3;res.maxerr4=max(res.maxerr4,er4);
 D e(n+S-1);double f=0;
 for(int h=0;h<n+S-1;h++){double v2=-1e300,v4=0;for(int i=0;i<S;i++){double s2=0,s4=0;for(int j=0;j<S;j++){double pp=p[h+S-j];s2+=pp*W[0][i][j];s4+=pp*W[1][i][j];}v2=max(v2,s2);v4=max(v4,abs(s4));}v2+=er2;e[h]=v2<0?yd*v2+1e-7:v2+1e-7;f=max(f,v4+er4);res.maxabs2=max(res.maxabs2,abs(e[h]));}
 res.max4=max(res.max4,f);b4.emplace_back(m,f);while(b4.front().first<m-32)b4.pop_front();double F=0;for(auto &v:b4)F=max(F,v.second);
 while(!env.empty()&&env.front().first<(m/8)*8-32)env.pop_front();for(auto &v:env){v.second=conv(move(v.second),m,yd);assert(v.second.size()==e.size());for(int k=0;k<(int)e.size();k++)v.second[k]=max(v.second[k],e[k]);}if(m%8==0)env.emplace_back(m,e);
 if(m<N)continue;assert(!env.empty()&&env.front().first==(m/8)*8-32);auto &u=env.front().second;double var=17.*(m+1)/(32.*N*N);double threshold=-1.0-var*F/2-1e-5;
 double mu=-tau*m/(2.*N*N);double er=tau*(2./(N*N)+2./H)/2+pow(tau,3)/(84.*N*N*N)+tau*(m+1)/(32.*N*N)+tau*(8./(3.*N*N)+2./(double(H)*H))/4+1e-6;int lo=floor(N*(-mu-er))-1,hi=ceil(N*(-mu+er))+1;
 int c=deg(m)/2;int run=-1;for(int h=0;h<=(int)u.size();h++){if(h<(int)u.size()&&u[h]<=threshold){if(run<0)run=h;}else if(run>=0){int r0=max(RLOW,run-c-4-lo),r1=min(RHIGH,h-1-c-4-hi);for(int r=r0;r<=r1;r++){res.cover[m-N][r-RLOW]=1;res.covered++;}run=-1;}}
 }
 return res;}
int main(int argc,char**argv){static_assert(LDBL_MANT_DIG>=64);assert(fegetround()==FE_TONEAREST);init();build();fprintf(stderr,"build done\n");int from=argc>1?atoi(argv[1]):4,to=argc>2?atoi(argv[2]):126,step=argc>3?atoi(argv[3]):2;vector<Res>all;int nt=(to-from)/step+1;all.resize(nt);
#pragma omp parallel for schedule(dynamic,1)
for(int i=0;i<nt;i++){all[i]=tilt(from+i*step);fprintf(stderr,"tilt %d y=%d cov=%lld max4=%g maxerr=%g maxabs2=%g\n",from+i*step,all[i].num,all[i].covered,all[i].max4,all[i].maxerr4,all[i].maxabs2);}long long tot=0,miss=0;double max4=0;for(int m=N;m<=MAX;m++){int l=-((13*(m+1)+1)/2),h=-4*m;int missing=0;for(int r=l;r<=h;r++){bool ok=false;for(auto &a:all)ok|=a.cover[m-N][r-RLOW];tot++;if(!ok){missing++;miss++;if(missing==1)printf("first miss M=%d r=%d\n",m,r);}}if(missing)printf("M=%d missing %d / %d\n",m,missing,h-l+1);}for(auto&a:all)max4=max(max4,a.max4);printf("TOTAL cells %lld miss %lld max4 %g\n",tot,miss,max4);}

```

## Scalar checks

```python
from fractions import Fraction as F
from math import factorial
N=512; H=2**20; t=130; y=F(3,4)
G0=N/y**4; G4=10**6; G2=4*G0+F(G4,12); G3=2*G2+F(G4,2)
J2=G4+2*t*G3+t*t*G2
J4=y**-4*N**7*16*(2+F(t,N))**2
Lip=y**-4*N**8*64*(2+F(t,N))
E=F(G4,12*H**2)+J2/(3*H**2)+F(7,120)*J4/H**4+F(1,140)*2*Lip/H**5
assert E<F(1,100)
a=F(503,1000); r=F(19,10); G=(1-a)/(1-a*r)
b1=(N*2)**3*G**3/r**65; b2=(N*4)**3*G**3/r**129
assert 8/r**128<F(1,2)
b=b1+2*b2
assert b<F(2,10**6)
assert F(8,7)*(F(16,7))**2<7
x=F(t,2*N)
expup=sum(x**j/factorial(j) for j in range(10))+x**10/factorial(10)/(1-x/11)
assert expup<F(8,7)
assert F(99,100)*y**4*(1-b)-7*b>F(3,10)
assert F(4*N,3)+2*b<1024
assert F(3,10)/2048>F(1,8192)
print(float(E),float(b))

```
