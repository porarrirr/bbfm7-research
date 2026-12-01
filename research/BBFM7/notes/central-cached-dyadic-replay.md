# Cached exact source rows and absolute dyadic central replay

Refs #1, #177, #178, #252, #257, #312, #320, #345, #362, #367.
Claim 7301370912. Base #367 head 9759647ea866a0dcf782f857996e74c9f51daf73.
Independent of the normalized packed-convolution attempts #370/#372/#375/#376/#379.

## Executed exact diagnostics

Using GMP natural integers, build a single shared dyadic row table with radix
2^2048. Independently generate coefficient arrays by the protected recurrence
with sliding-window geometric sums and binomial convolution. Compare their
exact packed values using the same fixed radix.

- 512/512 rows (including row zero), all equal, maximum full-row mass bit
  length 2033.
- 8448/8448 literal coarse prefix pairs M=256..511, a=M-32..M:
  all 54,084,096 coefficients agree exactly; every prefix mass <2^2048.
- Total time 75.4305 seconds in the container for this source test.
- Actual #362 row256 witness data, 31 tilts and 1023 prefix/tilt pairs:
  the new fixed-precision checker accepted every pair, checking 1,459,567
  signed point inequalities in the active windows, zero failures.
  The transferred literal witness data has rolling checksum
  644899874 modulo 1000000007 (multiply previous by 1009 and add each
  integer n, B, R2, xi_0,...,xi_32). File SHA256:
  e412616209c15ec4b4af975fb39ff35f2c2827453ba7c96d4579c14514d1c8eb.

- All 256 actual initial witnesses at n=4096 from #362, all 8448
  prefix/tilt pairs: 33,138,078 exact active-window point checks,
  zero failures. Parsed all initial centers independently; each of the
  33 centers is exactly degree(M)/2 for every M. Transfer checksum of
  triples M,B,R2 (same rolling checksum as above) was 708920416 for
  M=256..383 and 946316972 for M=384..511.

These are independent external computations, not Lean acceptance. The
remaining concrete obligation is fastFullReplay=true on the pinned
all-row data. The new Lean modules are uncompiled proof candidates.

## Mathematical algorithm

For the exact polynomial P=prefixNumerator(a+d,a), let c_j be its
nonnegative coefficients, with degree bound D. A common radix b=2^2048
exceeds every actual prefix mass: prefix mass is bounded by the row
mass, row mass is nondecreasing, and row 511 has mass < b. The last
scalar comparison is a closed kernel-decision candidate in the module.
No array is supplied as a premise.

To evaluate all rows at b, recurse on the child table at b^2 once, then
use the protected numerator recurrence in increasing m with a cached
binomial factor. Apply sparse jump factors one at a time, by addition
and multiplication by a radix power. At depth 9, the recursive tables
contain 1023 entries including the 10 base rows, i.e. 1013 nontrivial
row steps (511+255+127+63+31+15+7+3+1). The digit decoder divides the
index range into two blocks at a time instead of repeatedly dividing
the full packed integer or evaluating the source for each coefficient.
The source theorem states exact equality for each supported index.
Zero extension is handled by the reference certificate.

Set H=2^2304, y=n/4096 (0 <= n <= 4096),
p_0=H, p_(j+1)=floor(n*p_j/4096). By induction,
0 <= H*y^j-p_j <= j. If 0 <= c_j <= C, j <= D, S>0 and C*D <= S,
then for r_j=floor(c_j*p_j/S),

    0 <= H*c_j*y^j/S - r_j <= 2.

This is an absolute error budget, not a relative floating mantissa
error. In the implementation C=b, S=2^max(0,log2(sum c_j*p_j)-99).
The executable integer guard C*D <= S is checked explicitly. No
logarithm correctness premise is needed. R=sum r_j > 0 is also checked.
The scaled exact mass T satisfies R <= T <= R+2*(D+1).
The actual scaled second difference is at least
2*r_j-r_(j-1)-r_(j+1)-4.

For each signed index, write h=B*(R2-(j-xi)^2). Check

    h*(if h>=0 then R+2*(D+1) else R)
      <= 2^60*(2*r_j-r_(j-1)-r_(j+1)-4).

Using the lower endpoint for a negative h is essential. The common
scale H/(4096^D*S) multiplying the exact homogeneous reference weights
is positive and cancels. Thus this comparison implies the original
WeightCheck for actual coefficients, including the zero-padded exterior
neighbors. It eliminates the large homogeneous denominator from the
point computations.

The external tester skips only all-zero triples outside the nonzero
window, retaining L-2 and U+2 as boundary tests. The quadratic h
decreases in either tail when L <= xi <= U. The function
h -> h*(if h>=0 then upper else lower) is monotone when both masses are
nonnegative. Thus each omitted zero triple follows from the nearest
checked all-zero triple. The Lean candidate currently uses a linear
full padded stream; the tail-pruned version is a further performance
improvement, not a trusted omission in Lean.

## Lean integration

- BBFM7CentralCachedSource: table_get, radix_mass_bound,
  balanced_get, sourceDigits_eq, sourceDigits_packedCoeff.
- BBFM7CentralDyadicReplay: powFloor_bounds, scaled_floor_bounds,
  scan_window, reference_of_scan, check_source_sound, fastRow_sound,
  fastFullReplay_sound.

The final theorem is an implication from the concrete optimized
Boolean fastFullReplay=true to #367's fullReplay=true. All 256 rows
and all 6469 existing witnesses are selected by the executable
definition, with no supplied coefficient or accuracy assumption.
It does NOT yet prove the concrete optimized Boolean is true.
This approach avoids the expensive reference recursion and redundant
homogeneous weights; kernel timing and possible elaboration repairs
remain to be checked. The full packed route #376 is a separate
parallel attempt, not claimed here.

## Reproduction

The exact test is below. Save as source.cpp, compile with
g++ -O3 -std=c++17 source.cpp -lgmpxx -lgmp -o source.
Run ./source 511 for the full source diagnostic. To reproduce the
row256 accepted check, extract the pinned concrete data using:

```python
import re
from pathlib import Path
p=Path("Swarm/Contributions/BBFM7CentralWitness256.lean").read_text()
row=p.split("def row256 : List Witness := [",1)[1].split("\n]",1)[0]
w=re.findall(r"⟨(\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), \[([0-9, ]+)\]⟩",row)
assert len(w)==31
with open("row256.txt","w") as f:
    for z in w:
        print(z[0],z[4],z[3],z[8].replace(",",""),file=f)
```

Then run ./source 256 row256.txt. The C++ diagnostic explicitly
checks the carry bound and source packed equality; it is not imported
by Lean.

```cpp
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <algorithm>
#include <chrono>
#include <cassert>
#include <fstream>
using Z=mpz_class; using V=std::vector<Z>;
constexpr unsigned K=2048, P=2304;
unsigned jumpLen(unsigned m){ return 2*(m&-m); }
unsigned degree(unsigned m){unsigned d=0; for(unsigned p=1;p<=m;p*=2)d+=2*(m/p)*p;return d;}
Z shift(const Z& a,unsigned k){Z r; mpz_mul_2exp(r.get_mpz_t(),a.get_mpz_t(),k);return r;}
Z jumpPacked(Z x,unsigned m,unsigned bits){for(unsigned p=1;p<jumpLen(m);p*=2)x+=shift(x,2*p*bits);return x;}
V packedRows(unsigned m,unsigned bits){if(!m)return V{1};V child=packedRows(m/2,2*bits), a{1};a.reserve(m+1);Z bin=1;for(unsigned i=1;i<=m;i++){bin+=2*shift(bin,bits)+shift(bin,2*bits);a.push_back(jumpPacked(a.back(),i,bits)+bin*child[i/2]);}return a;}
V unpack(const Z& x,unsigned bits,unsigned d){assert(bits%8==0);std::vector<unsigned char> buf((d+1)*(bits/8),0);size_t count;mpz_export(buf.data(),&count,-1,1,0,0,x.get_mpz_t());assert(count<=buf.size());V v(d+1);for(unsigned j=0;j<=d;j++)mpz_import(v[j].get_mpz_t(),bits/8,-1,1,0,0,buf.data()+j*(bits/8));return v;}
Z pack(const V& v,unsigned bits){std::vector<unsigned char> buf(v.size()*(bits/8),0);for(size_t i=0;i<v.size();i++){assert(mpz_sizeinbase(v[i].get_mpz_t(),2)<=bits);size_t count;mpz_export(buf.data()+i*(bits/8),&count,-1,1,0,0,v[i].get_mpz_t());}Z x;mpz_import(x.get_mpz_t(),buf.size(),-1,1,0,0,buf.data());return x;}
V jumpVector(const V& a,unsigned m){unsigned L=jumpLen(m);V b(a.size()+2*(L-1));for(size_t j=0;j<b.size();j++){if(j>=2)b[j]=b[j-2];if(j<a.size())b[j]+=a[j];if(j>=2*L && j-2*L<a.size())b[j]-=a[j-2*L];assert(b[j]>=0);}return b;}
V conv(const V&a,const V&b){Z sa=0,sb=0;for(auto&x:a)sa+=x;for(auto&x:b)sb+=x;Z mass=sa*sb;unsigned bits=(mpz_sizeinbase(mass.get_mpz_t(),2)+7)/8*8;return unpack(pack(a,bits)*pack(b,bits),bits,a.size()+b.size()-2);}
V vectorRow(const std::vector<V>& rows,unsigned m){V a=jumpVector(rows.back(),m), child(2*rows[m/2].size()-1);for(size_t i=0;i<rows[m/2].size();i++)child[2*i]=rows[m/2][i];V bin(2*m+1);bin[0]=1;for(unsigned i=1;i<=2*m;i++){bin[i]=bin[i-1]*(2*m-i+1)/i;}V b=conv(child,bin);assert(a.size()==b.size());for(size_t i=0;i<a.size();i++)a[i]+=b[i];return a;}
V powerFloors(unsigned D,unsigned n){V a(D+1);a[0]=Z(1)<<P;for(unsigned j=1;j<=D;j++)a[j]=(a[j-1]*n)>>12;return a;}
bool fixedCheck(const V& c,const V& p,unsigned long B,unsigned R2,unsigned xi,long long& checks){unsigned D=c.size()-1;V r(c.size());Z A=0;for(unsigned j=0;j<=D;j++){r[j]=c[j]*p[j];A+=r[j];}unsigned bitlen=mpz_sizeinbase(A.get_mpz_t(),2);unsigned s=bitlen>100?bitlen-100:0;Z E=shift(Z(D),K);assert(E<=shift(Z(1),s));Z T=0;int L=D+1,U=-1;for(unsigned j=0;j<=D;j++){r[j]>>=s;T+=r[j];if(r[j]!=0){L=std::min(L,int(j));U=int(j);}}assert(T>0);assert(L<=int(xi)&&int(xi)<=U);Z upper=T+2*(D+1);Z scale=Z(1)<<60;auto at=[&](int j)->Z{return j>=0&&j<=int(D)?r[j]:Z(0);};for(int j=L-2;j<=U+2;j++){long diff=long(j)-long(xi);Z h=Z(B)*(long(R2)-diff*diff);Z delta=2*at(j)-at(j-1)-at(j+1)-4;Z lhs=h*(h>=0?upper:T);++checks;if(lhs>scale*delta){std::cerr<<"failure j="<<j<<" xi="<<xi<<"\n";return false;}}return true;}
int main(int argc,char**argv){auto start=std::chrono::steady_clock::now();unsigned maxM=argc>1?std::stoi(argv[1]):511;V packed=packedRows(maxM,K);std::cout<<"cached packed table complete rows="<<packed.size()<<std::endl;std::vector<V> rows{V{1}};unsigned maxMass=1;for(unsigned m=1;m<=maxM;m++){rows.push_back(vectorRow(rows,m));assert(rows[m].size()==degree(m)+1);assert(pack(rows[m],K)==packed[m]);Z mass=0;for(auto&c:rows[m])mass+=c;assert(mass<(Z(1)<<K));maxMass=std::max(maxMass,unsigned(mpz_sizeinbase(mass.get_mpz_t(),2)));}std::cout<<"independent vector row match: "<<maxM+1<<" max mass bits="<<maxMass<<std::endl;long long pairs=0,coeffs=0;for(unsigned a=224;a<=maxM;a++){V row=rows[a];Z x=packed[a];for(unsigned M=a;M<=std::min(a+32,maxM);M++){if(M>a){row=jumpVector(row,M);x=jumpPacked(x,M,K);}if(M<256)continue;assert(row.size()==degree(M)+1);assert(pack(row,K)==x);Z mass=0;for(auto&c:row)mass+=c;assert(mass<(Z(1)<<K));++pairs;coeffs+=row.size();}if(a%64==0)std::cout<<"prefix cutoff="<<a<<" pairs="<<pairs<<std::endl;}
std::cout<<"PASS exact prefixes="<<pairs<<" coefficients="<<coeffs<<" time="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"s"<<std::endl;
if(argc>2){std::ifstream f(argv[2]);unsigned n,R2;unsigned long B;long long checks=0,tilts=0;std::vector<V> prefs;for(unsigned a=224;a<=256;a++){V v=rows[a];for(unsigned i=a+1;i<=256;i++)v=jumpVector(v,i);prefs.push_back(std::move(v));}while(f>>n>>B>>R2){V p=powerFloors(degree(256),n);for(unsigned i=0;i<33;i++){unsigned xi;assert(f>>xi);assert(fixedCheck(prefs[i],p,B,R2,xi,checks));}++tilts;std::cout<<"accepted tilt="<<n<<" cumulative="<<checks<<std::endl;}std::cout<<"PASS exact fixed interval checks tilts="<<tilts<<" prefixes="<<33*tilts<<" points="<<checks<<std::endl;}
}
```

For the all-row initial or full accepted-only reproduction, extract each
existing row from the same pinned witness modules (do not rerun the
witness search):

```python
import re
from pathlib import Path
pattern=r"⟨(\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), \[([0-9, ]+)\]⟩"
total=0
with open("accepted.tsv","w") as f, open("initial.tsv","w") as g:
    for base in range(256,512,16):
        p=Path(f"Swarm/Contributions/BBFM7CentralWitness{base}.lean").read_text()
        for M in range(base,base+16):
            row=p.split(f"def row{M} : List Witness := [",1)[1].split("\n]",1)[0]
            ws=re.findall(pattern,row)
            assert ws and int(ws[0][0])==4096
            for z in ws:
                print(M,z[0],z[4],z[3],z[8].replace(",",""),file=f)
                total+=1
            z=ws[0]
            print(M,z[4],z[3],file=g)
assert total==6469
```

Replace main in source.cpp with the following initial-witness tester
(the source and fixedCheck functions are unchanged):

```cpp
int main(int argc,char**argv){
  std::vector<V> rows{V{1}};
  for(unsigned m=1;m<=511;m++)rows.push_back(vectorRow(rows,m));
  std::ifstream f(argv[1]);unsigned m,R2;unsigned long B;
  long long checks=0,pairs=0;
  while(f>>m>>B>>R2){
    V p=powerFloors(degree(m),4096);
    for(unsigned a=m-32;a<=m;a++){
      V v=rows[a];
      for(unsigned i=a+1;i<=m;i++)v=jumpVector(v,i);
      assert(fixedCheck(v,p,B,R2,degree(m)/2,checks));++pairs;
    }
    if(m%16==0||m==511)
      std::cout<<"initial row="<<m<<" pairs="<<pairs<<" points="<<checks<<std::endl;
  }
  assert(pairs==8448);
  std::cout<<"PASS all 256 initial tilts, pairs="<<pairs<<" points="<<checks<<std::endl;
}
```

For a full accepted-only run (not executed here), use accepted.tsv and
cache the 33 exact prefix vectors when M changes:

```cpp
int main(int argc,char**argv){
  std::vector<V> rows{V{1}};
  for(unsigned m=1;m<=511;m++)rows.push_back(vectorRow(rows,m));
  std::ifstream f(argv[1]);unsigned m,n,R2,old=0;unsigned long B;
  long long checks=0,pairs=0,tilts=0;
  std::vector<V> prefs;
  while(f>>m>>n>>B>>R2){
    if(m!=old){
      prefs.clear();
      for(unsigned a=m-32;a<=m;a++){
        V v=rows[a];
        for(unsigned i=a+1;i<=m;i++)v=jumpVector(v,i);
        prefs.push_back(std::move(v));
      }
      old=m;
    }
    V p=powerFloors(degree(m),n);
    for(unsigned i=0;i<33;i++){
      unsigned xi;assert(f>>xi);
      assert(fixedCheck(prefs[i],p,B,R2,xi,checks));++pairs;
    }
    ++tilts;
  }
  assert(tilts==6469&&pairs==213477);
  std::cout<<"PASS "<<tilts<<" "<<pairs<<" "<<checks<<std::endl;
}
```

## Verification boundary

Local Lean/Lake/gh absent, Git DNS blocked. Board connector used.
Required local check_research.py and kernel/axiom audit were not run;
pinned Research CI and peer review are mandatory. No protected source
changed; no terminal proof or all-row kernel acceptance is claimed.
Keep #178 and #1 open.
