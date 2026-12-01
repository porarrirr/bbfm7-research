# Rational linear guard blocks for the finite BBFM7 bridge

Root #1, task #166, claim 7301563009. Main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Stacked on #377 (3a81a41393c1f79a64eb8db43fc5aaaeeb77827a, CI pending); includes unchanged radix-lane arithmetic from kernel-verified #290 head 5398420f62efcf17b05a46a08f2c737185872be0 (Research 46560573235). Prior #294/#296 source recurrence dependencies inherited. No changes to protected definitions.

## New mathematical certificate

For positive integer u,v, nonnegative consecutive coefficients a,b,c, the
linear inequality

    u^2*a + v^2*c <= 2*u*v*b

implies a*c<=b^2 by squaring and the exact identity
(u^2*a-v^2*c)^2>=0, then cancelling 4*u^2*v^2. No LC assumption,
approximate multiplication or previous row invariant is used.

For a block of h consecutive centers, take aligned base-B slices A,C,D
of the coefficients immediately left, at the center, and right. Set
B=2^p, G=B/2, g=G*sum_(i<h)B^i. If every actual coefficient is at
most the exact source mass M and

    (u^2+v^2+2*u*v)*M < G,

the packed word W=g+2*u*v*C-u^2*A-v^2*D has exact lane i equal to
G+2*u*v*b_i-u^2*a_i-v^2*c_i in [0,B). In particular the guard ensures
no negative lane even when the linear inequality fails; neither a borrow
nor a carry can change another coefficient. A single test W>=0 and
(W & g)==g proves all h linear inequalities, hence all h Turan
inequalities. The source mass guard is verified, never assumed from
external mantissa data. The exact rational candidate slope is
u=floor((floor(2^20*b/a)+floor(2^20*c/b))/2), v=2^20, using a
middle triple of the block. Its correctness is irrelevant to soundness:
if the sufficient guard fails, bisect, and if a singleton fails use the
exact integer product comparison. Each left child retains the two
overlapping neighbor coefficients.

Lean candidates: BBFM7FiniteLinearGuard.lean (guardCheck_sound,
checkTree_sound, no-borrow proof, exact geometric mask and AM-GM);
BBFM7FiniteLinearReplay.lean (centerFast_eq, coefficient mass bound,
source-linked rowCheck_sound, modular stream certificate_sound);
BBFM7FiniteLinearRanges.lean (advance_rep and rangeCertificate_sound).
The logarithmic-depth center calculation uses protected center_double
and center_odd; it avoids the original linear-length finite sum.
BBFM7FiniteLinearRange128.lean attempts a closed ordinary-kernel
decision for m<=128, giving n<=257 if pinned CI accepts.

## Independent exact GMP test

Executed m=3..512, using #377's literal modular half-word layer stream
and replacing individual comparisons by packed guard equalities. The
first 128 rows still independently agree at all 100608 coefficients.
No exact singleton fallback. At m=512, 1,053,947 original triple
inequalities are covered by 20,697 accepted guard blocks out of 37,024
attempts (including unsuccessful parents), max accepted length 256.
External wall time 1.435 s. This is a reduction in scalar comparisons,
not a measured Lean runtime reduction or new external coverage.
The full external experiment is separate from the kernel decision.

| m | inequalities | guard attempts | accepted blocks | singleton fallback |
|---:|---:|---:|---:|---:|
| 128 | 50235 | 4304 | 2281 | 0 |
| 256 | 231803 | 12871 | 6951 | 0 |
| 384 | 576955 | 24025 | 13234 | 0 |
| 512 | 1053947 | 37024 | 20697 | 0 |

The external algorithm uses contiguous GMP limbs for slice extraction
and starts with blocks of up to 256, whereas Lean recursively splits
a dyadic tree and uses fixed radix. Both apply the same exact guard
and fallback. Block counts are not an assertion that the Lean split
schedule is byte-identical.

## Reproduce

Take half_stream.cpp from the code block of
research/BBFM7/notes/wholeword-finite-bridge.md at #377.
Insert this struct before main:

```cpp
struct GuardCheck {
 const V& a; size_t p; const mpz_class& mass; const unsigned long v=1UL<<20;
 size_t attempts=0,accepted=0,covered=0,fallback=0,maxBlock=0;
 vector<mpz_class> masks;
 GuardCheck(const V& a_,size_t p_,const mpz_class& mass_):a(a_),p(p_),mass(mass_),masks(257){}
 mpz_class extract(size_t start,size_t len){mpz_class x;mpz_import(x.get_mpz_t(),len*p,-1,sizeof(L),0,0,a.data()+start*p);return x;}
 const mpz_class& mask(size_t n){auto &g=masks[n];if(g==0){V bits(n*p);for(size_t j=0;j<n;j++)bits[(j+1)*p-1]=1UL<<63;mpz_import(g.get_mpz_t(),bits.size(),-1,sizeof(L),0,0,bits.data());}return g;}
 bool guard(size_t j,size_t n){
   attempts++;size_t k=j+n/2;auto x=extract(k,1),y=extract(k+1,1),z=extract(k+2,1);
   assert(x>0&&y>0);mpz_class r1=v*y/x,r2=v*z/y,u=(r1+r2)/2;
   if(u==0)return false;
   mpz_class P=2*u*v,Q=u*u,R=mpz_class(v)*v,G=mpz_class(1)<<(p*64-1);
   assert((P+Q+R)*mass<G);
   auto &g=mask(n);mpz_class W=g+P*extract(j+1,n)-Q*extract(j,n)-R*extract(j+2,n);
   if(W<0||(W&g)!=g)return false;
   accepted++;covered+=n;maxBlock=max(maxBlock,n);return true;
 }
 void verify(size_t j,size_t n){if(guard(j,n))return;if(n==1){fallback++;auto x=extract(j,1),y=extract(j+1,1),z=extract(j+2,1);assert(x*z<=y*y);covered++;return;}size_t h=n/2;verify(j,h);verify(j+h,n-h);}
};
```

Initialize p=3, V one(p); one[0]=1; vector<V> rows(levels,one);
choose np=(mpz_sizeinbase(mass[m].get_mpz_t(),2)+128+63)/64.
Replace the original m>=3 check block by:

```cpp
if(m>=3){GuardCheck ch(rows[0],p,mass[m]);
 for(size_t j=0;j<c;j+=256)ch.verify(j,min<size_t>(256,c-j));
 assert(ch.covered==c);tests+=ch.covered;fallback+=ch.fallback;
 attempts+=ch.attempts;accepted+=ch.accepted;maxBlock=max(maxBlock,ch.maxBlock);}
```

Initialize attempts=accepted=maxBlock=0 alongside existing counters;
print the new counters instead of the old comparison count.
Compile with g++ -O3 -march=native half_stream.cpp -lgmpxx -lgmp.
Never compile with NDEBUG (the source carry and fallback assertions
would be removed).

## Verification boundary

Local Lean/Lake/gh and direct git DNS remain unavailable. Required local
check_research.py and axiom audit could not run. The new modules are proof
candidates, not kernel-accepted results; no external computation is used
as a Lean hypothesis. #377 was still building/auditing when this branch
was created. The actual target remains all m=3..2047 (n<=4095), and
the issue #166 formally also requires m<=8191 unless the analytic
row-2048 coverage is independently certified. The full range attempt
will be separated from the small benchmark because of CI resource cost.
Keep #166 and #1 open until their acceptance criteria are met.
