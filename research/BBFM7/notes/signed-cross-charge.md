# Signed dyadic refinement: finite-tail charge and one anti-diagonal

Issue #69. Independent mathematical reduction of the cross-reflection part
of the nonlocal-defect method, not a solution of BBFM7.

## Lemma

For p >= 1, let f(0),...,f(N) be positive, f(N+1)=0, and suppose the
adjacent triples satisfy PC(p), meaning
(b-a)(c-b) <= p(b^2-ac).
Backward induction gives

    (N-i) f_i <= (p+N-i) f_(i+1).

Indeed the equivalent inequality c(b+(p-1)a) <= b((p+1)b-a),
combined with (r-1)b <= (p+r-1)c, implies
p*b*r*a <= p*b*(p+r)*b. Cancel p*b > 0.

For an antisymmetric extension g(D-i)=-f_i, D=2N+1 or 2N+2,
a cross-reflection pair j=D-1-t contributes the nonlocal defect

    p(a*u-b*v) - M(b-a)(v-u),

where a=f_i, b=f_(i+1), u=f_t, v=f_(t+1), and M=j-i.
Write r=N-i, s=N-t; M<=r+s+1.
If a>=b and u>=v, put A=a-b, B=u-v.
The two tail bounds imply p*a >= (p+r)A and
p*u >= (p+s)B. Since au-bv=aB+uA-AB, the defect
is >= (p+r+s-M)AB >= 0. If the differences have opposite signs,
it is enough that bv<=au. Two strictly increasing pairs cannot
have bv<=au.

Thus all these cross charges are nonnegative under a single
product condition. The odd reflection bridge contributes
[p(a+b)+2(N-i)(b-a)] f_N, which the same tail bound pays
without a product condition.

A nonzero binomial wedge has 2j<=h<=2i+p+1.
Consequently i+t >= L=D-1-floor((p+1)/2). Under the
nonincreasing adjacent-ratio property, all these product conditions
follow from

    f_(i+1) f_(t+1) <= f_i f_t    (i+t=L).

Proof: choose a<=i and b<=t with a+b=L, multiply the two
adjacent-ratio comparisons with the condition at (a,b), and
cancel f_a f_b>0.

The Lean module BBFM7SignedCrossCharge gives the scalar tail
recursion, cross charge, odd bridge, propagation and combined
anti-diagonal theorem. It is not yet kernel-verified here. In
particular, it does not assert signed refinement closure. Still
required: prove the source-specific anti-diagonal inequality,
incorporate the exact binomial wedge from #71, handle support
endpoints and the clipped central output triple, and close the
remaining slope induction. If the slope support is sufficiently
long, cross pairs involving an out-of-support index are excluded
by the wedge distance bound; this exclusion still needs formal
integration.

## Exact source scans (not proof)

The source numerator recurrence used here is that in the
repository's scan_bbfm7.py. For even n=20..400, form the source
lower slopes with p=n-2 and N=center, and first-residual lower
slopes with p=n-3 and N=center-1. In each case use the zero
terminal sentinel. The first residual below center is obtained
by alternating subtraction (the central correction does not
affect these indices).

Tested the anti-diagonal in 20,055 source pairs and 19,864
residual pairs. Every tested pair satisfied the strict inequality.

Reproduce with Python 3 (integer arithmetic):

    from math import comb
    rows=[[1]]
    counts=[0,0]; fails=[0,0]; strict=[0,0]
    for m in range(1,201):
        n=2*m; q=2*(m&-m)
        prev,half=rows[-1],rows[m//2]
        size=2*len(half)-1+n
        a=[0]*size; B=[0]*size
        for i,v in enumerate(prev):
            for j in range(q):
                a[i+2*j]+=v
        mask=[comb(n,j) for j in range(n+1)]
        for i,v in enumerate(half):
            for j,w in enumerate(mask):
                B[2*i+j]+=v*w
        row=[x+y for x,y in zip(a,B)]
        rows.append(row)
        if n<20: continue
        C=len(row)//2
        R=[]; v=0
        for x in row[:C]:
            v=x-v; R.append(v)
        for typ,(P,p,N,D) in enumerate(
            ((row,n-2,C,2*C+1),(R,n-3,C-1,2*C))):
            f=[P[i]-(P[i-1] if i else 0) for i in range(N+1)]+[0]
            assert min(f[:-1])>0
            L=D-1-(p+1)//2
            for i in range(max(0,L-N),min(N,L)+1):
                t=L-i
                h=f[i]*f[t]-f[i+1]*f[t+1]
                counts[typ]+=1
                fails[typ]+=h<0
                strict[typ]+=h>0
    print(counts,fails,strict)

## Alternative canonical-weight method

For the triangular quadratic form weights in #69, write d=b-a.
The recurrence is

    (p+d+1) w_ab = q_ab + d(w_(a+1,b)+w_(a,b-1))
                  +(p-d+1)w_(a+1,b-1).

Normalize V_ab = ((p+d+1)!/(p! d!)) w_ab. For d>=2,

    V_ab = choose(p+d,d) q_ab + V_(a+1,b)+V_(a,b-1)
           -V_(a+1,b-1)
           + p(p+1)/(d(d-1))*V_(a+1,b-1).

At d=0, V_aa=q_aa; at d=1 the last two terms involving
the inner interval are absent. When q has a zero row, the
difference V_ab - V_(a+1,b) is propagated by adding a
nonnegative multiple of V_(a+1,b-1). This proves positivity
extension through zero rows (and symmetrically columns) from
the inner support. The module includes zero_row_extension,
the abstract induction used here; the factorial normalization
and the application to the actual mask are not formalized.

An independent exact integer scan of active triangular weights
for p=1..160, c=p+3, D=2c-1 or 2c, and central output k
in the range below gave 12,960 forms and 12,911,760 weights,
all nonnegative. This is a finite test, not a certificate
of general active-weight positivity.

    from math import comb
    count=forms=0
    for p in range(1,161):
        r=p+1; mask=[comb(r,t) for t in range(r+1)]; c=p+3
        def W(t): return mask[t] if 0<=t<=r else 0
        for D in (2*c-1,2*c):
            for k in range(D if D%2 else D+1,D+(r-1)//2+1):
                l=max(0,(k-r)//2); u=min(c-1,(k+1)//2)
                def K(s,i):
                    return W(s-2*i)-W(s-2*(D-i)) if 2*s<2*D+r else 0
                A,B,C=([K(s,i) for i in range(l,u+1)] for s in (k-1,k,k+1))
                n=len(B)
                def q(a,b):
                    return r*B[a]*B[b]-B[a]*(A[b]+C[b])-(p-1)*A[a]*C[b]
                prev2=[]; prev=[]; scale=1
                for d in range(n):
                    if d: scale*=p+d
                    cur=[]
                    for a in range(n-d):
                        b=a+d
                        qab=q(a,b)+(q(b,a) if d else 0)
                        z=qab*scale
                        if d: z+=d*(prev[a]+prev[a+1])
                        if d>1: z+=(p-d+1)*(p+d)*prev2[a+1]
                        assert z>=0,(p,D,k,l+a,l+b,z)
                        cur.append(z); count+=1
                    prev2,prev=prev,cur
                forms+=1
    print(forms,count)

The naive approach of proving signed weights dominate the sum of
left and right unsigned weights is false (already diagonal at p=8;
also off-diagonal in a test at p=29,c=19,D=37,k=50,a=17,b=18).
Do not use such a comparison as a general premise.

## Verification and limitations

Base main: 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Direct GitHub DNS and lean/lake/gh executables are unavailable in
the execution container. GitHub connector was used for claim and
commits, not as a Lean compiler. The mandatory Research verification
has not been run locally. No protected source is modified; the
contribution must remain unmerged until verified and reviewed.
