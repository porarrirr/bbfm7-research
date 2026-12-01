# One-bit curvature and removal of the outer-mask obstruction in the linear bulk

Root #1; scope #35; related #105, #110, #112, #113. This is an
all-size mathematical advance, not a terminal BBFM7 proof. The new Lean
modules are candidates, not certified until CI succeeds. The all-size
source growth argument of #110 is used as a mathematical result (its
Lean verification is still outstanding). No protected file is changed.

## 1. Shorter dyadic mask: exact identity, not a finite-range hypothesis

Let f be nonnegative, positive on its support interval, symmetric and
unimodal, and PC(p) in the exact repository sense. For the ordinary LC
conclusion, the dyadic refinement needs only p Bernoulli factors, not
p+1, for p>=2.

Use the verified nonlocal identity from #71 (head
d6025e978c1c7b847abfa51bd9353cf31365712f). Set q=p-1, and take
u_i=choose(q,h-2i), v_i=choose(q,h-2i-1), U=sum u_i f_i,
V=sum v_i f_i, U'=sum u_i f_(i+1), V'=sum v_i f_(i+1).
Write A=U+V, B=U+V', C=U'+V'. Put L_t equal to the wedge-weighted
double sum of nonlocal PC(t) defects, in the notation of #71.
Its exact formulas give

    q(B^2-AC)-(B-A)(C-B)=L_q
    L_(q+1)-L_q=2(V'U-VU').

Eliminating L_q gives the NEW identity

    (q+1)(B^2-AC) = L_(q+1)+(C-A)(V'-U).

L_(q+1)>=0 by ordered wedge signs and the PC(q+1) input.
At a lower-half coefficient, V'-U is an adjacent difference of the
order-q refinement, and C-A is a two-step difference of the order-(q+1)
refinement. Both are nonnegative by symmetric unimodality, since q>=1;
at the center C=A. Reflection proves the upper-half inequalities.
Outside the support they are automatic. This proves the shortened
ordinary-LC closure. It does NOT claim preservation of PC(p) with
the shorter mask.

The candidate theorem is ShortMask.short_refinement_lc in
Swarm/Contributions/BBFM7ShortMaskLC.lean. The new identity also
appears there separately. This depends on #71, already CI-green,
rather than re-proving its entire wedge transport.

## 2. Curvature controls the probability of inserting any specified bit

Write P_m=numB(2m), A_m=jump(m-1)*P_(m-1),
B_m=(1+X)^(2m) P_floor(m/2)(X^2), and P_m=A_m+B_m.
Let h=floor(m/2), Q=P_h, r=2m and H=(1+X)^(r-1)Q(X^2).

Assume the smaller-source PC(2m-1,Q) supplied by the doubled-PC
induction (the usual lower-source premise, not a new target).
The shorter-mask theorem proves ordinary LC of H, with no assumption
about the sign of the full mixed defect at m.

Condition a uniformly labelled r-bit subset, together with a lower
index u of weight Q[u], on total index j=2u+t, where t is its size.
The probability that a fixed bit is selected is

    pi_j = H[j-1]/B_m[j] = H[j-1]/(H[j-1]+H[j]).

Thus pi is nondecreasing, by H's LC. At an interior k define

    gamma = B_m[k]^2/(B_m[k-1] B_m[k+1])-1.

With x=pi_(k-1), y=pi_k, z=pi_(k+1),

    gamma+1 = z(1-x)/(y(1-y)),
    gamma >= z-x >= 0.

The first equality follows from
pi_(j+1)/(1-pi_j)=B_m[j]/B_m[j+1]; the inequality follows from

    z(1-x)-y(1-y)-(z-x)y(1-y)
       = (z-y)(1-y)^2+(y-x)y^2+(z-y)(y-x) >= 0.

This is an exact curvature charge, even for arbitrarily small gamma.
It uses all coefficients of H, not an approximate Gaussian.

## 3. Exact two-step posterior coupling for the real source

In the verified two-level source formula of #105, let
F_j=sourceBlock(m,j), Z=(1+X)^2, Y=1+X^2,
Q_a=prefixNumerator(h,a), and a=floor((m-l)/2). Then

    F_(m-l) = Z^(m-l) Y^l Q_a(X^2),    1<=l<=m.

All Q_a have the same aligned degree as Q=Q_h and 0<=Q_a[u]<=Q[u].
For q_u=Q[u]>0 set L_l(u)=Q_a[u]/q_u.
Let H_l(t) be the probability that none of l fixed disjoint marked
pairs is split in a uniformly random t-subset of the r bits. In
particular its numerator is the coefficient of Z^(m-l)Y^l and its
denominator is choose(r,t).

Define the genuine relative summands R_l(j)=F_(m-l)[j]/B_m[j] and
R(j)=A_m[j]/B_m[j]=sum_l R_l(j). Then exactly

    R_l(j)=E_(p_j)[L_l(u) H_l(j-2u)],
    p_j(u)=q_u choose(r,j-2u)/B_m[j].

Couple the lower indices U_-~p_(k-1), U_+~p_(k+1).
The binomial stride-two likelihood ratio is increasing in u, so
U_- is stochastically below U_+. The shifted likelihood ratio
p_(k+1)(u+1)/p_(k-1)(u) is proportional to q_(u+1)/q_u, which
is decreasing by smaller-source LC. Thus U_+-1 is stochastically
below U_-. These statements also hold with zero-extension, by the
corresponding ordered cross-product inequalities and the ordered
endpoints of their support intervals. Equivalently their cumulative
distributions interlace:
F_+(u)<=F_-(u)<=F_+(u+1). The common-quantile coupling therefore
has U_+-U_- in {0,1}. This is the parity-preserving coupling also
investigated in #112.

On stay (U_+=U_-), the bit subset grows by adding two uniformly
random remaining bits. On advance (U_+=U_-+1), the bit subset is
unchanged. The subsets have the required uniform marginals, including
the boundary sizes. In particular, the probability that a particular
bit is inserted is pi_(k+1)-pi_(k-1), and is at most gamma.

The absolute outer-mask charge is

    c_l = E_stay[L_l(U_-) |H_l(t+2)-H_l(t)|],
    C_mask = sum_(l=1)^m c_l.

Here E_stay denotes the expectation with the stay indicator, not
conditional normalization. The indicator of no-split can change
only if a marked bit is inserted. Since L_l<=1, the union bound
over its 2l marked bits and the preceding exact curvature give

    c_l <= 2 l gamma.                                  (1)

No independent-slice LC or artificial rescaling is needed.

## 4. The geometric source cannot vanish too fast (unconditional)

Let s_m=max_k P_m[k]/A_m[k] over the full support, m>=2.
In fact uniformly in k,

    s_m + 5/2 <= 90 (7/5)^floor(log2 m).

For odd m>=3 the last earlier block is
Y(1+X)^(2m-2)Q(X^2). The coefficientwise bound
3Y(1+X)^2 >= (1+X)^4, extended by convolution with the nonnegative
remaining binomial factors, gives s_m<=4.

For even m=2h>=4, the last two earlier blocks, using the exact
two-level formula, are

    Y(1+X)^(2m-2) A_h(X^2),
    Y^2(1+X)^(2m-4) A_h(X^2).

The first alone gives s_m<=1+3s_h. For 2m>=32 the two together give
s_m<=1+(7/5)s_h: use the fixed coefficientwise inequality

    7[Y(1+X)^30+Y^2(1+X)^28] >= 5(1+X)^32

and convolve with (1+X)^(2m-32). This is a 33-coefficient
integer check (minimum difference 9), not a large-size assumption.
For m=2 the two recurrence summands are
A=[2,2,4,2,4,2,4,2,2], B=[2,8,14,16,16,16,14,8,2],
so s_2<=9. Positivity of A on its full support follows at all
subsequent m from these lower comparisons and positivity of P.
For m<16 the weaker recurrence gives s_m<=85. For even m>=16,
s_m+5/2 <= (7/5)(s_h+5/2); odd m uses s_m<=4.
Induction now proves the displayed bound.

In particular, with R(k)=A_m[k]/B_m[k] and e=floor(log2 m),

    R(k) >= 1/[90(7/5)^e],
    m R(k) >= (10/7)^e / 90 -> infinity uniformly in k.

This holds through exact dyadic jumps, with no PC or LC premise.
The stronger fact sqrt(m) R(k)->infinity follows since 7/5<sqrt(2).

## 5. A relative rare-event bound, valid even at very small curvature

The following argument uses the all-index mathematical Growth result
of #110, not yet a Lean-certified result:
Growth(d,V) means t V[t]<=(d+t-1)V[t-1].
It supplies Growth(2m,A_m), Growth(2m,P_m), Growth(2m,B_m) and

    F_j[t] <= (2m+t-1)/(2m+2t-1) F_(j+1)[t]
    (4<=j<m, 1<=t<=center(2m)).

For clarity, the additional prefix Growth needed here follows
from the SAME unconditional argument, not from an unproved prefix
curvature hypothesis. On row h, every j>=1 has
Growth(2h-2min(j,h-j),F_j). For F_0+F_1 the possible deficit at
target 2h is at most (t-3)F_1[t-1], and only at even t.
For a>=floor(h/2), the slack from j=2..floor(h/2), by coefficient
monotonicity, is at least
(floor(h/2)(floor(h/2)+1)-2) F_1[t-1].
For h>=128 the row degree is <=2h(1+floor(log2 h))<=h^2/8.
This slack pays the entire deficit. Thus

    Growth(2h,Q_a),   h>=128, a>=floor(h/2).

(The degree bound includes all support indices; beyond it the
growth inequality is automatic.)

Suppose m>=256, m+1<=k<center(2m). For l<=m/4 the above prefix
bound applies. Put r'=2(m-l) and T=(1+X)^l Q_a.
Growth is additive under ordinary convolution, so
Growth(2h+l,T), with 2h+l<=5m/4. In the weighted event of no split
with the lower prefix retained, let t' be the number of selected
unmarked bits. Its nonnegative unnormalized distribution at index
j is exactly

    w(t') = choose(r',t') T[(j-t')/2],

on the correct parity, zero elsewhere; summing w gives F_(m-l)[j].
For m<=j<=deg(P_m)-m and t'<=m/2 with w(t')>0,
u=(j-t')/2>=m/4. Growth gives T[u-1]>=T[u]/6.
Since r' >= 3m/2, the binomial two-step ratio yields

    w(t'+2) >= m^2/[12(t'+1)(t'+2)] w(t').

Consequently m^2 w(t') <= 24(t'+1)^2 w(t'+2), and
m w(t')/(t'+1) <= 3(w(t')+w(t'+2)).
Sum this inequality over the low t' values: the total is at most
6 sum w. The high t' values contribute at most 2 sum w.
This proves E[1/(t'+1)]<=8/m. Reflection of the symmetric
T and the binomial factor (j goes to deg(P_m)-j) proves
E[1/(r'-t'+1)]<=8/m as well.

Under the nested-subset coupling at a stay, breakage of the no-split
event when adding two bits has probability at most
4l H_l(t)/(r-t). The reverse change, removing two bits, has probability
at most 4l H_l(t+2)/(t+2). This follows by union bound over the marked
bits in the complement or in the upper subset, respectively.
Therefore

    |H_l(t+2)-H_l(t)| <= 4l[H_l(t)/(r-t)+H_l(t+2)/(t+2)].

At a stay, both denominators are at least two. Also r-t is at
least the number of missing unmarked bits, and t+2 at least
the number of selected unmarked bits at the upper endpoint.
Their reciprocals are bounded by twice the reciprocal of the
corresponding unmarked number plus one. The stay coupling masses
are bounded by the full lower and upper posterior marginals.
Multiplying by L_l, integrating, and using the preceding
expectation estimates gives

    c_l <= (64 l/m)[R_l(k-1)+R_l(k+1)].                  (2)

For l>m/4 use the trivial bound c_l<=R_l(k-1)+R_l(k+1).
Thus (2) holds for EVERY l, including the distant blocks.
It does not assume uniform LC of individual source blocks.

## 6. Main new bulk estimate: all outer-mask error is asymptotically negligible

Combine (1) and (2):

    c_l^2 <= (128 l^2/m) gamma [R_l(k-1)+R_l(k+1)].

In this bulk, Growth and reflection give each adjacent ratio of
A_m and B_m between 1/3 and 3, hence R(k+-1)<=9R(k).
The contraction quoted in section 5 is <=3/4 at both endpoints.
For j<4 use block monotonicity to start the contraction at j=4.
With rho=3/4, this gives

    R_l(k+-1) <= 9 R(k) rho^(l-5).

Here negative exponents for l<=5 are harmless. Taking square roots
and summing the geometric series (sqrt(rho)<7/8) proves, with a
deliberately conservative constant,

    C_mask <= 20000 sqrt(gamma R(k)/m),
    C_mask/(R(k) sqrt(gamma)) <= 20000/sqrt(m R(k)) -> 0.

The first inequality remains valid for gamma=0, giving C_mask=0.
This is a relative-curvature estimate for the sum of ALL actual
outer masks, not a truncation error unrelated to gamma, nor a
test of a finite number of coefficients.

The exact mixed-slope inequality of #105, in this notation, is

    2(R(k)-R(k-1))(R(k+1)-R(k)) <= R(k)^2 gamma.

The stronger sufficient two-step criterion is
(R(k+1)-R(k-1))^2<=2 R(k)^2 gamma. The two-step difference decomposes
exactly into a signed stay (outer-mask) contribution of absolute
value <=C_mask and a signed advance contribution

    sum_l E_advance[H_l(t)(L_l(U_-+1)-L_l(U_-))].

Thus the entire mask part is asymptotically negligible on the actual
linear bulk relative to the required mixed-slope budget. The lower
prefix variation on advances, rather than the outer mask or
uncontrolled distant-block weights, is now the essential remaining
mixed-slope obstacle in this region. This does NOT estimate that
advance term, does not close the full mixed slope or reverse
variation, and does not cover every remaining index below m+1.
The bound is asymptotic with a large constant; it is not claimed
to make a practical finite cutoff.

## 7. Exact independent checks

The following reproducer checks the source mass and Growth bounds
through m=256; at m=8,12,16,24,32,48,64 it also checks a sample of
linear-bulk k's, all marked-pair counts, and the posterior stay
masses. The charge calculation rounds each nonnegative rational
term UP to a grid of 2^-90; the comparisons allow at most one grid
unit per lower index, so are rigorous finite diagnostics.

~~~python
from math import comb
from fractions import Fraction as Fr
def conv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:c[i+j]+=x*y
    return c
def binom(r):return [comb(r,j) for j in range(r+1)]
def dil(a):
    b=[0]*(2*len(a)-1);b[::2]=a;return b
def geom(l):return dil([1]*l)
def add(a,b):
    assert len(a)==len(b)
    return [x+y for x,y in zip(a,b)]
def get(v,j):return v[j] if 0<=j<len(v) else 0
Y=[1,0,1]
assert all(3*a>=b for a,b in zip(conv(Y,binom(2)),binom(4)))
assert min(7*(a+b)-5*c for a,b,c in zip(conv(Y,binom(30)),
    conv(conv(Y,Y),binom(28)),binom(32)))==9
P=[[1]];F=[[[1]]];s=[None,None]
counts=[0]*8;maxrel=Fr(0)
for m in range(1,257):
    q=P[m//2];b=conv(binom(2*m),dil(q))
    a=conv(P[-1],geom(2*(m&-m)));p=add(a,b);P.append(p)
    if m<=64:
        F.append([conv(f,geom(2*(m&-m))) for f in F[-1]]+[b])
        assert [sum(xs) for xs in zip(*F[-1])]==p
    if m>=2:
        assert min(a)>0
        ss=max(Fr(y,x) for x,y in zip(a,p));s.append(ss)
        if m==2:assert ss<=9
        elif m%2:assert ss<=4
        else:assert ss<=1+(Fr(7,5) if m>=16 else 3)*s[m//2]
        assert ss+Fr(5,2)<=90*Fr(7,5)**(m.bit_length()-1)
        counts[0]+=len(p)
    if m>=3:
        assert all((k+1)*a[k+1]<=(2*m+k)*a[k] for k in range(len(a)-1))
        counts[1]+=len(a)-1
        assert all((k+1)*p[k+1]<=(2*m+k)*p[k] for k in range(len(p)-1))
        counts[2]+=len(p)-1
    if m not in (8,12,16,24,32,48,64):continue
    r=2*m;h=m//2;bs=binom(r);H=conv(binom(r-1),dil(q))
    masks=[conv(binom(r-2*l),dil(binom(l))) for l in range(1,m+1)]
    prefix=[];cur=[0]*len(q)
    for f in F[h]:cur=add(cur,f);prefix.append(cur)
    ks=sorted(set(range(m+1,len(b)//2,7))|{m+1,len(b)//2-1})
    for k in ks:
        if not (m+1<=k<len(b)//2):continue
        bm,bb,bp=b[k-1:k+2];delta=bb*bb-bm*bp
        assert delta>=0
        gamma=Fr(delta,bm*bp)
        pm,pc,pp=Fr(H[k-2],bm),Fr(H[k-1],bb),Fr(H[k],bp)
        assert pm<=pc<=pp and pp-pm<=gamma;counts[3]+=1
        stays=[];cm=cp=0
        for u,z in enumerate(q):
            t=k-1-2*u;wm=z*get(bs,t);wp=z*get(bs,t+2)
            cp+=wp;stay=cp*bm-cm*bp
            assert 0<=stay<=wm*bp and stay<=wp*bm
            stays.append((u,t,z,stay));cm+=wm
        assert cm==bm and cp==bp
        total=0;scale=1<<90
        for l,mask in enumerate(masks,1):
            v=prefix[(m-l)//2];n=0
            for u,t,z,stay in stays:
                if not stay:continue
                x=bs[t];y=bs[t+2]
                num=stay*v[u]*abs(mask[t+2]*x-mask[t]*y)*scale
                den=bm*bp*z*x*y
                n+=(num+den-1)//den
            c=Fr(n,scale)
            rl=Fr(F[m][m-l][k-1],bm)+Fr(F[m][m-l][k+1],bp)
            assert c<=2*l*gamma+Fr(len(q),scale);counts[4]+=1
            assert m*c<=64*l*rl+Fr(m*len(q),scale);counts[5]+=1
            total+=n
        R=Fr(a[k],bb);C=Fr(total,scale)
        assert m*C*C<=20000**2*gamma*R;counts[6]+=1
        if gamma*R>0:maxrel=max(maxrel,m*C*C/(gamma*R))
        counts[7]+=len(q)
print(counts,float(maxrel))
assert counts==[463869,463606,463606,148,6544,6544,148,35068]
~~~

Executed output:
[463869, 463606, 463606, 148, 6544, 6544, 148, 35068]
max sampled m*C_mask^2/(gamma*R) <= 0.559077879107002.
The latter uses upward rounding. These diagnostics do not replace
sections 1--6. The sample m<256 is a check of the inequalities,
not part of the uniform proof of (2).

## 8. Verification/handoff

Lean candidates:
- BBFM7ShortMaskLC.lean: shortened_identity, short_refinement_lc.
- BBFM7MaskCurvatureBudget.lean: bit_span_budget,
  bit_posterior_mono, combine_charges, mass_ratio_recurrence,
  two_step_pays_mixed.

The actual posterior summation, unconditional source mass comparison,
prefix Growth extension and all-mask bulk estimate are proved
mathematically in this note; they are NOT yet Lean theorems.
The scalar/mask Lean modules must be checked with
python3 scripts/check_research.py --base origin/main.
No Lean, Lake, elan or gh is installed in the research container;
direct git transport fails DNS. GitHub connector equivalents are used
for branch/commit/board operations. Do not claim kernel success until
the pinned Research CI passes. The remaining lower-prefix advance
charge and reverse variation need new arguments; leave #35 and #1 open.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3247 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
