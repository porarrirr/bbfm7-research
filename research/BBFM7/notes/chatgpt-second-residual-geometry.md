# Second residual: a conditional proof of the geometric induction term

Root #1; task #40; related #27 and PR #30. Write n=2m>=98, c=center(n),
q=jumpLength(m), A=amplitude(n+2), and R=residual(n).
Because R is reflected in odd degree 2c-1, it vanishes at -1. Thus
R=(1+X)S with the exact second residual S=R/(1+X), reflected in even
degree 2c-2, and S(0)=b(n)>0.

The exact geometric residual F=jump(m)R+signedCorrection(m) is

    F=U+E, U=uniform(2q)S, E=signedCorrection(m).

Suppose S has symmetric unimodal shape and PC(n-1). The existing
uniform closure gives PC(n) of U. The condition PC(n-1) on S is an
additional unproved invariant, not a consequence claimed from R-PC.
The following argument proves PC(n) of F under these assumptions.

## Quantitative slopes

For a,b,c>=0, b>0, c>=b, and PC(p), the defect can be written
p*b*(b-a) - (b+(p-1)*a)*(c-b). Hence c-b<=p*(b-a).
For any integer z in [c-(n+2),c-2], unimodality makes the next slope
of S nonnegative, and the known R slope estimate gives

    H=3^n+2*2^n <= R[z+1]-R[z]
       = ΔS(z+1)+ΔS(z) <= n*ΔS(z).

For n>=98, 16*n*2^n<=3^n, while A<=2^(n+2).
Thus ΔS(z)>=4A throughout this window.

## Central correction

For c<=k<=center(n+2)-1=c+q-2,

    curvature(U,k)=ΔS(k-2q+1)-ΔS(k+1)
                  =ΔS(k-2q+1)+ΔS(2c-2-k).

The first term is nonnegative by unimodality (including zero extension).
The second term lies in the preceding strong slope window, since
q<=n+2 and k>=c. Therefore curvature(U,k)>=4A. The correction
coefficients have absolute value <=A, so curvature(F,k)>=0.
Every coefficient of U between c-2 and c+q-1 includes S[c-2]>=4A
in its moving sum, giving nonnegative F throughout the relevant triples.
Nonnegative discrete concavity implies PC(n).

The boundary k=c-1 has two cases. For even m, q=2, so the first
term ΔS(c-4)>=4A and the reflected second term is nonnegative.
For odd m, only the right coefficient of the triple is affected,
and its change is -amplitude(n) because correction(m)[0]=1 and
(-1)^c=(-1)^m. Decreasing the right coefficient of a nonnegative
PC triple preserves PC. All k<c-1 are unchanged from U.
Reflection of F=R_new-smoothing extends the lower-half proof to all
integer indices. This discharges the geometric condition in ResidualStep
conditional on the stronger second-residual invariant; the mixed
condition and induction for S still remain.

## Exact screening

Using the repository recurrence with carry-free integer multiplication,
I computed S for every even n from 20 through 400. For each lower-half
index including zero, checked S[k]>0, monotonicity where applicable, and
the PC(n-3) inequality (stronger than the required PC(n-1)).
138239 triples, no failures. The last failures before this range were at
n=18 (LC/PC); the last shape failure was n=16. For n=100..400, checked
1382 central geometric triples (from old center-1 to new residual
lower center), all concave and PC; the corresponding 1382 core
curvatures were all >=4A. An extra 2764 second-residual differences
over the wider range [c-2q,c-1] met the lower bound 2A. These are finite
exact computations, not formal certificates.

Reproduce with the recurrence in scripts/scan_bbfm7.py; for a symmetric
source list subtract (-1)^c times its alternating sum at the center,
then divide twice by 1+X with the recursion t_i=a_i-t_(i-1), t_-1=0.
Both divisions have zero final remainder.

The Lean module attempts the exact factorization, slope transport,
central bound and full geometric PC implication. No local Lean toolchain;
baseline protected modules fail CI (#17). This is an unverified candidate,
not a proof of the original conjecture. Next: verify this module and
establish the second-residual invariant or seek a direct weaker one.
