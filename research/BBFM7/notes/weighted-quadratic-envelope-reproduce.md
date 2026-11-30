# Reproduction and rounding audit

Run on a 64-bit GMP platform (GCC, C++17, no NDEBUG):

    sed -n '/^```cpp$/,/^```$/{/^```/d;p}' research/BBFM7/notes/weighted-quadratic-envelope-certificate.md > /tmp/weighted-quadratic-envelope-certificate.cpp
    g++ -DNN=256 -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=undefined /tmp/weighted-quadratic-envelope-certificate.cpp -o /tmp/qmask-cert -lgmpxx -lgmp
    /tmp/qmask-cert 256 262 8 13

The local run with these flags completed without UBSan diagnostics. The earlier optimized runs were split at M=258 and gave the same results. Integer scale for slack is 10^6. The source uses floating point only to propose rational tilts and scores and integer envelope slopes (and to reject unpromising proposals); all acceptance inequalities are computed with integer and rational arithmetic.

    M=256 N=256 range=1024..1671 bands=13 tests=15 controls=924066 slack=4201330 exp=-333 minw=7 maxTau=60
    M=257 N=256 range=1028..1677 bands=13 tests=15 controls=918684 slack=4016839 exp=-337 minw=9 maxTau=61
    M=258 N=256 range=1032..1684 bands=13 tests=15 controls=914316 slack=4413272 exp=-342 minw=12 maxTau=62
    M=259 N=256 range=1036..1690 bands=13 tests=15 controls=908310 slack=4785397 exp=-345 minw=14 maxTau=63
    M=260 N=256 range=1040..1697 bands=13 tests=15 controls=905814 slack=4895494 exp=-350 minw=17 maxTau=63
    M=261 N=256 range=1044..1703 bands=13 tests=15 controls=899808 slack=4379781 exp=-353 minw=19 maxTau=64
    M=262 N=256 range=1048..1710 bands=13 tests=15 controls=894738 slack=5145262 exp=-358 minw=22 maxTau=65
    TOTAL 256..262 bands=91 tests=105 controls=6365736 slack=4016839 exp=-358 minw=7 maxTau=65

## Fixed-point rounding

The normalized nonnegative prefix recurrence uses the exact total masses, J_m=2 lowbit(m), and downward-rounded arrays in units S^-1, S=2^1536. The jump sum is exact integer sliding convolution, the binomial mask is rounded down in units S^-1, and the packed product is exact (49 64-bit limbs per digit, wider than 2*1536+ceil(log2(20461))). For m<=1023 the degree is <=20460. Each recurrence step introduces L1 deficit at most (J_m+2m+1+3(degree+1)+1)/S<2^18/S; incoming deficits are averaged with true recurrence weights summing to one. The extra 32 normalized cap jumps cost at most 32(degree+1)/S. Thus the total L1 deficit of a prefix array is <2^30/S.

The custom normalized mantissa uses 63 bits (integer in [2^62,2^63)); conversion and normalization truncate, with relative loss <2^-62 per normalization. Computing y^i and multiplying the prefix probability incurs loss at most (degree+3)*2^-62. The maximum tilted-weight exponent maxh satisfies the runtime assertion maxh>=-1536+150, so the recurrence deficit relative to the total tilted mass is <2^-120. The second scaling step uses integer units 2^(maxh-60); its total scaled mass W is at least 2^60, and the relative loss is <=(degree+1)*2^-60. After normalization the L1 error is at most twice the combined relative loss. Including final downward rounding to Q=2^56 units gives coordinate error <2^-43. The program uses QE=2^13 units of Q as its rigorous coordinate radius.

For differences, each signed update q_i-floor(y q_(i-1)) has error radius at most twice the previous radius plus one. GCC arithmetic right shift is used for the signed fixed-point division by 65536. Zero extension is included on both sides by growing the array at every difference. D_h is the integer ceiling of the scaled sup norm plus its radius.

For Bernstein controls use d=-3,...,2 and degree-five index i=0,...,5. Value coefficients before division by 120 are

    A_(d,i)=sum_(v=0)^(d+3) (-1)^v choose(6,v)
                         (d+3-v)^(5-i) (d+4-v)^i.

This is exactly the Bernstein expansion of the positive-part polynomial on the cell. The first- and second-derivative controls are ordinary Bernstein differences of degrees four and three, elevated to degree five. The integer divisibility required in the second elevation is asserted. The tilted weight q_j*y^d has coordinate error <=5*QE+1 units because y>=3/5 and |negative d|<=3. The ERR array uses the absolute sum of control weights and the correct N, N^2, N^3 derivative scales, rounded upward. The final intervals are outward-rounded to 10^-6. All upper controls for T use the lower derivative endpoint when sigma>=0, and the upper value and second-derivative endpoints.

The active interval includes every cell influenced by any stored q_j>2^-38 across caps 0..12. The complement uses absolute control weights and q_j<=2^-38+2^-43, including zero extension. For each cell subtract the downward-rounded A times its minimum squared distance to xstar. Outside the active interval use the same operation with the distance to its complement. Thus all real cells are covered. The factor gamma is rounded down, J and cap probabilities up. All positive payments and negative-slack comparisons are rounded in the conservative direction.

## Independent scalar arithmetic checks

The following Python Fraction checks also passed:

    from fractions import Fraction as F
    a=F(51,100)
    assert F(1415,1000)**2>=1/a and F(715,1000)**2>=a
    assert F(1415,1000)*F(1715,1000)**3<8
    first=8*1024**3*a**65
    assert 8*a**64<F(1,2) and 2*first<F(1,10**8)
    assert 16*a**65<F(1,10**9) and 512*2*first<F(1,1000)
    assert F(5,3)**7<36
    assert 144+2*128*F(72,512)+(128**2+1)*F(36,512**2)<512
    assert (128**2+1)**2<=2*(2**17)**2

These checks and the certificate are external evidence, not a kernel proof. The supplied source was replayed locally with UBSan, but the complete mathematics and the program's correctness still require independent review and formalization. The pinned repository Lean check could not be executed locally.
