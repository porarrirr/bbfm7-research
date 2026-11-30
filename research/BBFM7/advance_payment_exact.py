"""Exact recurrence checks for advance-curvature-payment.md.

Run with Python 3, no third-party dependencies. Packed integer
convolution uses a base greater than the sum of all output coefficients.
The final relative energy comparisons are certified by rounding each
summand upwards on a common integer grid.
"""
from math import comb
from fractions import Fraction as F


def rows(N):
    P = [[1]]
    for m in range(1, N+1):
        L = 2*(m & -m)
        a, q, n = P[-1], P[m//2], 2*m
        w = ((sum(a)*L + (sum(q) << n)).bit_length()+7)//8

        def pack(xs, stride=1):
            return int.from_bytes(b"".join(
                x.to_bytes(w, "little")+b"\0"*(w*(stride-1))
                for x in xs), "little")

        def unpack(z, d):
            v = z.to_bytes(d*w, "little")
            return [int.from_bytes(v[i:i+w], "little")
                    for i in range(0, len(v), w)]

        d = n+2*(len(q)-1)+1
        aa = pack(a)
        for j in range(L.bit_length()-1):
            aa += aa << (16*w*(1 << j))
        bb = pow(1+(1 << (8*w)), n)*pack(q, 2)
        A, B = unpack(aa, d), unpack(bb, d)
        P.append([a+b for a,b in zip(A,B)])
        yield m, A, B, P[-1]


def check():
    P = [[1]]
    counts = [0]*5
    maxr = maxcurv = maxM = maxR = F(0)
    for m,A,B,Q in rows(128):
        P.append(Q)
        n = 2*m
        d = len(Q)-1
        if m >= 50:
            for u in range(d):
                a,b = A[u],B[u]
                ap,bp = A[u+1],B[u+1]
                assert min(a,b,ap,bp)>0
                assert ap*b<=9*bp*a and bp*a<=9*ap*b
                w=ap*Q[u]-a*Q[u+1]
                for i in [u,u+1]:
                    gap=Q[i]**2-(Q[i-1] if i else 0)*(Q[i+1] if i<d else 0)
                    assert gap>=0
                    assert w*w*Q[i]**4<=486*A[i]*B[i]*gap*Q[u]**2*Q[u+1]**2
                    counts[0]+=1
                counts[1]+=1
        if m not in [50,64,65,100,127,128]:
            continue
        q=P[m//2]
        D=len(q)-1
        N=n-1
        bs=[comb(N,t) for t in range(n)]

        def b(t):
            return bs[t] if 0<=t<N+1 else 0

        H=[]
        z=0
        for v in B[:-1]:
            z=v-z
            H.append(z)
        assert all(z>0 for z in H) and H[-1]==B[-1]
        assert all(H[k]**2>=H[k-1]*H[k+1] for k in range(1,len(H)-1))
        rr=[F(q[u+1],q[u]) for u in range(D)]+[F(0)]
        ss=[F(0)]+[F(q[u-1],q[u]) for u in range(1,D+1)]
        kap=[F(1)]+[F(q[u]**2-q[u-1]*q[u+1],q[u]**2)
                    for u in range(1,D)]+[F(1)]
        eta=[min(rr[u]-rr[u+1],ss[u+1]-ss[u]) for u in range(D)]
        assert min(eta)>=0
        for k in range(m+1,len(B)//2+1,3):
            a,bb,c,dd=H[k-2:k+2]
            X=bb*c-a*dd
            gap=B[k]**2-B[k-1]*B[k+1]
            assert 0<=X<=gap and a<=bb<=c and c<=3*bb and dd<=3*c
            v=[0]*4
            scale=1<<100
            el=er=em=ek=0
            for u in range(D):
                for i in range(4):
                    v[i]+=q[u]*b(k-2+i-2*u)
                L=v[0]*bb-v[1]*a
                M=v[1]*c-v[2]*bb
                R=v[2]*dd-v[3]*c
                assert min(L,M,R)>=0 and M<=5*(L+R)
                counts[2]+=1
                if 4*u<m:
                    assert R<=4320*L
                    counts[3]+=1
                E=(v[0]+v[1])*B[k+1]-(v[2]+v[3])*B[k-1]
                assert E>=0

                def ceilfr(x):
                    return -(-x.numerator//x.denominator)

                el+=ceilfr(L*eta[u]*scale)
                er+=ceilfr(R*eta[u]*scale)
                em+=ceilfr(E*eta[u]*scale)
                ek+=ceilfr(E*min(kap[u],kap[u+1])*scale)
                if L+R:
                    maxM=max(maxM,F(M,L+R))
                if 4*u<m and L:
                    maxR=max(maxR,F(R,L))
            # The first two diagnostics account for rounding errors.
            assert el<=X*scale+D and er<=X*scale+D
            # Strict final upper-bound certificates, no tolerance.
            assert em<=100*gap*scale
            assert ek<=2**21*gap*scale
            if gap:
                maxr=max(maxr,F(em,gap*scale))
                maxcurv=max(maxcurv,F(ek,gap*scale))
            counts[4]+=1
        print("m",m,"checks",counts,flush=True)
    print("counts",counts,"maxeta",float(maxr),"maxcurv",float(maxcurv),
          "M",float(maxM),"R",float(maxR))


if __name__=="__main__":
    check()
