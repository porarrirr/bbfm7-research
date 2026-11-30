#!/usr/bin/env python3
"""Exact integer/rational scan evidence for the two terminal BBFM7 obstructions.
This is research evidence only; it is not part of the Lean proof."""
from math import comb
from fractions import Fraction
import sys,time

def mul_sparse_even(a,L):
    # sum_{r=0}^{L-1} x^(2r) a
    out=[0]*(len(a)+2*(L-1))
    for r in range(L):
        sh=2*r
        for i,v in enumerate(a): out[i+sh]+=v
    return out

def mul_binom_comp(a,r):
    # (1+x)^r * a(x^2)
    b=[]
    for i,v in enumerate(a):
        if v: b.append((2*i,v))
    out=[0]*(2*(len(a)-1)+r+1 if a else r+1)
    # sparse direct convolution
    for sh,v in b:
        for j in range(r+1):
            out[sh+j]+=v*comb(r,j)
    return out

def trim(a):
    while len(a)>1 and a[-1]==0:a.pop()
    return a

def numbs(N):
    arr=[None]*(N+1); arr[0]=[1]
    for n in range(1,N+1):
        if n%2:
            arr[n]=arr[n-1]
        else:
            m=n//2-1
            prev=arr[2*m]
            half=arr[m+1]
            L=2*((m+1)&-(m+1))
            a=mul_sparse_even(prev,L)
            b=mul_binom_comp(half,2*m+2)
            zlen=max(len(a),len(b))
            a += [0]*(zlen-len(a)); b += [0]*(zlen-len(b))
            arr[n]=trim([x+y for x,y in zip(a,b)])
            print('n',n,'deg',len(arr[n])-1,file=sys.stderr)
    return arr

def center(n):
    return sum((1<<j)*(n//(1<<(j+1))) for j in range(n.bit_length()+1))

def residual(P,c):
    a=sum((-1)**k*v for k,v in enumerate(P))
    Q=P[:]
    sign=(-1)**c
    if c<len(Q): Q[c]-=sign*a
    # divide by x+1 low-to-high
    out=[]
    rem=0
    for x in Q[:-1]:
        q=x-rem
        out.append(q)
        rem=q
    # exactness optional
    # print('lastcheck',Q[-1]-rem)
    return trim(out)

def scan(arr,n,p):
    P=residual(arr[n],center(n))
    # gap env e_k based on r_k,r_{k+1}; for zero-pad, use all lower half nonnegative quotient support
    r=[Fraction(x) for x in P]
    def env(k):
        x=r[k] if k<len(r) else Fraction(0)
        y=r[k+1] if k+1<len(r) else Fraction(0)
        if x+y==0:return Fraction(0)
        return x*y/(x+y)+x*y*(x-y)**2/((p-2)*(x+y)**3)
    g=[]
    for k in range(len(r)+1):
        e=env(k); eb=env(k-1) if k else Fraction(0)
        g.append((r[k] if k<len(r) else Fraction(0))-e-eb)
    def val(f,k):
        return f[k] if 0<=k<len(f) else Fraction(0)
    def diff(f,k):return val(f,k)-val(f,k-1)
    maxrat=Fraction(0); worst=None; fail=0; tested=0; posbud=0
    D=len(P)-1
    for k in range(D//2+1):
        v=Fraction(0)
        # second differences j=0..k, zero padded carefully
        for j in range(k+1):
            v += abs(val(g,j)-2*val(g,j-1)+val(g,j-2))
        bud=2*g[k]+diff(g,k)
        tested+=1
        if bud>0:
            posbud+=1
            rat=v/bud
            if rat>maxrat:maxrat=rat;worst=k
        if not v<=bud:
            fail+=1
    return tested,fail,posbud,maxrat,worst,len(P)-1


def corrected(P,c):
    a=sum((-1)**k*v for k,v in enumerate(P))
    Q=P[:]
    if c<len(Q):Q[c]-=(-1)**c*a
    return Q

def scan_corr(arr,r,p):
    n=2*r; c=center(n); P=corrected(arr[n],c); D=len(P)-1
    rr=[Fraction(x) for x in P]
    def env(k):
        x=rr[k] if k<len(rr) else Fraction(0); y=rr[k+1] if k+1<len(rr) else Fraction(0)
        return Fraction(0) if x+y==0 else x*y/(x+y)+x*y*(x-y)**2/((p-2)*(x+y)**3)
    g=[]
    for k in range(len(rr)+1):
        g.append((rr[k] if k<len(rr) else Fraction(0))-env(k)-(env(k-1) if k else Fraction(0)))
    def val(k):return g[k] if 0<=k<len(g) else Fraction(0)
    maxrat=Fraction(0); worst=None; fail=[]; tested=0; negbud=[]
    # lower half condition in theorem: 2k ≤ degree of residual = D-1 = 2c-1, so k<c
    for k in range(c):
        v=sum(abs(val(j)-2*val(j-1)+val(j-2)) for j in range(k+1))
        bud=2*val(k)+val(k)-val(k-1)
        tested+=1
        if bud<=0:negbud.append(k)
        rat=v/bud if bud>0 else Fraction(999999)
        if rat>maxrat:maxrat,worst=rat,k
        if not v<=bud:fail.append(k)
    return dict(n=n,r=r,p=p,c=c,D=D,tested=tested,fail=fail,negbud=negbud,max=float(maxrat),worst=worst)


def conv_sparse_jump(a,L):
 return mul_sparse_even(a,L)
def smoothing(a,r):
 return mul_binom_comp(a,r)
def coeff(P,k):return P[k] if 0<=k<len(P) else 0

def scanm(arr,m):
 A=conv_sparse_jump(arr[2*(m-1)],2*((m)&-(m))) # jumpLength(m-1)=2*v2(m)
 B=smoothing(arr[m],2*m)
 c=center(2*m)
 rows=[]; fail=[]; maxrat=0.0; worst=None; signs={}
 for k in range(1,c+1):
  a0,a1,a2=coeff(A,k-1),coeff(A,k),coeff(A,k+1)
  b0,b1,b2=coeff(B,k-1),coeff(B,k),coeff(B,k+1)
  x=a0*b1-b0*a1
  y=b2*a1-a2*b1
  lhs=2*x*y
  rhs=a1*a1*(b1*b1-b0*b2)
  rows.append((k,x,y,lhs,rhs))
  if lhs>rhs:fail.append(k)
  if rhs:
   rat=lhs/rhs
   if rat>maxrat:maxrat,worst=rat,k
  signs[k]=(x>0)-(x<0),(y>0)-(y<0)
 return dict(m=m,maxrat=maxrat,worst=worst,fail=fail,rows=rows,A=A,B=B)


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 160
    arr = numbs(N)
    print("corrected-source variation, p=4r+2")
    for r in range(10, N // 2 + 1):
        print(scan_corr(arr, r, 4 * r + 2))
    print("slope proximity")
    for m in range(10, N // 2 + 1):
        z = scanm(arr, m)
        print(m, "max", z["maxrat"], "at", z["worst"], "fail", len(z["fail"]), "center", center(2*m))
