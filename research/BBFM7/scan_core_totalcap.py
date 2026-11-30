#!/usr/bin/env python3
"""Exact scan evidence for the positive-core recurrence.

This is research evidence only, not a proof.  It checks the five-coefficient
TotalCap used by Swarm.BBFM7.OneSidedRatio.lc_add_of_totalCap for the positive
core recurrence through a configurable maximum parameter.
"""

from math import comb


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return out


def add(a, b):
    out = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        out[i] += x
    for i, x in enumerate(b):
        out[i] += x
    return out


def dilate(a):
    out = [0] * (2 * len(a) - 1)
    out[::2] = a
    return out


def coeff(a, i):
    return a[i] if 0 <= i < len(a) else 0


def scan(limit=100):
    # P[m] is numB(2m); V[m] is core m in the indexing of the Lean module.
    P = [[1]]
    V = [[0]]
    transitions = []
    for m in range(1, limit + 1):
        n = 2 * m
        # jump(m-1), expressed as a dilated ordinary uniform polynomial of
        # length 2*(m&-m); the exponent sequence is dense after dilation.
        jump = dilate([1] * (2 * (m & -m)))
        q = m // 2
        num_m = P[q] if m % 2 == 0 else mul([1, 1], P[q])
        half = dilate(num_m)

        def block(r):
            return mul([comb(r, k) for k in range(r + 1)], half)

        transitions.append((m, mul(jump, V[-1]), block(n - 2)))
        P.append(add(mul(P[-1], jump), block(n)))
        V.append(add(mul(V[-1], jump), block(n - 2)))

    violations = []
    worst = []
    for m, A, B in transitions:
        if m < 3:
            continue
        deg = max(i for i, x in enumerate(V[m]) if x)
        center = deg // 2
        mworst = (0, None)
        for k in range(1, center + 1):
            a, b, _ = (coeff(A, k - 1), coeff(A, k), coeff(A, k + 1))
            d, e, f = (coeff(B, k - 1), coeff(B, k), coeff(B, k + 1))
            if a == 0 or b + e == 0:
                continue
            lhs = (a + d) * (b * b + a * f)
            rhs = a * (b + e) ** 2
            if lhs > rhs:
                violations.append((m, k, lhs - rhs))
            if rhs and lhs / rhs > mworst[0]:
                mworst = (lhs / rhs, k)
        worst.append((m,) + mworst)
    return violations, worst


if __name__ == "__main__":
    violations, worst = scan()
    print("positive-core TotalCap lower-half violations through m=100:")
    print(violations)
    print("worst ratios lhs/rhs at selected m:")
    for row in worst:
        if row[0] in (3, 4, 5, 10, 20, 50, 64, 100):
            print(row)
