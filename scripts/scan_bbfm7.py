#!/usr/bin/env python3
"""Exact integer screening using BinaryResearch.numB_even_recurrence."""

from argparse import ArgumentParser
from math import comb


def numerators(limit):
    # Odd n shares the numerator at n - 1. Index by half the even parameter.
    rows = [[1]]
    for m in range(1, limit // 2 + 1):
        n = 2 * m
        jump_length = 2 * (m & -m)
        previous = rows[-1]
        half = rows[m // 2]
        binomial = [comb(n, j) for j in range(n + 1)]
        row = [0] * max(len(previous) + 2 * (jump_length - 1), 2 * len(half) - 1 + n)
        for i, coefficient in enumerate(previous):
            for j in range(jump_length):
                row[i + 2 * j] += coefficient
        for i, coefficient in enumerate(half):
            for j, weight in enumerate(binomial):
                row[2 * i + j] += coefficient * weight
        rows.append(row)
        yield n, row


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, nargs="?", default=128)
    limit = parser.parse_args().limit
    if limit < 6:
        parser.error("limit must be at least 6")
    tested = 0
    for n, row in numerators(limit):
        if n < 6:
            continue
        for k in range(1, len(row) - 1):
            left, middle, right = row[k - 1:k + 2]
            tested += 1
            if left * right > middle ** 2:
                print(f"Candidate counterexample: n={n}, k={k}, coefficients={(left, middle, right)}")
                return 1
    print(f"No counterexample through n={limit}; {tested} interior inequalities at even n.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
