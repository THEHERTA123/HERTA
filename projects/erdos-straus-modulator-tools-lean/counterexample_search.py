"""Exact finite counterexample search for the Erdos-Straus conjecture.

The search is a reproducible finite check. It does not claim a proof of the
conjecture. For each prime p == 1 (mod 24), it sorts a hypothetical solution
so x is the smallest denominator, then uses the exact divisor criterion for
4/p = 1/x + 1/y + 1/z.
"""
from __future__ import annotations

import argparse
import math
import time
from typing import Optional

import sympy as sp


def divisors_of_square(b: int) -> list[int]:
    factors = sp.factorint(b)
    divisors = [1]
    for prime, exponent in factors.items():
        divisors = [d * prime**k for d in divisors for k in range(2 * exponent + 1)]
    return divisors


def solution_for_x(p: int, x: int) -> Optional[tuple[int, int, int]]:
    d = 4 * x - p
    M = p * x
    g = math.gcd(d, M)
    a = d // g
    b = M // g
    for D in divisors_of_square(b):
        if (D + b) % a:
            continue
        y = (b + D) // a
        complementary = (b * b) // D
        if (b + complementary) % a:
            continue
        z = (b + complementary) // a
        if y > 0 and z > 0 and 4 * x * y * z == p * (y * z + x * z + x * y):
            return x, y, z
    return None


def lane_witness(p: int, a: int, u: int) -> Optional[tuple[int, int, int, int, int]]:
    N = a * p + u
    for s in sp.divisors(N):
        if (s + 1) % (4 * a * u) == 0:
            return a, u, s, N // s, (s + 1) // (4 * a * u)
    return None


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--bound", type=int, default=1_000_000)
    args = parser.parse_args()

    start = time.time()
    checked = 0
    tested_x = 0
    misses: list[int] = []
    worst = (0, 0, None)

    for p in sp.primerange(2, args.bound + 1):
        if p % 24 != 1:
            continue
        checked += 1
        solution = None
        local_x = 0
        # After sorting denominators, x is the smallest one. Thus p/4 <= x <= 3p/4.
        for x in range((p + 3) // 4, (3 * p) // 4 + 1):
            local_x += 1
            tested_x += 1
            solution = solution_for_x(p, x)
            if solution is not None:
                break
        if local_x > worst[0]:
            worst = local_x, p, solution
        if solution is None:
            misses.append(p)

    print(f"bound={args.bound}")
    print(f"checked_primes={checked}")
    print(f"tested_x={tested_x}")
    print(f"worst={worst}")
    print(f"misses={misses}")
    print(f"elapsed_seconds={time.time() - start:.3f}")
    print(f"p=601 lane(1,2)={lane_witness(601, 1, 2)}")
    print(f"p=601 lane(2,1)={lane_witness(601, 2, 1)}")
    print(f"p=601 alternate_lane={lane_witness(601, 3, 1)}")


if __name__ == "__main__":
    main()
