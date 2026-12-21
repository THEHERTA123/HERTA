"""Stress test for a bounded (a,u) modulator search."""
from __future__ import annotations

import argparse
import sympy as sp


def find_lane(p: int, J: int):
    for a in range(1, J + 1):
        for u in range(1, J + 1):
            N = a * p + u
            for s in sp.divisors(N):
                if (s + 1) % (4 * a * u) == 0:
                    return a, u, s, N // s, (s + 1) // (4 * a * u)
    return None


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--bound", type=int, default=10_000_000)
    parser.add_argument("--J", type=int, default=8)
    args = parser.parse_args()
    checked = 0
    misses = []
    for p in sp.primerange(2, args.bound + 1):
        if p % 24 != 1:
            continue
        checked += 1
        if find_lane(p, args.J) is None:
            misses.append(p)
    print(f"bound={args.bound}")
    print(f"J={args.J}")
    print(f"checked={checked}")
    print(f"misses_count={len(misses)}")
    print(f"misses_first={misses[:20]}")
    for p in misses[:20]:
        print(f"witness_for_{p}={find_lane(p, 50)}")


if __name__ == "__main__":
    main()
