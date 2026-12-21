"""Finite checker for prime-dependent shifts in the Erdos-Straus identity.

For each prime p == 1 (mod 24), try q < p with q == 3 (mod 4), set
K = (p + q) // 4, and test the exact divisor criterion at x = K.
This is a finite experiment. It does not prove that a suitable q exists for
every p.
"""
from __future__ import annotations

import argparse
import time

import sympy as sp

from counterexample_search import solution_for_x


def first_shift(p: int, q_bound: int):
    for q in sp.primerange(3, min(q_bound, p - 1) + 1):
        if q % 4 != 3 or (p + q) % 4:
            continue
        k = (p + q) // 4
        solution = solution_for_x(p, k)
        if solution is not None:
            return q, k, solution
    return None


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--bound", type=int, default=1_000_000)
    parser.add_argument("--q-bound", type=int, default=107)
    args = parser.parse_args()

    start = time.time()
    checked = 0
    misses: list[int] = []
    witnesses = []
    for p in sp.primerange(2, args.bound + 1):
        if p % 24 != 1:
            continue
        checked += 1
        witness = first_shift(p, args.q_bound)
        if witness is None:
            misses.append(p)
        elif p in (3830401, 8803369, 5101441):
            witnesses.append((p, witness))

    print(f"bound={args.bound}")
    print(f"q_bound={args.q_bound}")
    print(f"checked_primes={checked}")
    print(f"misses={misses}")
    print(f"selected_witnesses={witnesses}")
    print(f"elapsed_seconds={time.time() - start:.3f}")


if __name__ == "__main__":
    main()
