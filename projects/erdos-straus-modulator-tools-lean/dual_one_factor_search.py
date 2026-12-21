"""Add the K^2-factor branch to the union of one-factor searches."""
from __future__ import annotations
import argparse
import time
import sympy as sp


def first_union(p: int, q_bound: int):
    for q in range(3, min(q_bound, p - 1) + 1, 4):
        K = (p + q) // 4
        N = p * K
        for d in sp.divisors(K):
            if (K + d) % q == 0:
                return q, 'general-p', K, d, K // d, (K + d) // q
            if (d + 1) % q == 0:
                return q, 'untwisted', K, d, K // d, (d + 1) // q
            if (p + d) % q == 0:
                return q, 'twisted', K, d, K // d, (p + d) // q
        for d in sp.divisors(K * K):
            if (N + d) % q != 0:
                continue
            E = N * N // d
            if (N + E) % q == 0:
                return q, 'K2', K, d, E, (N + d) // q, (N + E) // q
    return None


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--bound', type=int, default=1_000_000)
    parser.add_argument('--q-bound', type=int, default=107)
    args = parser.parse_args()
    start = time.time(); checked = 0; misses = []; counts = {}
    for p in sp.primerange(2, args.bound + 1):
        if p % 24 != 1: continue
        checked += 1
        w = first_union(p, args.q_bound)
        if w is None: misses.append(p)
        else: counts[w[1]] = counts.get(w[1], 0) + 1
    print(f'bound={args.bound}')
    print(f'q_bound={args.q_bound}')
    print(f'checked_primes={checked}')
    print(f'misses={misses}')
    print(f'branch_counts={sorted(counts.items())}')
    print(f'elapsed_seconds={time.time() - start:.3f}')


if __name__ == '__main__':
    main()
