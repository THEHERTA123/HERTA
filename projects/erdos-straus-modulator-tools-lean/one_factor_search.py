"""Search the general one-factor certificate.

For p == 1 mod 24 and q == 3 mod 4, K=(p+q)/4.  The certificate needs a
positive divisor d of K with q | K+d.  Then t=K/d and a=(K+d)/q give
4/p = 1/K + 1/(p*a) + 1/(p*a*t).
"""
from __future__ import annotations

import argparse
import time

import sympy as sp


def first_one_factor(p: int, q_bound: int):
    for q in range(3, min(q_bound, p - 1) + 1, 4):
        K = (p + q) // 4
        factors = sp.factorint(K)
        for d in sp.divisors(K):
            if (K + d) % q == 0:
                t = K // d
                a = (K + d) // q
                return q, K, d, t, a
    return None


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--bound', type=int, default=1_000_000)
    parser.add_argument('--q-bound', type=int, default=107)
    args = parser.parse_args()
    start = time.time()
    checked = 0
    misses: list[int] = []
    witnesses = []
    for p in sp.primerange(2, args.bound + 1):
        if p % 24 != 1:
            continue
        checked += 1
        w = first_one_factor(p, args.q_bound)
        if w is None:
            misses.append(p)
        elif p in (3830401, 5101441, 8803369):
            witnesses.append((p, w))
    print(f'bound={args.bound}')
    print(f'q_bound={args.q_bound}')
    print(f'checked_primes={checked}')
    print(f'misses={misses}')
    print(f'selected_witnesses={witnesses}')
    print(f'elapsed_seconds={time.time() - start:.3f}')


if __name__ == '__main__':
    main()
