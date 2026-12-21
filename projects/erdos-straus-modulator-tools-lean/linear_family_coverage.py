"""Finite experiment for fixed linear Erdos-Straus parameter families."""
from __future__ import annotations

import argparse
import math


def families(bound: int):
    for a in range(1, bound + 1):
        for u in range(1, bound + 1):
            for v in range(1, bound + 1):
                if (u + v) % a:
                    continue
                q = 4 * a * u * v
                A = 24 * a
                B = a + u + v
                g = math.gcd(A, q)
                if B % g:
                    continue
                modulus = q // g
                aa = A // g
                bb = (-B // g) % modulus
                residue = (bb * pow(aa, -1, modulus)) % modulus if modulus > 1 else 0
                yield residue, modulus, a, u, v


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--parameter-bound", type=int, default=100)
    parser.add_argument("--k-bound", type=int, default=1_000_000)
    args = parser.parse_args()
    covered = bytearray(args.k_bound)
    count = 0
    for residue, modulus, *_ in families(args.parameter_bound):
        count += 1
        for k in range(residue, args.k_bound, modulus):
            covered[k] = 1
    covered_count = sum(covered)
    print(f"parameter_bound={args.parameter_bound}")
    print(f"k_bound={args.k_bound}")
    print(f"families={count}")
    print(f"covered={covered_count}")
    print(f"uncovered={args.k_bound-covered_count}")
    print(f"coverage_fraction={covered_count/args.k_bound:.7f}")
    print(f"first_uncovered={[k for k, flag in enumerate(covered) if not flag][:50]}")


if __name__ == "__main__":
    main()
