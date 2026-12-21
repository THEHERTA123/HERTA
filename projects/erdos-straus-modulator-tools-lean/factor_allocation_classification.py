"""Finite audit of the fixed-q factor-allocation reduction.

For prime p == 1 (mod 24), prime q == 3 (mod 4), q < p, and
K = (p+q)/4, the two exponent allocations are

  A: D=d, E=p^2 e, d*e=K^2
  B: D=p*d, E=p*e, d*e=K^2.

The script checks, for every factor d of K^2 in a small range, the exact
reduced congruences

  A  <=>  q | 4*m*s^2 + 1
  B  <=>  q | r + s,

where d/K=r/s is reduced and K=m*r*s.  This is a finite audit of the
algebraic reduction.  It is not a proof that some q and d exist for every p.
"""

from math import gcd


def primes(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for i in range(2, int(limit**0.5) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * (
                (limit - i * i) // i + 1
            )
    return [i for i in range(2, limit + 1) if sieve[i]]


def divisors(n: int) -> list[int]:
    result: list[int] = []
    for d in range(1, int(n**0.5) + 1):
        if n % d == 0:
            result.append(d)
            if d * d != n:
                result.append(n // d)
    return result


def main() -> None:
    prime_list = primes(5000)
    target_count = sum(p % 24 == 1 for p in prime_list)
    allocation_checks = 0

    for p in prime_list:
        if p % 24 != 1:
            continue
        for q in prime_list:
            if q >= p or q % 4 != 3:
                continue
            K = (p + q) // 4
            if (p + q) % 4 != 0:
                continue
            assert gcd(q, K) == 1
            for d in divisors(K * K):
                e = K * K // d
                a_direct = (p * K + d) % q == 0 and (
                    p * K + p * p * e
                ) % q == 0
                b_direct = (p * K + p * d) % q == 0 and (
                    p * K + p * e
                ) % q == 0

                g = gcd(d, K)
                r = d // g
                s = K // g
                m = K // (r * s)
                assert m * r * s == K and gcd(r, s) == 1

                a_reduced = (4 * m * s * s + 1) % q == 0
                b_reduced = (r + s) % q == 0
                if a_direct != a_reduced or b_direct != b_reduced:
                    raise AssertionError(
                        (p, q, K, d, e, r, s, m,
                         a_direct, a_reduced, b_direct, b_reduced)
                    )
                allocation_checks += 1

    print({
        "prime_bound": 5000,
        "target_primes": target_count,
        "allocation_checks": allocation_checks,
        "status": "ok",
        "scope": "finite algebra audit only",
    })


if __name__ == "__main__":
    main()
