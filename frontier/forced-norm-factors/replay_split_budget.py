"""Replay the shared-conductor bound via Euler's criterion and ordinary bit counts."""

from math import isqrt

FLOOR = 39 * 10**29
LOWER, UPPER = 19267, 23447
MODULI = (5, 7, 11, 13, 17, 19, 23, 31, 37, 41, 47, 53)
LIMIT = 10


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def main():
    primes = [p for p in range(LOWER, UPPER + 1) if is_prime(p)]
    assert len(primes) == 426 and UPPER**7 < FLOOR
    rows = []
    for ell in MODULI:
        assert is_prime(ell) and 4 * ell**7 < FLOOR
        squares = {x * x % ell for x in range(ell)}
        row = []
        for q in range(1, ell):
            if pow(-q, (ell - 1) // 2, ell) != ell - 1:
                continue
            mask = sum(1 << i for i, p in enumerate(primes)
                       if (4 * pow(p, 7, ell) - q) % ell in squares)
            row.append(mask)
        assert len(row) == (ell - 1) // 2
        rows.append(row)

    visited = [0] * len(rows)

    def check(active, depth):
        if active.bit_count() <= LIMIT:
            return
        if depth == len(rows):
            raise ValueError(f"uncovered set of {active.bit_count()} primes")
        visited[depth] += 1
        for mask in rows[depth]:
            check(active & mask, depth + 1)

    check((1 << len(primes)) - 1, 0)
    print(f"floor={FLOOR} prime_band=[{LOWER},{UPPER}] prime_count={len(primes)}")
    print(f"fixed_band_norm_ceiling={4 * UPPER**7}")
    print(f"auxiliary_primes={MODULI}")
    print(f"expanded_branches_by_depth={visited}")
    print(f"verified split-count upper bound={LIMIT}; at least {len(primes)-LIMIT} inert")

    for factor in (1, 2, 4, 8, 16):
        floor = factor * FLOOR
        eligible = [p for p in range(19267, 41267)
                    if p % 3 == 1 and p**7 < floor and 2 * floor < 4 * p**7 and is_prime(p)]
        counts = [sum(4 * p % 9 != r for p in eligible) for r in range(9)]
        assert min(counts) >= 68
        print(f"moving floor={floor} residue counts={counts}")


if __name__ == "__main__":
    main()
