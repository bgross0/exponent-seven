"""Replay the short-shift rectangle using Python integers and trial division."""

from functools import cache
from math import isqrt


SHIFT_COUNT = 5_000_000
FIRST_BASE = 19_238
PAST_LAST_BASE = 30_579
LAST_SIEVE_PRIME = 139


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


@cache
def repeated_positions(prime):
    """Bit positions 0, prime, 2*prime, ... through the search width."""
    copies = 1
    width = prime
    while width < SHIFT_COUNT:
        copies |= copies << width
        width *= 2
    return copies


@cache
def residue_mask(prime, power_mod_prime):
    squares = {r * r % prime for r in range(prime)}
    return sum(
        1 << k
        for k in range(prime)
        if ((2 * k + 1) ** 2 - power_mod_prime) % prime not in squares
    )


def main():
    primes = [p for p in range(FIRST_BASE, PAST_LAST_BASE) if is_prime(p)]
    filters = [l for l in range(3, LAST_SIEVE_PRIME + 1) if is_prime(l)]
    initial = (1 << SHIFT_COUNT) - 1
    largest_needed = 0
    for p in primes:
        remaining = initial
        for l in filters:
            period = residue_mask(l, 4 * pow(p, 7, l) % l)
            remaining &= period * repeated_positions(l)
            if remaining == 0:
                largest_needed = max(largest_needed, l)
                break
        else:
            index = (remaining & -remaining).bit_length() - 1
            raise RuntimeError(f"survivor at p={p}, s={2 * index + 1}")
    print(f"{len(primes)} prime bases, {SHIFT_COUNT} odd shifts, "
          f"{len(primes) * SHIFT_COUNT} pairs, 0 survivors")
    print(f"largest sieve prime needed: {largest_needed}")


if __name__ == "__main__":
    main()
