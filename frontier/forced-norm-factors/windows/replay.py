"""Independently check both closed first-row conductor windows with integer arithmetic."""

from math import isqrt


SPAN = 2**34
BLOCK = 2**22
LOWER = 39 * 10**29
UPPER = 10**32
# Inclusive prime bands used by the Lean certificates.
BANDS = ((LOWER, 19267, 19531), (UPPER - SPAN, 30593, 30937))


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def norm_gap(lo, hi, p):
    height = 4 * p**7
    for y in range(1, isqrt(height // lo) + 1):
        largest_x = isqrt(height - lo * y**2)
        if largest_x**2 + hi * y**2 >= height:
            return False
    return True


def nonsquares(base, p):
    # Euler's criterion independently constructs the table. Lean marks explicit roots.
    table = bytearray((p + 7) // 8)
    for j in range(p):
        if pow((-base - 8 * j) % p, (p - 1) // 2, p) == p - 1:
            table[j // 8] |= 1 << (j % 8)
    return int.from_bytes(table, 'little')


def replay(lo, first, last):
    hi = lo + SPAN
    candidates = [p for p in range(first, last + 1) if is_prime(p) and norm_gap(lo, hi, p)]
    repetitions = []
    for p in candidates:
        bits = nonsquares(lo + 3, p)
        width = p
        while width < BLOCK + p:
            bits |= bits << width
            width *= 2
        repetitions.append(bits)
    full = (1 << BLOCK) - 1
    most = 0
    count = SPAN // 8
    for start in range(0, count, BLOCK):
        remaining = full
        for used, (p, bits) in enumerate(zip(candidates, repetitions), 1):
            remaining &= bits >> (start % p)
            if not remaining:
                most = max(most, used)
                break
        else:
            j = (remaining & -remaining).bit_length() - 1
            raise ValueError(f"uncovered conductor {lo + 3 + 8*(start+j)}")
    print(f"[{lo}, {hi}]: {count} progression indices, {count//BLOCK} blocks; "
          f"{most} primes suffice, largest {candidates[most-1]}", flush=True)
    print(' '.join(map(str, candidates[:most])), flush=True)
    return candidates[:most]


if __name__ == '__main__':
    for band in BANDS:
        replay(*band)
