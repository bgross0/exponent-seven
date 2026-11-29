"""Audit the five prime-pair progressions against the earlier single split-prime test."""
from pathlib import Path
import math
import re
import subprocess

REV = "54c241867af55518cba2cb6908bbf6acd8b73a57"
SOURCE = "Exp7Lean/Exp7Lean/Arithmetic/FirstRow/PrimePairProgressions.lean"
src = subprocess.check_output(["git", "-C", str(Path(__file__).resolve().parent), "show", REV + ":" + SOURCE], text=True)
rows = [tuple(map(int, xs)) for xs in re.findall(r"=> ⟨(\d+), (\d+), (\d+), (\d+), (\d+)⟩", src)]
assert len(rows) == 5
primes = [p for p in range(41, 402, 2) if all(p % j for j in range(2, math.isqrt(p) + 1))]
early = [p for p in primes if p <= 103]
late = [p for p in primes if p > 103]
width = 131072
full = (1 << width) - 1

def split(q, p):
    return pow(-q, (p - 1) // 2, p) == 1

def masks(first, stride, p):
    period = sum(1 << j for j in range(p) if not split(first + j * stride, p))
    repeats = (width + 2*p - 2) // p
    repeated = period * (((1 << (p*repeats)) - 1) // ((1 << p) - 1))
    return [(repeated >> shift) & full for shift in range(p)]

total = 0
for a, b, first, stride, count in rows:
    assert 4*max(primes)**7 < first
    tables = [(p, masks(first, stride, p)) for p in early]
    for start in (0, width, count - 170):
        for p, table in tables:
            mask = table[start % p]
            for shift in (0, 1, 17, 63, 64, 129, width - 1):
                assert bool(mask >> shift & 1) != split(first + (start + shift)*stride, p)
    largest, left, unresolved = max(early), 0, 0
    for first_index in range(0, count, width):
        n = min(width, count - first_index)
        bits = full if n == width else (1 << n) - 1
        for p, flags in tables:
            bits &= flags[first_index % p]
        left += bits.bit_count()
        while bits:
            bit = bits & -bits
            q = first + (first_index + bit.bit_length() - 1)*stride
            assert not any(split(q, p) for p in early)
            witness = next((p for p in late if split(q, p)), None)
            if witness is None:
                unresolved += 1
            else:
                largest = max(largest, witness)
            bits ^= bit
    assert unresolved == 0
    print(f"band endpoint primes {a} {b}: terms={count} survivors_through_103={left} largest_needed={largest} unresolved={unresolved}",flush=True)
    total += count
assert total == 3432245699
print(f"Total covered by older norm bound: {total}",flush=True)
