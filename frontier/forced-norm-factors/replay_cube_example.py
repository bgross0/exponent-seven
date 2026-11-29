"""Check every short shifted norm of the binary-cube example for fourth powers."""

from math import isqrt
from sympy import sieve, sqrt_mod


Q = 9_646_335_860_225_806_973_905_426_398_787
P = 2_500_009
U = 1_389_057_361_999
MAX_SHIFT = 10_000_000


def check(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    check(9 * Q + 1 == 4 * P**3 * U and U % P != 0, "binary norm mismatch")
    check(Q % 8 == 3, "shifted norms must be odd")
    residual = 4 * P * U**2 - Q
    a = isqrt(residual)
    check(0 <= residual < 3 * Q and a**2 < residual < (a + 1)**2, "residual test")
    print(f"q={Q}, p={P}, u={U}, residual={residual}, floor sqrt={a}", flush=True)

    # For an odd prime l, division by four in the norm preserves divisibility.
    # Every possible l is at most the fourth root of the largest norm.
    limit = isqrt(isqrt((Q + MAX_SHIFT**2) // 4))
    # Start with 2, already excluded by Q mod 8. Q is proved prime in Lean.
    checked = 1
    for l in sieve.primerange(3, limit + 1):
        checked += 1
        residue = (-Q) % l
        check(residue != 0, f"ramified prime {l}")
        if pow(residue, (l - 1) // 2, l) != 1:
            continue
        root = int(sqrt_mod(residue, l))
        # Lift one simple root to l^2. Its negative is the only other root.
        quotient = (Q + root**2) // l
        root += l * ((-quotient * pow(2 * root, -1, l)) % l)
        square = l**2
        check((Q + root**2) % square == 0, f"bad lift at {l}")
        for first in (root, square - root):
            if first % 2 == 0:
                first += square
            for s in range(first, MAX_SHIFT + 1, 2 * square):
                check((Q + s**2) % square**2 != 0, f"fourth-power hit at {l}, {s}")
    print(f"Checked {checked} primes through {limit} and all {MAX_SHIFT // 2} positive odd shifts.")
    print("No fourth-power divisors.")


if __name__ == "__main__":
    main()
