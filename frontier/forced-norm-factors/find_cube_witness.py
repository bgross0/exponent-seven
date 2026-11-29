"""Recover binary cube certificates from a candidate conductor and a split prime."""

import argparse
from math import isqrt
from sympy import isprime, sqrt_mod


def find_witness(q, p):
    """Return the checked norm data for a reduced basis vector, or None."""
    if q <= 0 or q % 4 != 3:
        raise ValueError("q must be positive and congruent to 3 modulo 4")
    if p < 3 or not isprime(p) or q % p == 0:
        raise ValueError("p must be an odd prime coprime to q")
    cube = p**3
    root = sqrt_mod(-q, p)
    if root is None:
        return None
    root = int(root)
    inverse = pow(2 * root, -1, p)
    for modulus in (p, p**2):
        quotient = (q + root**2) // modulus
        root += modulus * ((-quotient * inverse) % p)
    if root % 2 == 0:
        root += cube

    # s ≡ root*v mod 2p³ ensures divisibility by p³ and equal parity.
    # Integer Gauss reduction uses the positive form s² + q*v².
    def dot(a, b):
        return a[0] * b[0] + q * a[1] * b[1]

    a, b = (2 * cube, 0), (root, 1)
    while True:
        if dot(b, b) < dot(a, a):
            a, b = b, a
        aa, ab = dot(a, a), dot(a, b)
        if 2 * abs(ab) <= aa:
            break
        k = (2 * ab + aa) // (2 * aa)
        b = b[0] - k * a[0], b[1] - k * a[1]

    # A basis spans a vector with v=1, so one of the two vectors qualifies.
    s, v = next((abs(s), abs(v)) for s, v in (a, b) if v % p != 0)
    u, remainder = divmod(s*s + q*v*v, 4 * cube)
    if remainder or u == 0:
        raise ArithmeticError("invalid binary cube witness")
    return s, v, u


def search_norm(q, p, u):
    height = 4 * p * u**2
    for y in range(1, isqrt(height // q) + 1):
        residual = height - q * y**2
        x = isqrt(residual)
        if x**2 == residual:
            return x, y
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int)
    parser.add_argument("p", type=int)
    parser.add_argument("--witness-only", action="store_true",
                        help="print the binary witness and search size")
    args = parser.parse_args()
    q, p = args.q, args.p
    witness = find_witness(q, p)
    if witness is None:
        print("−q is a quadratic nonresidue at this prime.")
        return
    s, v, u = witness
    print(f"q={q}, p={p}, s={s}, v={v}, u={u}")
    if 4 * p**7 < q:
        print("The split prime already excludes exponent seven by q > 4p⁷.")
        return
    print(f"Positive second coordinates to check: {isqrt(4 * p * u**2 // q)}")
    if args.witness_only:
        return
    sol = search_norm(q, p, u)
    if sol is None:
        print("Empty norm search. Lean certificate inputs for not_isExp7_of_cube_check are above.")
    else:
        print(f"Norm representation X={sol[0]}, Y={sol[1]}. This certificate is inconclusive.")


if __name__ == "__main__":
    main()
