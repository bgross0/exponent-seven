"""Regenerate the prime-pair certificates and replay the conductor eliminations."""
import argparse
from collections import Counter
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import subprocess

FLOOR, CEILING = 39*10**29, 10**32
BANDS = [(23001,23400), (25401,25800), (28101,28500), (31101,31500), (34401,34800)]
TARGET = (Path(__file__).resolve().parents[3] / "Exp7Lean/Exp7Lean/Arithmetic/FirstRow/"
          "PrimePairs/Tables.lean")


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def factor_many(numbers):
    numbers = sorted(set(numbers))
    raw = subprocess.run(["factor"], input="\n".join(map(str,numbers))+"\n",
                         text=True, capture_output=True, check=True)
    result = {}
    for line in raw.stdout.splitlines():
        key, values = line.split(":")
        n, fs = int(key), list(map(int,values.split()))
        assert prod(fs) == n
        result[n] = fs
    assert sorted(result) == numbers
    return result


def inputs():
    primes = [p for p in range(19200,37300) if prime(p) and 4*p**7 >= FLOOR and p**7 < CEILING]
    pairs = {(p,r) for i,p in enumerate(primes) for r in primes[i+1:i+11] if r-p <= 10}
    for lo,hi in BANDS:
        pairs.update(combinations((p for p in primes if lo <= p <= hi), 2))
    gaps = factor_many(r**7-p**7 for p,r in pairs)
    rows = [(p,r,gaps[r**7-p**7]) for p,r in sorted(pairs)]
    bank = {2}.union(*(set(fs) for _,_,fs in rows))
    lucas = {}
    while batch := sorted(bank - {2} - lucas.keys()):
        predecessors = factor_many(p-1 for p in batch)
        for p in batch:
            fs = predecessors[p-1]
            root = next(a for a in range(2,p) if pow(a,(p-1)//2,p) == p-1 and
                        all(pow(a,(p-1)//l,p) != 1 for l in set(fs) if l != 2))
            lucas[p] = root,fs
            bank.update(fs)
    return rows, sorted(bank), lucas


def replay(rows):
    stats = Counter()
    aux = [l for l in range(3,98) if prime(l)]
    for p,r,fs in rows:
        gap = r**7-p**7
        assert prod(fs) == gap
        divisors = [1]
        for l, e in Counter(fs).items():
            divisors = [d*l**k for d in divisors for k in range(e+1)]
        for d in divisors:
            e = gap // d
            if e < d:
                continue
            stats["divisor_pairs"] += 1
            # Both odd roots have even sum and difference. Use the half-factors.
            q = 4*p**7 - (e-d)**2
            if not (FLOOR <= q <= CEILING and r**7 < q):
                continue
            stats["in_range"] += 1
            if q % 8 != 3:
                continue
            stats["three_mod_eight"] += 1
            witness = next((l for l in aux if pow(-q,(l-1)//2,l) != l-1), None)
            if witness is None:
                raise ValueError(f"unexcluded divisor for p={p}, r={r}, q={q}")
            stats["largest_auxiliary"] = max(stats["largest_auxiliary"], witness)
    print(f"distinct pairs={len(rows)}, gap at most ten={sum(r-p<=10 for p,r,_ in rows)}, {dict(stats)}")
    for i,(lo,hi) in enumerate(BANDS):
        floor = 2**i * FLOOR
        assert hi**7 < floor and 2*floor < 4*lo**7
        print(f"floor={floor} band=[{lo},{hi}] primes={sum(map(prime,range(lo,hi+1)))}")



def replay_progressions():
    auxiliary = [l for l in range(3, 98) if prime(l)]
    wheel = 8 * prod(l for l in auxiliary if l <= 37)
    indices = [379578, 53395, 25388, 136521, 87837]
    counts, samples = [], []
    previous_last = 0
    for i, (lo, hi) in enumerate(BANDS):
        primes = [p for p in range(lo, hi + 1) if prime(p)]
        p, r = primes[0], primes[-1]
        product = p * r
        stride = product * wheel
        residue = 163 + wheel * ((-164 * pow(wheel, -1, product)) % product)
        start = (2**i) * FLOOR + int(i > 0)
        stop = min((2**(i+1)) * FLOOR, CEILING)
        first = residue + stride * ((start - residue + stride - 1) // stride)
        count = (stop - first) // stride + 1
        assert previous_last < first and start <= first <= stop
        previous_last = first + stride * (count - 1)
        assert previous_last <= stop < previous_last + stride
        assert first % 8 == 3 and (first + 1) % product == 0
        assert all(pow(-first, (l-1)//2, l) == l-1 for l in auxiliary if l <= 37)
        assert 0 <= indices[i] < count
        sample = first + stride * indices[i]
        assert all(pow(-sample, (l-1)//2, l) == l-1 for l in auxiliary)
        counts.append(count)
        samples.append(sample)
        print(f"p={p} r={r} first={first} stride={stride} count={count} sample={sample}")
    assert sum(counts) == 3432245699
    assert factor_many(samples) == {q: [q] for q in samples}
    print(f"disjoint progression terms={sum(counts)}; prime examples through auxiliary 97={len(samples)}")

def encode(fs, indices):
    word = 0
    for i,(p,e) in enumerate(sorted(Counter(fs).items())):
        assert i < 20 and 0 < e < 32 and indices[p] < 2**19
        word |= (32*indices[p] + e) << (24*i)
    return word


def tree(nodes):
    if len(nodes) == 1:
        return nodes[0][1]
    mid = len(nodes)//2
    return f"(Table.fork {nodes[mid][0]} {tree(nodes[:mid])} {tree(nodes[mid:])})"


def literals(values):
    return ",\n    ".join(", ".join(hex(v) for v in values[i:i+8]) for i in range(0,len(values),8))


def tables(rows, bank, lucas):
    indices = {p:i for i,p in enumerate(bank)}
    out = ["import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Encoding", "",
           "/-! Generated by frontier/forced-norm-factors/prime-pairs/generate.py. -/", "",
           "set_option Elab.async false", "set_option maxRecDepth 16384",
           "-- Long lines contain packed numerical certificate data.",
           "set_option linter.style.longLine false", "",
           "namespace Exp7.PrimePairs.Data", "", f"def count : ℕ := {len(bank)}", ""]
    witnesses = []
    for p in bank:
        if p == 2:
            witnesses.append(0)
        else:
            root, fs = lucas[p]
            assert prod(fs) == p-1 and root < 65536
            witnesses.append((encode(fs,indices) << 16) + root)
    for name,width,values in [("bank",128,bank), ("witnesses",512,witnesses)]:
        chunks = []
        for i in range(0,len(values),256):
            part = f"{name}_{i}"
            chunks.append((i//16, part))
            out.extend([f"private def {part} : Table := packed_words% {width} {i} [",
                        f"    {literals(values[i:i+256])}]", ""])
        out.extend([f"def {name} : Table := {tree(chunks)}", ""])
    chunks = []
    for i in range(0,len(rows),64):
        part, data = f"factor_{i}", rows[i:i+64]
        chunks.append((65536*data[0][0]+data[0][1],part))
        words = [v for p,r,fs in data for v in (65536*p+r,encode([2,2,*fs],indices))]
        out.extend([f"private def {part} : Table := sparse_words% [", f"    {literals(words)}]", ""])
    out.extend([f"def factors : Table := {tree(chunks)}", "", "end Exp7.PrimePairs.Data", ""])
    return "\n".join(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the generated Lean witness file")
    args = parser.parse_args()
    rows, bank, lucas = inputs()
    replay(rows)
    replay_progressions()
    result = tables(rows, bank, lucas)
    if args.write:
        TARGET.write_text(result)
    elif result != TARGET.read_text():
        raise ValueError("regenerated witness differs from the tracked table")
    print(f"prime-bank entries={len(bank)}; generated table matches")
