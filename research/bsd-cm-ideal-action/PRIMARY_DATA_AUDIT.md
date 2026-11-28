# Primary data audit for the CM-action bridge

Date: 2026-11-28. Scope: source and exact-data inspection before constructing
the actual ideal action. No prior branch was checked out or modified.

## Source commits

- Original E389 package: `bsd-coordinated-handoff`,
  `cf84450fb80b673c9b32c5abb71d7e26d4e87957`, under `research/bsd-theta/`.
- Later formal arithmetic: `bsd-arithmetic-identification`,
  `42521920ce4b38bddf458128b61d389f27b14313`, under `research/bsd-formal/`.
- E433 second pilot: `bsd-second-pilot-criterion`,
  `f3742fbf6ae1915cc35def76d2bc3937bebfda1e`, under
  `research/bsd-localization/second_theta/`.

All paths below refer to these commits. The old formal packages pin Lean
4.36.0; reusing their proofs in the present 4.37.0-rc1 project requires a
compiled port.

## The two pilots must retain their own data

| Quantity | Original E389 pilot | E433 second pilot |
| --- | --- | --- |
| Curve coefficients | `[0,1,1,-2,0]` | `[1,0,0,0,1]` |
| Curve equation | `y²+y=x³+x²−2x` | `y²+xy=x³+1` |
| Reduction prime | `389` | `433` |
| Quadratic residue field | `u²=2` | `u²=5` |
| Supersingular vertices | `33` | `36` |
| Selected T2 eigenvalue | `−2` | `−1` |
| Ordinary trace at five | `−3` | `−4` |
| Seven cyclic values | `[-1,0,-1,1,0,0,1]` | `[1,1,-1,0,0,0,-1]` |
| Five conductor-25 sums | `[5,−1,−1,5,−8]` | `[0,1,−2,1,0]` |

The full integer coefficient arrays for discriminants `−71` and `−44375`
are identical between the E389 data and the later formal
`BSDHenselWitness` candidates; this was checked coefficient by coefficient.
Their different root realizations and eigenfunction values remain distinct.

`BSDFiniteWitness`, `BSDHenselLift`, `BSDHenselDistinct`, and
`BSDHorizontal71` use the E433 tables. Their completed coefficient ring is
the `(433^4)`-adic completion of `Zsqrtd 5`. In particular,
`BSDHorizontal71.root71_exact_cycle` is an exact seven-root polynomial graph
in that ring. It is not an E389 root realization.

`BSDE389Theta` keeps the original curve separate. It imports the 140 supplied
E389 values, checks their sums, and uses the E389 ordinary root. Its header
explicitly leaves the CM/eigenfunction interpretation and actual arithmetic
tower unproved. The imported `cm-jet-p5.json` hash matches exactly:

```text
0fb46c8b69b82047e613cf2abf8e6235b692e10263fa917fc63f273a6030f2eb
```

## Directly available E389 root and graph evidence

The original package contains:

- `data/H-minus44375-coeffs.json`: all 141 ascending coefficients.
- `data/CM-minus44375-lifts32.json`: all 140 pairs of integer coordinates
  produced by `polrootspadic(H,[u²−2,389],32)`.
- `data/cm-jet-p5.json`: all 140 residues modulo `389^4`, every adjacency
  row, the complete 140-cycle, every eigenfunction value in cycle order,
  and the five quotient sums.
- `data/supersingular-389.json`: the degree-seven polynomial, its seven
  distinct roots modulo 389, the complete finite matrix and eigenfunction,
  and the induced seven-vertex graph.

An independent integer recomputation during this audit confirmed:

```text
140 distinct root residues modulo 389^4
min v(H(a)) = 32; max v(H'(a)) = 12
min (v(H(a)) − v(H'(a))) = 32
v(H(a)) >= 2*v(H'(a)) + 4 for every supplied approximation
all stored Hensel valuation pairs match
all adjacency rows match literal Phi_2 evaluation modulo 389^4
every vertex has two candidates; the displayed walk is one 140-cycle
all cycle weights match the original table and BSDE389Theta.suppliedValues
five fiber sums = [5, -1, -1, 5, -8]
all seven conductor-one roots are simple modulo 389
```

The verifier evaluates the Hensel inequalities modulo `389^80`; the raw
root precision and the comparison precision are separate quantities.
No new large Hensel table was generated.

## What the graph does and does not prove

The literal polynomial is

\[
\Phi_2(X,Y)=X^3+Y^3-X^2Y^2+1488XY(X+Y)-162000(X^2+Y^2)
 +40773375XY+8748000000(X+Y)-157464000000000.
\]

The E389 executable checks prove exact finite congruences for this expression.
They do not by themselves turn a congruence edge into an exact geometric
isogeny. The written interpretation in
`research/bsd-theta/research/theta-certificate.md`, especially sections 3,
6 and 7, uses class-polynomial provenance, characteristic-zero CM theory,
and the two horizontal norm-two isogenies. Its primary reference for the
ideal-class action is Sutherland, *Isogeny volcanoes*, section 3. It explicitly
works before supersingular reduction.

The original narrative says the cycle also certifies generation, while its
two-distinct-neighbor argument invokes the norm-two class order. That would
be circular if the cycle were the only evidence of this order. The package
has a separate PARI check in `scripts/cm_independent_audit.gp`:
`quadclassunit(-44375)` is checked to return cyclic order 140 with generator
`Qfb(2,1,5547)`. The newly proved actual ideal-class order in the present
project supplies an independent Lean input for this part of the argument.
It does not yet supply the CM action theorem.

## A small exact-graph port is available

The integer factor identities in `BSDHorizontal71` are independent of the
reduction prime. Their common denominator is

```text
39303964708877730179484455866007199769
```

It is a unit at 389: its residue is 130. The same horizontal quadratic
`Q(X,Y)` vanishes at all 14 directed E389 residual edges, and `Q_Y` is nonzero
at every such edge; both facts were recomputed in this audit. Together with
the seven simple roots of `H_-71`, the generic simple-Hensel and uniqueness
proofs can therefore be ported to the 389-adic completion of `Zsqrtd 2`
using the existing seven residues. This can prove an exact E389 seven-root
`Phi_2` graph without importing the E433 root labels.

That polynomial-graph theorem would still leave the geometric meaning of
`Phi_2` and the CM interpretation of the roots as separate obligations.
The degree-140 family has nonunit derivatives; the simple-root seven-point
argument does not directly settle its exact edges.

## Original arithmetic bridge target and current status

The following was the geometric target when this data audit was first
written. The actual ideal lattices, exact multiplier ring, ideal-class
action, and norm-two torus maps have since been proved in `80f6865`.
The package also proves nonsingular lattice-sum curves, Weierstrass
point-set bijections, analytic `j`-descent, and representative-compatible
curve-point maps with two-point fibers. See [HANDOFF.md](HANDOFF.md) for
the exact current exports and remaining comparisons. The original target
is retained below to explain the purpose of this data audit.

Construct the actual complex lattices arising from invertible fractional
ideals of `R_f`, and prove their multiplier ring is precisely the embedded
order. Define the ideal-class action through multiplication of these ideals,
prove that it descends to the appropriate lattice-homothety/CM objects, and
identify the norm-two step with the corresponding degree-two torus map.

To identify the stored cycle with this action, the subsequent theorem must
identify the candidate roots with the resulting characteristic-zero CM
invariants and show that the two horizontal neighbors are exactly the
`J_f` and `J_f⁻¹` translates. The already proved order of `J_f` then gives
distinctness and the full orbit size. The finite graph fixes cyclic labels
up to a basepoint and reversal; the stored deterministic first edge does
not establish an Artin/CM-action orientation by itself.

Transporting a cyclic group to a numbered graph would not prove this
arithmetic identification. The actual lattice and torus constructions are
now available. Addition compatibility, algebraic isogeny status, and the
comparison of the constructed invariants with the stored E389 graph remain
further obligations; the completed point-set bijection is not one of them.
