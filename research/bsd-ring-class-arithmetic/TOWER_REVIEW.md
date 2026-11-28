# Independent review of the actual ring-class tower

Review date: 2026-11-28.

**Outcome:** no mathematical or statement-level defect was identified in the
two reviewed modules. The maps are extensions of actual invertible ideal
classes along actual order inclusions. Their compatibility with the chosen
integer coordinates is proved. The conductor indices and the kernel of
the five-power quotient are consistent, including the initial level.

## Scope and reviewed source identities

This review covers the frozen versions of
[Transitions71.lean](../../Exp7Lean/Exp7Lean/RingClass/Transitions71.lean)
and [Tower71.lean](../../Exp7Lean/Exp7Lean/RingClass/Tower71.lean).
Their SHA-256 digests are:

```text
4afba2ab6f1ed620827c51cfc17b6bb07b0137a0ec4bd4c39533fe91a580e924  Transitions71.lean
427fcba3443db0a1ca05cdbe2e27544d89e797ea960eb6bfc73dbee8c0d103c0  Tower71.lean
```

The reviewer did not edit either source. The review examined the complete
statements and proof paths, the underlying definitions of the order,
class-group extension and norm-two coordinates, and the recorded successful
targeted builds. Both targets built under the pinned Lean 4.37.0-rc1 and
Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The final `Tower71` build
reported no warnings from the new module.

This is a source and mathematical-interface review. The consolidated
axiom audit and independent kernel replay are separate verification steps.

## Actual maps and selected ideals

Write `R_f = K71Order.order f`. This is the subring of the established
quadratic order consisting of elements whose imaginary coordinate is
divisible by `f`. For `f | g`, the actual inclusion is `R_g → R_f`, so
extension of ideals has the direction used by `ClassMap71.transition`.

`idealTwo_map_inclusion` proves the integral-ideal equality

\[
(2,g\omega)R_f=(2,f\omega).
\]

The proof writes `g = f*k`. Oddness of `g` makes `k` odd, which allows
`f*omega` to be recovered from `k*f*omega` and the generator `2`. Thus the
chosen prime-above-two convention is preserved. The result does not rely
on a class-number equality to infer an ideal equality.

`transition_twoClass` then unfolds the actual `ClassGroup.map`, proves the
corresponding equality of extended invertible fractional ideals, and
passes to class-group quotients. In particular, the actual transition is
defined before the cyclic coordinates; coordinate commutation is a
theorem about that map.

## Level indexing and cyclic coordinates

`levelClass k` and `levelTransition` use the conductor `5^k`. The positive
tower uses a shifted index: `towerTransition m n` goes from conductor
`5^(n+1)` to conductor `5^(m+1)`.

| Tower index | Conductor | Full class-group order | Five-power quotient order | Quotient kernel order |
| --- | --- | --- | --- | --- |
| `0` | `5` | `28` | `1` | `28` |
| `1` | `25` | `140` | `5` | `28` |
| `2` | `125` | `700` | `25` | `28` |
| `n` | `5^(n+1)` | `28*5^n` | `5^n` | `28` |

The initial level is therefore consistent: its five-power quotient is
trivial, and its entire class group is the kernel. Conductor one belongs
to `levelClass 0`; it is not the `n = 0` level of `towerTransition`.

The coordinate target `Multiplicative (ZMod N)` is the additive cyclic
group of order `N`, written multiplicatively. In particular,
`normTwoCoordinates_intCast` proves that an integer `i`, including a
negative integer, labels the actual selected ideal class raised to the
integer power `i`.

`transition_coordinates` treats every coordinate by lifting it to an
integer. It uses preservation of the selected ideal class and preservation
of integer powers to prove that actual ideal extension becomes ordinary
reduction modulo `28*5^m`. This establishes the orientation of the
ideal-class coordinates internally. Surjectivity of each positive-level
transition follows from this identity and surjectivity of residue
reduction.

## The five-power quotient and its two distinct kernels

`fivePrimaryCoordinate n` is a homomorphism on the actual class group. It
composes the inverse of the proved norm-two coordinate equivalence with
reduction from integers modulo `28*5^n` to integers modulo `5^n`.

The reviewed source proves all of the following:

- The selected norm-two class maps to the residue class of one.
- The map is surjective.
- `fivePrimaryQuotientCoordinates` identifies the actual quotient by its
  kernel with `Multiplicative (ZMod (5^n))`.
- The kernel has cardinality exactly `28`.
- Applying an actual class-group transition and then taking the
  five-power coordinate agrees with reducing the coordinate first.

The cardinality proof uses the kernel/image cardinality formula and the
proved full class number. Cancellation is valid because `5^n` is positive,
including at `n = 0`. The number `28` is not supplied as a hypothesis.

The kernel of this five-power quotient differs from the kernel of
extension to the maximal order. At conductor `5^(n+1)`, the latter has
order `4*5^n`. At conductor `25`, the full class group has order `140`,
the maximal-order extension kernel has order `20`, and the five-power
quotient kernel has order `28`. As a group-theoretic consequence, the
surjection onto the quotient of order five has five fibers of size 28.
The code keeps these two kernels separate.

## Boundary of the result

The reviewed definitions and theorems concern actual orders, invertible
ideal classes, their extension maps, and finite group quotients. They do
not identify these quotients with a Galois group, construct a ring-class
field, prove a CM reciprocity law, or identify the quotient coordinate
with the label of a point in the previously computed CM graph.

In particular, transporting the norm-two label to a CM action still
requires proving the action convention and its orientation. Replacing an
ideal-class action by its inverse reverses those labels. The generation
and transition results here fix the ideal-class side of that interface;
they do not independently settle the CM-action convention.

The finite compatibility theorems also do not by themselves assert a
topological identification of an inverse limit with an anticyclotomic
Galois group. No such assertion appears in the reviewed source.

No source correction was requested after this review.
