# Review of the actual norm-two boundary

Reviewed on 2026-11-28 by the class-group/Picard interface agent.

## Reviewed source

- File: `Exp7Lean/Exp7Lean/RingClass/NormTwoBoundary71.lean`
- SHA-256: `21fb8c794c3df222a19dd25bc0f49d7254bdde08d6fdd707814ee8068a0094be`
- Length: 273 lines.
- Interface dependency `ClassMap71.lean` SHA-256:
  `92e8d0166c1c90ce480b12ef316a147f518f9acc15249ae695820abd9ed261f3`.

**Finding:** The reviewed statements and their dependency order establish the
claimed arithmetic boundary and the specified norm-two generator. I found no
orientation error, use of a Dedekind assumption for the nonmaximal order, or
circular dependence on the asserted generator order.

## Actual ideals and contraction

The source order is the existing subring `order (5^m)` inside `OK 71`. Its
selected ideal is `idealTwo (5^m) = (2, 5^m * omega)`, whose invertibility was
proved separately by the explicit product with its conjugate. The module
does not replace this ideal by an abstract element of a cyclic group.

`conductor_mul_mem_of_mem_map` proves that multiplication by the conductor
sends every element of an extended ideal back into the original ideal.
`comap_map_eq_of_coprime` combines that fact with a contained integer `N`
and an explicit Bezout identity for `N` and the conductor. For the seventh
power of the selected ideal, `N = 128` is available from `2^7`, and
`128` is coprime to every `5^m`.

Consequently `idealTwo_seventh_eq_comap` legitimately combines actual ideal
extension, the proved maximal-order identity
`(2, omega)^7 = (alpha)` with `alpha = 10 + omega`, and contraction:

\[
J_{5^m}^{\,7}=\alpha O\cap O_{5^m}.
\]

No general extension-contraction assertion is used for ideals meeting the
conductor. The explicit coprimality condition is necessary and is present.

## Boundary direction

The split residue line attached to a unit `u` satisfies

\[
\operatorname{split}(x)=u\,\operatorname{conjugate}(x).
\]

Write `a = split(alpha)` and `b = conjugate(alpha)`. Both are proved units,
and the defined local ratio is `a/b`. The condition that `alpha*x` lie in
the actual order is

\[
a\operatorname{split}(x)=b\operatorname{conjugate}(x).
\]

It therefore selects the line of slope `b/a`, the **inverse** of the defined
ratio. `alpha_mul_inverse_ratio` and `mem_inverseLine_iff` prove precisely
this direction. `inverseLineToSeventh_bijective` then proves multiplication
by the actual element `alpha` is an isomorphism from that line onto `J^7`.
Its injectivity uses `alpha_ne_zero`; its surjectivity uses the principal
ideal membership obtained from the proved contraction identity.

`twoClass_seventh_pic` transports that explicit module isomorphism using
`idealEquivFractionalUnit` and `equivPic_mk_of_fractionRing`. Thus the later
statement `twoClass_seventh_kernel` correctly identifies the seventh power
with the inverse of the named relative-kernel generator. The inverse is a
mathematical consequence of the fixed splitting convention, not an
unspecified choice of generator.

## Full order and generation are derived

At conductor `5^(n+1)`, `twoClass_seventh_order` obtains order `4*5^n` for
the seventh power from the actual kernel generator. Separately,
`extend_twoClass` identifies the maximal-order image, whose order is seven.
Hence both `4*5^n` and `7` divide the order of the selected class. Their
coprimality gives the lower divisibility by `28*5^n`; the independently
proved class number gives the reverse divisibility by Lagrange's theorem.

This proves `twoClass_order` before `twoClass_generates` and
`normTwoCoordinates` are constructed. The coordinates do not supply an
assumption used to establish their own cardinality or generator. The
boundary identity includes conductor one; the full-order coordinates are
stated for the positive levels `5^(n+1)`.

## Verification and scope

The boundary module's final source independently passed
`lake env lean Exp7Lean/RingClass/NormTwoBoundary71.lean` with exit code zero
and no output. Its imported interface and actual class-group kernel module
were rebuilt successfully.
An additional axiom query of `twoClass_seventh_kernel`, `twoClass_order`,
`twoClass_generates`, and `normTwoCoordinates_one` returned only
`propext`, `Classical.choice`, and `Quot.sound`. The same audit result holds
for the naturality theorem `equivPic_extend` and the actual short exact
sequence `K71Kernel.short_exact`.

The review concerns the arithmetic boundary and actual ring-class
coordinates. CM-point identification, theta interpolation, and Selmer/BSD
bridges are separate mathematical obligations and are not conclusions of
this module.
