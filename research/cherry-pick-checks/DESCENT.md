# Norm-two arithmetic descent: candidate bridge

Status: **candidate, not Lean-verified**. This continues the accepted
point-map result at 07b2e004244cb417ddc3b9cf545f3cec5a713b9e.

The new module ShortTwoDescent proves (subject to CI acceptance) the
base-field construction from a rational two-torsion root, exact degree
and both pullbacks, compatibility of those pullbacks and degree with
field extension, and homogeneous scaling identities. It does not identify
the field of definition of the actual analytic CM model.

For a short model normalized to a=1 and j satisfying
j(4+27b²)=6912, the identities give
27jb²=4(1728-j) and 27j(e³+e)²=4(1728-j).
For j nonzero in a number field, these are nonzero polynomial relations:
b and e are algebraic over that field. The latter has degree six.
The exceptional a=0 model needs a separate normalization; no claim that
the raw periods are algebraic is made. The actual arithmetic CM
algebraicity/reciprocity and normalization inputs remain open.

The previous accepted receipts remain immutable. The new candidate is
included in the existing scoped CM target list, so CI compiles and audits
it under the same exact toolchain pins.
