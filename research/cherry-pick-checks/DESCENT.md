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

## Endpoint-pair descent continuation

CI run 46275274921 failed on five tactic errors in ShortTwoDescent:
explicit map_ofNat is needed for three ring-hom simplifications and
field_simp had already closed both scaling goals. Those exact proof
sites are repaired; no accepted receipt has been modified.

TwoEndpointDescent adds seven candidate declarations, independent of
the pending ShortTwoDescent module. For source coefficients a,b with
b=-e^3-a*e, set t=-256(a+3e^2)/(4a+3e^2). The two endpoint invariants
satisfy (t+256)^3=j*t^2 and (t+16)^3=k*t. Their first subresultant
is pairDen(j,k)*t+pairNum(j,k)=0. Thus t belongs to the field of j,k
if pairDen is nonzero. The inverse can fail only when the source j
equals -3375 or satisfies j^2+191025*j-121287375=0 (assuming t nonzero
and characteristic zero). Neither is possible for a singular modulus
of degree seven; establishing that degree for the actual CM source
is an external obligation, not silently assumed in the Lean results.

For e nonzero, the kernel-normalized coefficient a/e^2 is recovered
as -(3*t+768)/(4*t+256), with b/e^3=-1-a/e^2. This gives a model
with marked kernel (1,0) over the endpoint field, without choosing a
square root there. Identifying the complex scaling isomorphism,
coherent twists over the ring-class tower, CM reciprocity, and the
BSD arithmetic augmentation still remain. No new receipt is claimed.

## Actual endpoint-field isogeny continuation

Run 46276282335 accepted ShortTwoDescent (all ten declarations, including
axiom auditing), but failed TwoEndpointDescent at the two field_simp
steps in twoParameter_j_pair. The other candidate proof sites emitted
no errors, but the module was not accepted. The repair isolates abstract
denominator factors and performs the two numerator-shift identities first.
The accepted ShortTwoDescent bytes are unchanged.

EndpointKernelModel adds seven candidate declarations. The kernel model
y^2=x^3+r*x-1-r has discriminant -16(r+3)^2(4r+3). Under the explicit
nonexception and nonsingularity assumptions, the normalized coefficient
r belongs to the endpoint field, the model is elliptic, and an actual
TauCeti isogeny of degree two exists there. The final statement retains
the exact source and target coefficient scaling identities.
The exceptional e=0 case and the singular-modulus field membership
are not proved here. A complex square root of e would identify the
normalized source and target with the original models; formalizing the
isomorphisms and comparing maps, and coherent twists, remain separate.
No new verification receipt is claimed for this continuation.
