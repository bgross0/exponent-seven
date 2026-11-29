import Exp7Lean.CM.VeluTwoTarget
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel

/-!
# Evaluation of the algebraic two-isogeny on points

The rational coordinate identities of `VeluTwoTarget` are identities in a
function field. This file proves that they give the induced map on ordinary
points: their differences from the expected coordinates vanish at the source
point's place. The kernel comparison also handles the exceptional points.

Verification status is recorded in the source-bound CI receipt.
-/

noncomputable section

open Polynomial TauCeti
open scoped Polynomial.Bivariate
open WeierstrassCurve WeierstrassCurve.Affine

namespace Exp7.CM.ShortTwoIsogeny

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]

private theorem valuation_fraction_sub_constant_lt_one
    {x y : F} (h : W.Equation x y) {p q : F[X][Y]} {c : F}
    (hq : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W q) ≠ 0)
    (hqv : q.evalEval x y ≠ 0)
    (hpv : p.evalEval x y = c * q.evalEval x y) :
    (CoordinateRing.pointPlace h).valuation W.FunctionField
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W p) /
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W q) -
          algebraMap F W.FunctionField c) < 1 := by
  have heq :
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W p) /
          algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W q) -
        algebraMap F W.FunctionField c =
      algebraMap W.CoordinateRing W.FunctionField
          (CoordinateRing.mk W (p - C (C c) * q)) /
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W q) := by
    rw [div_sub' hq, ← algebraMap_mk_C_C W c,
      map_sub, map_mul, map_sub, map_mul, mul_comm]
  rw [heq]
  refine CoordinateRing.valuation_pointPlace_div_lt_one _ h hqv ?_
  rw [evalEval_sub, evalEval_mul, evalEval_C, eval_C, hpv, sub_self]

/-- The short two-isogeny's abscissa takes its expected value at an affine
point away from the two-torsion abscissa. -/
theorem valuation_mapX_sub_lt_one (a e : F) {x y : F}
    (h : W.Equation x y) (hx : x ≠ e) :
    (CoordinateRing.pointPlace h).valuation W.FunctionField
      (mapX (algebraMap F W.FunctionField a) (algebraMap F W.FunctionField e)
          W.genericX - algebraMap F W.FunctionField (mapX a e x)) < 1 := by
  let q : F[X][Y] := C X - C (C e)
  let p : F[X][Y] := C X * q + C (C (3 * e ^ 2 + a))
  have hq : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W q) =
      W.genericX - algebraMap F W.FunctionField e := by
    simp only [q, map_sub, ← genericX_def, algebraMap_mk_C_C]
  have hp : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W p) =
      W.genericX * (W.genericX - algebraMap F W.FunctionField e) +
        algebraMap F W.FunctionField (3 * e ^ 2 + a) := by
    simp only [p, map_add, map_mul, ← genericX_def, algebraMap_mk_C_C, hq]
  have hq0 := sub_ne_zero.mpr (W.genericX_ne_algebraMap e)
  have hfrac : mapX (algebraMap F W.FunctionField a)
      (algebraMap F W.FunctionField e) W.genericX =
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W p) /
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W q) := by
    rw [hp, hq]
    simp only [mapX, map_add, map_mul, map_pow, map_ofNat]
    field_simp [hq0] <;> ring
  rw [hfrac]
  refine valuation_fraction_sub_constant_lt_one W h (by rw [hq]; exact hq0) ?_ ?_
  · simpa only [q, evalEval_sub, evalEval_C, eval_X, eval_C] using sub_ne_zero.mpr hx
  · simp only [p, q, evalEval_add, evalEval_mul, evalEval_sub, evalEval_C,
      eval_X, eval_C, mapX]
    field_simp [sub_ne_zero.mpr hx] <;> ring

/-- The short two-isogeny's ordinate takes its expected value at an affine
point away from the two-torsion abscissa. -/
theorem valuation_mapY_sub_lt_one (a e : F) {x y : F}
    (h : W.Equation x y) (hx : x ≠ e) :
    (CoordinateRing.pointPlace h).valuation W.FunctionField
      (mapY (algebraMap F W.FunctionField a) (algebraMap F W.FunctionField e)
          W.genericX W.genericY - algebraMap F W.FunctionField (mapY a e x y)) < 1 := by
  let q : F[X][Y] := (C X - C (C e)) ^ 2
  let p : F[X][Y] := Y * (q - C (C (3 * e ^ 2 + a)))
  have hq : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W q) =
      (W.genericX - algebraMap F W.FunctionField e) ^ 2 := by
    simp only [q, map_pow, map_sub, ← genericX_def, algebraMap_mk_C_C]
  have hp : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W p) =
      W.genericY * ((W.genericX - algebraMap F W.FunctionField e) ^ 2 -
        algebraMap F W.FunctionField (3 * e ^ 2 + a)) := by
    simp only [p, map_mul, map_sub, ← genericY_def, algebraMap_mk_C_C, hq]
  have hq0 := pow_ne_zero 2 (sub_ne_zero.mpr (W.genericX_ne_algebraMap e))
  have hfrac : mapY (algebraMap F W.FunctionField a)
      (algebraMap F W.FunctionField e) W.genericX W.genericY =
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W p) /
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W q) := by
    rw [hp, hq]
    simp only [mapY, map_add, map_mul, map_pow, map_ofNat]
    rw [eq_div_iff hq0, mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hq0]
  rw [hfrac]
  refine valuation_fraction_sub_constant_lt_one W h (by rw [hq]; exact hq0) ?_ ?_
  · simpa only [q, evalEval_pow, evalEval_sub, evalEval_C, eval_X, eval_C] using
      pow_ne_zero 2 (sub_ne_zero.mpr hx)
  · simp only [p, q, evalEval_mul, evalEval_sub, evalEval_pow, evalEval_C,
      evalEval_X, eval_X, eval_C, mapY]
    field_simp [sub_ne_zero.mpr hx] <;> ring

variable [DecidableEq F]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (e : F) (he : (W⁄F).toAffine.Nonsingular e 0)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]
    (hmem : (.some e 0 he : (W⁄F).toAffine.Point) ∈ Φ)
    (hcover : ∀ Q ∈ Φ, Q = 0 ∨ Q = .some e 0 he)

include h₁ h₂ h₃ hmem hcover in
/-- The genuine Vélu morphism evaluates to the short two-isogeny formula.
This statement does not require the base field to be separably closed. -/
theorem pointMap_veluIsogeny_some_twoTorsion
    {x y : F} (h : W.Nonsingular x y) (hx : x ≠ e)
    (h' : (veluCurve W Φ).toAffine.Nonsingular (mapX W.a₄ e x) (mapY W.a₄ e x y)) :
    (Isogeny.Hom.ofIsogeny (veluIsogeny W Φ)).pointMap (.some x y h) =
      .some (mapX W.a₄ e x) (mapY W.a₄ e x y) h' := by
  rw [Isogeny.Hom.pointMap_eq_iff, Isogeny.Hom.tautologicalPoint_ofIsogeny,
    Isogeny.tautologicalPoint_eq_map_genericPoint, genericPoint_eq_some, Point.map_some,
    Point.equivBaseChangeSelf_some, some_sub_baseChange_mem_polePoints_iff,
    coe_pointEquivDegreeOnePlace_some,
    fieldPullback_veluIsogeny_genericX, fieldPullback_veluIsogeny_genericY,
    veluX_twoTorsion W h₁ h₂ h₃ e he Φ hmem hcover,
    veluY_twoTorsion W h₁ h₂ h₃ e he Φ hmem hcover,
    Place.valuation_ofPrime]
  exact ⟨valuation_mapX_sub_lt_one W W.a₄ e h.1 hx,
    valuation_mapY_sub_lt_one W W.a₄ e h.1 hx⟩

include h₁ h₂ h₃ hmem hcover in
/-- Over a separably closed field the additive class-group point map has the
same explicit coordinates. -/
theorem toPointHom_veluIsogeny_some_twoTorsion [IsSepClosed F]
    {x y : F} (h : W.Nonsingular x y) (hx : x ≠ e)
    (h' : (veluCurve W Φ).toAffine.Nonsingular (mapX W.a₄ e x) (mapY W.a₄ e x y)) :
    (veluIsogeny W Φ).toPointHom (.some x y h) =
      .some (mapX W.a₄ e x) (mapY W.a₄ e x y) h' := by
  rw [← Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom]
  exact pointMap_veluIsogeny_some_twoTorsion W h₁ h₂ h₃ e he Φ hmem hcover h hx h'

/-- Vélu's point map kills precisely the specified kernel, with the canonical
self-base-change equivalence made explicit. -/
theorem toPointHom_veluIsogeny_eq_zero_iff [IsSepClosed F] (P : W.Point) :
    (veluIsogeny W Φ).toPointHom P = 0 ↔ Point.equivBaseChangeSelf W P ∈ Φ := by
  rw [← (veluIsogeny W Φ).mem_ker_iff_toPointHom_eq_zero, ker_veluIsogeny]

end Exp7.CM.ShortTwoIsogeny
