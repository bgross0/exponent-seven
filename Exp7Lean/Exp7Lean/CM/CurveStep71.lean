import Exp7Lean.CM.IdealCurve71
import Exp7Lean.CM.IdealOrbit71

/-!
# The actual norm-two map on complex elliptic-curve point sets

The map is obtained from the identity-on-complex-representatives quotient
map `C/(J_f I) -> C/I` through the proved Weierstrass parametrization
bijections. Its representative formula is explicit, and every fiber has
exactly two points. It preserves the point at infinity and negation.

This file does not assert compatibility with addition, regularity as an
algebraic morphism, or an algebraic degree-two isogeny theorem. Those are
additional obligations; a two-point-fiber function alone is not an isogeny.
-/

namespace Exp7.K71CurveStep

open K71Order K71IdealOrbit K71IdealCurve CM
open scoped nonZeroDivisors

noncomputable section

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

private abbrev K := FractionRing (OK 71)

variable (f : ℕ) [NeZero f] (hf : Odd f)
  (U : (FractionalIdeal (order f)⁰ K)ˣ)

/-- The equality of the product ideal and the literal submodule defining
the norm-two step identifies the actual source tori, fixing representatives. -/
def sourceTorusEquiv :
    K71Torus.ofIdeal f (normTwoUnit f hf * U).val ≃ₜ+
      K71Torus.ofIdeal f (K71Torus.stepIdeal f U.val) :=
  Torus.equivOfLinearEquiv (LinearEquiv.refl ℤ ℂ) continuous_id continuous_id
    (by simp only [LinearEquiv.refl_toLinearMap, Submodule.map_id,
      normTwoUnit_mul_val])

@[simp] theorem sourceTorusEquiv_mk (z : ℂ) :
    sourceTorusEquiv f hf U
      (Torus.mk (K71Lattice.idealLattice f (normTwoUnit f hf * U).val) z) =
      Torus.mk (K71Lattice.idealLattice f (K71Torus.stepIdeal f U.val)) z := rfl

/-- The actual continuous additive quotient map on the chosen unit-ideal
representatives, induced by the identity on the complex plane. -/
def torusMap :
    K71Torus.ofIdeal f (normTwoUnit f hf * U).val →+ K71Torus.ofIdeal f U.val :=
  (K71Torus.normTwoStepMap f U.val).comp (sourceTorusEquiv f hf U).toAddMonoidHom

@[simp] theorem torusMap_mk (z : ℂ) :
    torusMap f hf U
      (Torus.mk (K71Lattice.idealLattice f (normTwoUnit f hf * U).val) z) =
      Torus.mk (K71Lattice.idealLattice f U.val) z := rfl

theorem torusMap_continuous : Continuous (torusMap f hf U) :=
  (K71Torus.normTwoStepMap_continuous f U.val).comp
    (sourceTorusEquiv f hf U).continuous

theorem torusMap_surjective : Function.Surjective (torusMap f hf U) :=
  (K71Torus.normTwoStepMap_surjective f U.val).comp
    (sourceTorusEquiv f hf U).surjective

/-- Changing only the equal source lattice preserves the actual two-point fibers. -/
theorem torusMap_fiber_card (z : K71Torus.ofIdeal f U.val) :
    Nat.card (torusMap f hf U ⁻¹' {z}) = 2 := by
  let e : (torusMap f hf U ⁻¹' {z}) ≃
      (K71Torus.normTwoStepMap f U.val ⁻¹' {z}) :=
    (sourceTorusEquiv f hf U).toEquiv.subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr e, K71Torus.normTwoStepMap_fiber_card]

/-- The point-set map between the actual nonsingular Weierstrass curves,
implemented by the same complex representatives under their parametrizations. -/
def curveMap : (curve f (normTwoUnit f hf * U)).toAffine.Point →
    (curve f U).toAffine.Point :=
  fun P => pointEquiv f U
    (torusMap f hf U ((pointEquiv f (normTwoUnit f hf * U)).symm P))

/-- The defining square with the actual torus quotient map commutes. -/
theorem curveMap_pointEquiv (z : K71Torus.ofIdeal f (normTwoUnit f hf * U).val) :
    curveMap f hf U (pointEquiv f (normTwoUnit f hf * U) z) =
      pointEquiv f U (torusMap f hf U z) := by
  simp only [curveMap, Equiv.symm_apply_apply]

/-- Both sides use the actual Weierstrass functions evaluated at the same
complex number, including the values at the respective period lattices. -/
theorem curveMap_complexRepresentative (z : ℂ) :
    curveMap f hf U (PeriodCurve.point (periods f (normTwoUnit f hf * U)) z) =
      PeriodCurve.point (periods f U) z := by
  rw [← pointEquiv_mk, curveMap_pointEquiv, torusMap_mk, pointEquiv_mk]

theorem curveMap_surjective : Function.Surjective (curveMap f hf U) :=
  (pointEquiv f U).surjective.comp
    ((torusMap_surjective f hf U).comp
      (pointEquiv f (normTwoUnit f hf * U)).symm.surjective)

/-- Every actual elliptic-curve point has exactly two preimages under this
representative-compatible point-set map. -/
theorem curveMap_fiber_card (P : (curve f U).toAffine.Point) :
    Nat.card (curveMap f hf U ⁻¹' {P}) = 2 := by
  let e : (curveMap f hf U ⁻¹' {P}) ≃
      (torusMap f hf U ⁻¹' {(pointEquiv f U).symm P}) :=
    (pointEquiv f (normTwoUnit f hf * U)).symm.subtypeEquiv (fun Q => by
      change pointEquiv f U
        (torusMap f hf U ((pointEquiv f (normTwoUnit f hf * U)).symm Q)) = P ↔ _
      exact (pointEquiv f U).eq_symm_apply.symm)
  rw [Nat.card_congr e, torusMap_fiber_card]

@[simp] theorem curveMap_zero : curveMap f hf U 0 = 0 := by
  rw [← pointEquiv_zero f (normTwoUnit f hf * U), curveMap_pointEquiv,
    map_zero, pointEquiv_zero]

/-- Negation is preserved because the actual Weierstrass parametrization
and the lattice quotient map both preserve negation. -/
theorem curveMap_neg (P : (curve f (normTwoUnit f hf * U)).toAffine.Point) :
    curveMap f hf U (-P) = -curveMap f hf U P := by
  obtain ⟨z, rfl⟩ := (pointEquiv f (normTwoUnit f hf * U)).surjective P
  rw [← pointEquiv_neg, curveMap_pointEquiv, map_neg, pointEquiv_neg,
    curveMap_pointEquiv]

end

end Exp7.K71CurveStep
