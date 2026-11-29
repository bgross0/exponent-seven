import Exp7Lean.CM.CurveStep71
import Exp7Lean.CM.Addition

/-!
# Additivity of the existing norm-two curve map

This file preserves the underlying point-set map and upgrades it to an
additive homomorphism. It does not identify that map with an algebraic
isogeny; that is a separate function-field comparison.
-/

noncomputable section

namespace Exp7

open K71Order K71IdealOrbit K71IdealCurve CM
open scoped nonZeroDivisors

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

private abbrev K := FractionRing (OK 71)

namespace K71IdealCurve

variable (f : ℕ) [NeZero f] (U : (FractionalIdeal (order f)⁰ K)ˣ)

/-- The original ideal-torus parametrization as an additive equivalence. -/
def pointAddEquiv :
    K71Torus.ofIdeal f U.val ≃+ (curve f U).toAffine.Point :=
  (periodTorusEquiv f U).toAddEquiv.trans
    (PeriodCurve.pointAddEquiv (periods f U))

@[simp] theorem pointAddEquiv_apply (z : K71Torus.ofIdeal f U.val) :
    pointAddEquiv f U z = pointEquiv f U z := rfl

theorem pointEquiv_add (z w : K71Torus.ofIdeal f U.val) :
    pointEquiv f U (z + w) = pointEquiv f U z + pointEquiv f U w :=
  (pointAddEquiv f U).map_add z w

end K71IdealCurve

namespace K71CurveStep

variable (f : ℕ) [NeZero f] (hf : Odd f)
  (U : (FractionalIdeal (order f)⁰ K)ˣ)

/-- The already constructed map, with its group-homomorphism structure. -/
def curveMapHom :
    (curve f (normTwoUnit f hf * U)).toAffine.Point →+
      (curve f U).toAffine.Point :=
  (K71IdealCurve.pointAddEquiv f U).toAddMonoidHom.comp
    ((torusMap f hf U).comp
      (K71IdealCurve.pointAddEquiv f (normTwoUnit f hf * U)).symm.toAddMonoidHom)

@[simp] theorem curveMapHom_apply
    (P : (curve f (normTwoUnit f hf * U)).toAffine.Point) :
    curveMapHom f hf U P = curveMap f hf U P := rfl

theorem curveMap_add
    (P Q : (curve f (normTwoUnit f hf * U)).toAffine.Point) :
    curveMap f hf U (P + Q) = curveMap f hf U P + curveMap f hf U Q :=
  (curveMapHom f hf U).map_add P Q

theorem curveMapHom_kernel_card :
    Nat.card (curveMapHom f hf U).ker = 2 := by
  change Nat.card (curveMap f hf U ⁻¹' {0}) = 2
  exact curveMap_fiber_card f hf U 0

instance finite_curveMapHom_ker : Finite (curveMapHom f hf U).ker :=
  Nat.finite_of_card_ne_zero (by rw [curveMapHom_kernel_card]; decide)

end K71CurveStep

end Exp7
