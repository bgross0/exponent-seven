import Exp7Lean.CM.CurveStepIsogeny71
import Exp7Lean.CM.PeriodIsogenyMap

/-!
# An algebraic realization of the actual norm-two curve map

For every nonzero odd conductor and invertible ideal, the existing curveMap
is exactly the point map induced by a genuine algebraic degree-two isogeny
between the prescribed complex period curves. The named witness below keeps
both its degree and its representative formula available to downstream work.

Verification status is recorded in the source-bound CI receipt.
-/

noncomputable section

namespace Exp7.K71CurveStep

open K71Order K71IdealOrbit K71IdealCurve CM
open scoped nonZeroDivisors

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

private abbrev K := FractionRing (OK 71)

variable (f : ℕ) [NeZero f] (hf : Odd f)
    (U : (FractionalIdeal (order f)⁰ K)ˣ)

/-- The actual analytic norm-two map is induced by an algebraic isogeny
of degree two, with no new map-comparison hypothesis. -/
theorem exists_algebraic_isogeny_inducing_curveMap :
    ∃ φ : TauCeti.Isogeny
      (curve f (normTwoUnit f hf * U)).toAffine (curve f U).toAffine,
      φ.degree = 2 ∧ φ.toPointHom = curveMapHom f hf U := by
  obtain ⟨u, _huM, huL, hcosets⟩ := exists_kernel_parameter f hf U
  exact PeriodCurve.exists_algebraic_isogeny_inducing_of_two_cosets
    (L := periods f (normTwoUnit f hf * U)) (M := periods f U)
    (curveMapHom f hf U)
    (fun z ↦ by
      change curveMap f hf U
        (PeriodCurve.point (periods f (normTwoUnit f hf * U)) z) =
          PeriodCurve.point (periods f U) z
      exact curveMap_complexRepresentative f hf U z)
    huL hcosets (curveMapHom_kernel_card f hf U)

/-- A chosen algebraic realization of the existing norm-two curve map. -/
def normTwoIsogeny : TauCeti.Isogeny
    (curve f (normTwoUnit f hf * U)).toAffine (curve f U).toAffine :=
  Classical.choose (exists_algebraic_isogeny_inducing_curveMap f hf U)

@[simp] theorem normTwoIsogeny_degree : (normTwoIsogeny f hf U).degree = 2 :=
  (Classical.choose_spec (exists_algebraic_isogeny_inducing_curveMap f hf U)).1

@[simp] theorem normTwoIsogeny_toPointHom :
    (normTwoIsogeny f hf U).toPointHom = curveMapHom f hf U :=
  (Classical.choose_spec (exists_algebraic_isogeny_inducing_curveMap f hf U)).2

/-- Pointwise equality with the original map, including the exceptional
kernel points and infinity. -/
@[simp] theorem normTwoIsogeny_apply
    (P : (curve f (normTwoUnit f hf * U)).toAffine.Point) :
    (normTwoIsogeny f hf U).toPointHom P = curveMap f hf U P := by
  rw [normTwoIsogeny_toPointHom]
  rfl

/-- The algebraic isogeny is induced by the identity on complex
representatives of the actual period lattices. -/
theorem normTwoIsogeny_complexRepresentative (z : ℂ) :
    (normTwoIsogeny f hf U).toPointHom
      (PeriodCurve.point (periods f (normTwoUnit f hf * U)) z) =
        PeriodCurve.point (periods f U) z := by
  exact (normTwoIsogeny_apply f hf U
    (PeriodCurve.point (periods f (normTwoUnit f hf * U)) z)).trans
      (curveMap_complexRepresentative f hf U z)

end Exp7.K71CurveStep
