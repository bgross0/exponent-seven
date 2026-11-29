import Exp7Lean.CM.CurveStepAddition71
import Exp7Lean.CM.CurveStepOverlattice71
import Exp7Lean.CM.PeriodTwoIsogeny

/-!
# The algebraic degree-two isogeny between the actual norm-two ideal curves

Verification status is recorded in the source-bound CI receipt.

The only inputs in the final theorem are the existing conductor, its oddness,
and the invertible fractional ideal. No target-coefficient, rational-coordinate,
or kernel-cardinality certificate is assumed as an extra hypothesis.
-/

noncomputable section

namespace Exp7.K71CurveStep

open K71Order K71IdealOrbit K71IdealCurve CM
open scoped nonZeroDivisors

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

private abbrev K := FractionRing (OK 71)

/-- Existence and degree of an actual algebraic isogeny from the norm-two
source ideal curve to the prescribed target ideal curve. -/
theorem exists_algebraic_isogeny (f : ℕ) [NeZero f] (hf : Odd f)
    (U : (FractionalIdeal (order f)⁰ K)ˣ) :
    ∃ φ : TauCeti.Isogeny
      (curve f (normTwoUnit f hf * U)).toAffine (curve f U).toAffine,
      φ.degree = 2 := by
  obtain ⟨u, _huM, huL, hcosets⟩ := exists_kernel_parameter f hf U
  exact PeriodCurve.exists_algebraic_isogeny_of_two_cosets
    (L := periods f (normTwoUnit f hf * U)) (M := periods f U)
    (curveMapHom f hf U)
    (fun z ↦ by
      change curveMap f hf U
        (PeriodCurve.point (periods f (normTwoUnit f hf * U)) z) =
          PeriodCurve.point (periods f U) z
      exact curveMap_complexRepresentative f hf U z)
    huL hcosets (curveMapHom_kernel_card f hf U)

end Exp7.K71CurveStep
