import Exp7Lean.CM.CurveStep71
import Mathlib.GroupTheory.Index
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Overlattice

/-!
# The actual norm-two ideal lattices satisfy the overlattice formula

The index-two hypothesis is proved from the existing arithmetic kernel
cardinality. It is not assumed in the final ideal-period theorem.
-/

noncomputable section

namespace Exp7

namespace CM.Torus

theorem relIndex_eq_kernel_card {L L' : Submodule ℤ ℂ} (h : L' ≤ L) :
    L'.toAddSubgroup.relIndex L.toAddSubgroup = Nat.card (map h).ker := by
  rw [kernel_card]
  rfl

theorem exists_two_cosets {L M : Submodule ℤ ℂ} (hLM : L ≤ M)
    (hidx : L.toAddSubgroup.relIndex M.toAddSubgroup = 2) :
    ∃ u : ℂ, u ∈ M ∧ u ∉ L ∧
      ∀ z : ℂ, z ∈ M ↔ z ∈ L ∨ z + u ∈ L := by
  obtain ⟨u, huM, huL, hu⟩ :=
    AddSubgroup.relIndex_eq_two_iff_exists_notMem_and.mp hidx
  refine ⟨u, huM, huL, fun z ↦ ?_⟩
  constructor
  · intro hz
    exact (hu z hz).symm
  · rintro (hz | hz)
    · exact hLM hz
    · simpa using M.sub_mem (hLM hz) huM

end CM.Torus

open K71Order K71IdealOrbit K71IdealCurve CM
open scoped nonZeroDivisors

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

private abbrev K := FractionRing (OK 71)

namespace K71Torus

theorem normTwoStep_relIndex (f : ℕ) [NeZero f]
    (U : (FractionalIdeal (order f)⁰ K)ˣ) :
    (K71Lattice.idealLattice f (stepIdeal f U.val)).toAddSubgroup.relIndex
      (K71Lattice.idealLattice f U.val).toAddSubgroup = 2 := by
  rw [Torus.relIndex_eq_kernel_card (stepLattice_le f U.val)]
  exact normTwoStepMap_kernel_card f U

end K71Torus

namespace K71CurveStep

variable (f : ℕ) [NeZero f] (hf : Odd f)
  (U : (FractionalIdeal (order f)⁰ K)ˣ)

theorem periods_lattice_le :
    (periods f (normTwoUnit f hf * U)).lattice ≤ (periods f U).lattice := by
  simpa only [periods_lattice, normTwoUnit_mul_val] using
    K71Torus.stepLattice_le f U.val

theorem periods_relIndex :
    (periods f (normTwoUnit f hf * U)).lattice.toAddSubgroup.relIndex
      (periods f U).lattice.toAddSubgroup = 2 := by
  simpa only [periods_lattice, normTwoUnit_mul_val] using
    K71Torus.normTwoStep_relIndex f U

/-- A genuine representative of the unique nonzero norm-two kernel coset. -/
theorem exists_kernel_parameter :
    ∃ u : ℂ, u ∈ (periods f U).lattice ∧
      u ∉ (periods f (normTwoUnit f hf * U)).lattice ∧
      ∀ z : ℂ, z ∈ (periods f U).lattice ↔
        z ∈ (periods f (normTwoUnit f hf * U)).lattice ∨
        z + u ∈ (periods f (normTwoUnit f hf * U)).lattice :=
  Torus.exists_two_cosets (periods_lattice_le f hf U) (periods_relIndex f hf U)

/-- The precise Weierstrass formula for the actual source and target ideal curves. -/
theorem exists_weierstrass_formula :
    ∃ u : ℂ, u ∈ (periods f U).lattice ∧
      u ∉ (periods f (normTwoUnit f hf * U)).lattice ∧
      ∀ z : ℂ, (periods f U).weierstrassP z =
        (periods f (normTwoUnit f hf * U)).weierstrassP z +
        (periods f (normTwoUnit f hf * U)).weierstrassP (z + u) -
        (periods f (normTwoUnit f hf * U)).weierstrassP u := by
  obtain ⟨u, huM, huL, hcosets⟩ := exists_kernel_parameter f hf U
  exact ⟨u, huM, huL, fun z ↦
    PeriodPair.weierstrassP_eq_add_sub_of_mem_iff huL hcosets z⟩

end K71CurveStep

end Exp7
