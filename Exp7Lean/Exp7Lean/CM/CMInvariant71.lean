import Exp7Lean.CM.Homothety
import Exp7Lean.CM.IdealCurve71
import Exp7Lean.CM.IdealOrbit71

/-!
# Actual analytic CM invariants on the arithmetic ideal-class orbit

The invariant in this file is the `j`-invariant of the nonsingular
Weierstrass curve constructed from the literal complex ideal lattice and
its convergent lattice sums. Scalar homothety gives an explicit admissible
change of variables and proves that this value descends to the actual
ideal class group.

The resulting cyclic family is an arithmetic family of analytic values.
Neither its injectivity nor its equality with a supplied class-polynomial
root table is asserted here. Those require further comparison theorems.
-/

namespace Exp7.K71CMInvariant

open K71Order K71ClassMap K71Lattice K71IdealOrbit K71Transitions CM
open scoped nonZeroDivisors Pointwise

noncomputable section

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

private abbrev K := FractionRing (OK 71)

local instance (f : ℕ) [NeZero f] : IsFractionRing (order f) K :=
  order_isFractionRing (NeZero.ne f)

/-- Homothety of the actual embedded ideal lattices supplies an explicit
admissible change of variables of their nonsingular Weierstrass equations. -/
theorem curve_variableChange_of_homothety (f : ℕ) [NeZero f]
    (U V : (FractionalIdeal (order f)⁰ K)ˣ) (a : ℂˣ)
    (h : (a : ℂ) • (idealLattice f U.val : Set ℂ) =
      (idealLattice f V.val : Set ℂ)) :
    K71IdealCurve.curve f V =
      (⟨a, 0, 0, 0⟩ : WeierstrassCurve.VariableChange ℂ) • K71IdealCurve.curve f U := by
  apply PeriodCurve.curve_variableChange_of_homothety
  apply PeriodCurve.lattice_map_eq_of_homothety
  simpa only [K71IdealCurve.periods_lattice] using h

/-- Literal complex homothety preserves the actual lattice-sum invariant. -/
theorem curve_j_eq_of_homothety (f : ℕ) [NeZero f]
    (U V : (FractionalIdeal (order f)⁰ K)ˣ) (a : ℂˣ)
    (h : (a : ℂ) • (idealLattice f U.val : Set ℂ) =
      (idealLattice f V.val : Set ℂ)) :
    (K71IdealCurve.curve f U).j = (K71IdealCurve.curve f V).j := by
  apply PeriodCurve.j_eq_of_homothety (K71IdealCurve.periods f U)
    (K71IdealCurve.periods f V) a
  simpa only [K71IdealCurve.periods_lattice] using h

/-- Equality in the actual arithmetic class group preserves the analytic
invariant; this implication is proved through literal complex homothety. -/
theorem curve_j_eq_of_classGroup_eq (f : ℕ) [NeZero f]
    (U V : (FractionalIdeal (order f)⁰ K)ˣ)
    (h : ClassGroup.mk K U = ClassGroup.mk K V) :
    (K71IdealCurve.curve f U).j = (K71IdealCurve.curve f V).j := by
  obtain ⟨a, ha⟩ := (classGroup_eq_iff_homothetic f U V).mp h
  exact curve_j_eq_of_homothety f U V a ha

/-- The actual elliptic-curve invariant on literal lattice homothety classes. -/
def latticeJ (f : ℕ) [NeZero f] : LatticeClasses f → ℂ :=
  Quotient.lift (fun U => (K71IdealCurve.curve f U).j)
    (fun U V h => by
      obtain ⟨a, ha⟩ := h
      exact curve_j_eq_of_homothety f U V a ha)

@[simp] theorem latticeJ_classOf (f : ℕ) [NeZero f]
    (U : (FractionalIdeal (order f)⁰ K)ˣ) :
    latticeJ f (K71IdealOrbit.classOf f U) = (K71IdealCurve.curve f U).j := rfl

/-- The analytic CM invariant is a well-defined function on the actual
arithmetic ideal class group. -/
def classJ (f : ℕ) [NeZero f] : ClassGroup (order f) → ℂ :=
  fun c => latticeJ f ((arithmeticEquiv f).symm c)

@[simp] theorem classJ_mk (f : ℕ) [NeZero f]
    (U : (FractionalIdeal (order f)⁰ K)ˣ) :
    classJ f (ClassGroup.mk K U) = (K71IdealCurve.curve f U).j := by
  unfold classJ
  rw [← arithmeticEquiv_classOf f U, Equiv.symm_apply_apply, latticeJ_classOf]

theorem classJ_arithmeticEquiv (f : ℕ) [NeZero f] (x : LatticeClasses f) :
    classJ f (arithmeticEquiv f x) = latticeJ f x := by
  simp only [classJ, Equiv.symm_apply_apply]

/-- A representative-free value still uses exactly the actual lattice sums
and their proved Weierstrass normalization. -/
theorem classJ_mk_formula (f : ℕ) [NeZero f]
    (U : (FractionalIdeal (order f)⁰ K)ˣ) :
    classJ f (ClassGroup.mk K U) =
      1728 * (K71IdealCurve.periods f U).g₂ ^ 3 /
        ((K71IdealCurve.periods f U).g₂ ^ 3 -
          27 * (K71IdealCurve.periods f U).g₃ ^ 2) := by
  rw [classJ_mk, K71IdealCurve.curve_j]

/-- Arithmetic multiplication is evaluated on the actual product ideal. -/
theorem classJ_mul_mk (f : ℕ) [NeZero f]
    (U V : (FractionalIdeal (order f)⁰ K)ˣ) :
    classJ f (ClassGroup.mk K U * ClassGroup.mk K V) =
      (K71IdealCurve.curve f (U * V)).j := by
  rw [← map_mul, classJ_mk]

/-- The norm-two action evaluates the actual product lattice, with the
same positive-ideal orientation as the proved orbit coordinates. -/
theorem latticeJ_normTwo_action (f : ℕ) [NeZero f] (hf : Odd f)
    (U : (FractionalIdeal (order f)⁰ K)ˣ) :
    latticeJ f (act f (twoClass f hf) (K71IdealOrbit.classOf f U)) =
      (K71IdealCurve.curve f (normTwoUnit f hf * U)).j := by
  rw [normTwo_action_orientation, latticeJ_classOf]

/-- The actual arithmetic CM invariant in the specified cyclic coordinates. -/
def levelJ (n : ℕ) : ZMod (28 * 5 ^ n) → ℂ :=
  fun r => latticeJ (5 ^ (n + 1)) (orbitCoordinates n r)

/-- Each integer coordinate is the actual analytic invariant of the
corresponding power of the selected norm-two ideal. -/
theorem levelJ_intCast (n : ℕ) (i : ℤ) :
    levelJ n (i : ZMod (28 * 5 ^ n)) =
      (K71IdealCurve.curve (5 ^ (n + 1)) (levelUnit n ^ i)).j := by
  rw [levelJ, orbitCoordinates_intCast, latticeJ_classOf]

/-- The same value is obtained by evaluating the actual arithmetic class
power, with no choice of fractional-ideal representative remaining. -/
theorem classJ_levelClass_zpow (n : ℕ) (i : ℤ) :
    classJ (5 ^ (n + 1)) (levelClass (n + 1) ^ i) =
      (K71IdealCurve.curve (5 ^ (n + 1)) (levelUnit n ^ i)).j := by
  rw [← levelUnit_class, ← map_zpow, classJ_mk]

theorem levelJ_eq_classJ (n : ℕ) (r : ZMod (28 * 5 ^ n)) :
    levelJ n r = classJ (5 ^ (n + 1))
      (K71Boundary.normTwoCoordinates n (Multiplicative.ofAdd r)) := by
  rfl

/-- The actual lattice curves have periodic invariant values with the
proved ideal-class period. This does not claim the values are distinct. -/
theorem ideal_power_j_periodic (n : ℕ) (i : ℤ) :
    (K71IdealCurve.curve (5 ^ (n + 1))
      (levelUnit n ^ (i + ((28 * 5 ^ n : ℕ) : ℤ)))).j =
      (K71IdealCurve.curve (5 ^ (n + 1)) (levelUnit n ^ i)).j := by
  rw [← levelJ_intCast, ← levelJ_intCast]
  congr 1
  rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

/-- Multiplication by the actual norm-two ideal advances the cyclic index
of the analytic value with the positive ideal-action orientation. -/
theorem levelJ_positive_step (n : ℕ) (i : ℤ) :
    latticeJ (5 ^ (n + 1))
      (multiplyIdeal (5 ^ (n + 1)) (levelUnit n)
        (orbitCoordinates n (i : ZMod (28 * 5 ^ n)))) =
      levelJ n ((i + 1 : ℤ) : ZMod (28 * 5 ^ n)) := by
  rw [orbitCoordinates_intCast, orbit_step, levelJ, orbitCoordinates_intCast]

end

end Exp7.K71CMInvariant
