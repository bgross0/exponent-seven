import Exp7Lean.RingClass.NormTwoBoundary71
import Exp7Lean.RingClass.Transitions71

/-!
# Compatible coordinates on the actual five-power ring-class tower

The proved norm-two generator fixes cyclic coordinates at every positive
level. Actual extension of ideals becomes reduction of those coordinates.
The quotient of order `5^n` is defined on the actual ring-class group, has
kernel of order 28, and is compatible with all level transitions.

These are group-theoretic quotients of actual ideal class groups. No
identification with a Galois group or CM-point action is assumed here.
-/

namespace Exp7.K71Tower

open K71Order K71ClassMap K71Boundary K71Transitions

noncomputable section

/-- Reduction of additive residue coordinates, written multiplicatively. -/
def residueReduction {m n : ℕ} (h : m ∣ n) :
    Multiplicative (ZMod n) →* Multiplicative (ZMod m) :=
  (ZMod.castHom h (ZMod m)).toAddMonoidHom.toMultiplicative

@[simp] theorem residueReduction_intCast {m n : ℕ} (h : m ∣ n) (i : ℤ) :
    residueReduction h (Multiplicative.ofAdd (i : ZMod n)) =
      Multiplicative.ofAdd (i : ZMod m) := by
  change Multiplicative.ofAdd (ZMod.castHom h (ZMod m) (i : ZMod n)) = _
  rw [map_intCast]

theorem residueReduction_surjective {m n : ℕ} (h : m ∣ n) :
    Function.Surjective (residueReduction h) := by
  intro z
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective h (Multiplicative.toAdd z)
  exact ⟨Multiplicative.ofAdd x, congrArg Multiplicative.ofAdd hx⟩

@[simp] theorem normTwoCoordinates_intCast (n : ℕ) (i : ℤ) :
    normTwoCoordinates n (Multiplicative.ofAdd (i : ZMod (28 * 5 ^ n))) =
      levelClass (n + 1) ^ i := by
  simp [normTwoCoordinates, levelClass]

/-- Actual ideal extension at positive conductor levels. -/
def towerTransition (m n : ℕ) (h : m ≤ n) :
    ClassGroup (order (5 ^ (n + 1))) →* ClassGroup (order (5 ^ (m + 1))) :=
  levelTransition (m + 1) (n + 1) (by omega)

/-- The coordinate reduction map for the full cyclic ring-class groups. -/
def coordinateReduction (m n : ℕ) (h : m ≤ n) :
    Multiplicative (ZMod (28 * 5 ^ n)) →* Multiplicative (ZMod (28 * 5 ^ m)) :=
  residueReduction (mul_dvd_mul_left 28 (pow_dvd_pow 5 h))

/-- The selected cyclic coordinates commute with actual extension of ideals. -/
theorem transition_coordinates (m n : ℕ) (h : m ≤ n)
    (z : Multiplicative (ZMod (28 * 5 ^ n))) :
    towerTransition m n h (normTwoCoordinates n z) =
      normTwoCoordinates m (coordinateReduction m n h z) := by
  obtain ⟨i, hi⟩ := ZMod.intCast_surjective (Multiplicative.toAdd z)
  have hz : z = Multiplicative.ofAdd (i : ZMod (28 * 5 ^ n)) :=
    congrArg Multiplicative.ofAdd hi.symm
  rw [hz]
  simp [coordinateReduction, normTwoCoordinates_intCast, towerTransition,
    map_zpow, levelTransition_class]

/-- All actual positive-level extension maps are surjective. -/
theorem towerTransition_surjective (m n : ℕ) (h : m ≤ n) :
    Function.Surjective (towerTransition m n h) := by
  intro c
  obtain ⟨z, rfl⟩ := (normTwoCoordinates m).surjective c
  obtain ⟨w, hw⟩ := residueReduction_surjective
    (mul_dvd_mul_left 28 (pow_dvd_pow 5 h)) z
  refine ⟨normTwoCoordinates n w, ?_⟩
  rw [transition_coordinates]
  exact congrArg (normTwoCoordinates m) hw

/-- The quotient of order `5^n`, defined on the actual class group. -/
def fivePrimaryCoordinate (n : ℕ) :
    ClassGroup (order (5 ^ (n + 1))) →* Multiplicative (ZMod (5 ^ n)) :=
  (residueReduction (dvd_mul_left (5 ^ n) 28)).comp (normTwoCoordinates n).symm.toMonoidHom

@[simp] theorem fivePrimaryCoordinate_intCast (n : ℕ) (i : ℤ) :
    fivePrimaryCoordinate n
      (normTwoCoordinates n (Multiplicative.ofAdd (i : ZMod (28 * 5 ^ n)))) =
      Multiplicative.ofAdd (i : ZMod (5 ^ n)) := by
  change residueReduction (dvd_mul_left (5 ^ n) 28)
    ((normTwoCoordinates n).symm
      (normTwoCoordinates n (Multiplicative.ofAdd (i : ZMod (28 * 5 ^ n))))) = _
  rw [MulEquiv.symm_apply_apply, residueReduction_intCast]

/-- The actual norm-two class maps to the standard generator of the five-power quotient. -/
@[simp] theorem fivePrimaryCoordinate_class (n : ℕ) :
    fivePrimaryCoordinate n (levelClass (n + 1)) = Multiplicative.ofAdd 1 := by
  change fivePrimaryCoordinate n
    (twoClass (5 ^ (n + 1)) ((by decide : Odd 5).pow (n := n + 1))) = _
  rw [← normTwoCoordinates_one]
  simpa only [Int.cast_one] using fivePrimaryCoordinate_intCast n 1

theorem fivePrimaryCoordinate_surjective (n : ℕ) :
    Function.Surjective (fivePrimaryCoordinate n) :=
  (residueReduction_surjective _).comp (normTwoCoordinates n).symm.surjective

/-- The actual class-group quotient, with the specified cyclic coordinates. -/
def fivePrimaryQuotientCoordinates (n : ℕ) :
    ClassGroup (order (5 ^ (n + 1))) ⧸ (fivePrimaryCoordinate n).ker ≃*
      Multiplicative (ZMod (5 ^ n)) :=
  QuotientGroup.quotientKerEquivOfSurjective (fivePrimaryCoordinate n)
    (fivePrimaryCoordinate_surjective n)

/-- The kernel removed from the full class group has exactly 28 elements. -/
theorem fivePrimaryCoordinate_kernel_card (n : ℕ) :
    Nat.card (fivePrimaryCoordinate n).ker = 28 := by
  have h := Subgroup.card_ker_mul_card_of_surjective (fivePrimaryCoordinate_surjective n)
  rw [show Nat.card (Multiplicative (ZMod (5 ^ n))) = 5 ^ n from by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod],
    K71RingClass.class_number] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 5 ^ n) h

/-- Actual class-group transition and reduction of the five-power quotient commute. -/
theorem fivePrimaryCoordinate_compatible (m n : ℕ) (h : m ≤ n)
    (c : ClassGroup (order (5 ^ (n + 1)))) :
    fivePrimaryCoordinate m (towerTransition m n h c) =
      residueReduction (pow_dvd_pow 5 h) (fivePrimaryCoordinate n c) := by
  obtain ⟨z, rfl⟩ := (normTwoCoordinates n).surjective c
  obtain ⟨i, hi⟩ := ZMod.intCast_surjective (Multiplicative.toAdd z)
  have hz : z = Multiplicative.ofAdd (i : ZMod (28 * 5 ^ n)) :=
    congrArg Multiplicative.ofAdd hi.symm
  rw [hz, transition_coordinates]
  simp only [coordinateReduction, residueReduction_intCast, fivePrimaryCoordinate_intCast]

end

end Exp7.K71Tower
