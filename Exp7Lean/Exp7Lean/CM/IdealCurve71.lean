import Exp7Lean.CM.Periods
import Exp7Lean.CM.Uniformization
import Exp7Lean.CM.Torus71

/-!
# Actual complex curves of the discriminant -71 ideal lattices

Every invertible fractional ideal gives its literal embedded lattice. A
chosen integer basis of that lattice supplies the actual Weierstrass sums,
and hence a nonsingular complex curve and a periodic parametrization.
-/

namespace Exp7.K71IdealCurve

open K71Order CM
open scoped nonZeroDivisors

noncomputable section

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

private abbrev K := FractionRing (OK 71)

variable (f : ℕ) [NeZero f] (U : (FractionalIdeal (order f)⁰ K)ˣ)

/-- A period pair spanning the literal image of the given invertible ideal. -/
def periods : PeriodPair := LatticePeriods.periods (K71Lattice.idealLattice f U.val)

@[simp] theorem periods_lattice :
    (periods f U).lattice = K71Lattice.idealLattice f U.val :=
  LatticePeriods.periods_lattice _

/-- The actual Weierstrass curve obtained from the ideal's period lattice. -/
def curve : WeierstrassCurve ℂ := PeriodCurve.curve (periods f U)

/-- The lattice-sum discriminant theorem proves ellipticity for every ideal. -/
instance curve_isElliptic : (curve f U).IsElliptic := by
  change (PeriodCurve.curve (periods f U)).IsElliptic
  infer_instance

/-- The discriminant is expressed by the lattice sums with the exact
Weierstrass normalization. -/
theorem curve_delta :
    (curve f U).Δ = (periods f U).g₂ ^ 3 - 27 * (periods f U).g₃ ^ 2 :=
  PeriodCurve.curve_delta _

/-- Replacing the lattice by its equal period-pair presentation preserves
the literal quotient and every complex representative. -/
def periodTorusEquiv : K71Torus.ofIdeal f U.val ≃ₜ+ Torus (periods f U).lattice :=
  Torus.equivOfLinearEquiv (LinearEquiv.refl ℤ ℂ) continuous_id continuous_id
    (by simp)

@[simp] theorem periodTorusEquiv_mk (z : ℂ) :
    periodTorusEquiv f U (Torus.mk (K71Lattice.idealLattice f U.val) z) =
      Torus.mk (periods f U).lattice z := rfl

/-- The actual analytic parametrization, on the original arithmetic torus. -/
def parametrization : K71Torus.ofIdeal f U.val → (curve f U).toAffine.Point :=
  fun z => PeriodCurve.torusPoint (periods f U) (periodTorusEquiv f U z)

@[simp] theorem parametrization_mk (z : ℂ) :
    parametrization f U (Torus.mk (K71Lattice.idealLattice f U.val) z) =
      PeriodCurve.point (periods f U) z := rfl

@[simp] theorem parametrization_zero : parametrization f U 0 = 0 := by
  change PeriodCurve.torusPoint (periods f U) (periodTorusEquiv f U 0) = 0
  rw [map_zero, PeriodCurve.torusPoint_zero]

/-- The point at infinity is represented precisely by the ideal lattice. -/
@[simp] theorem parametrization_eq_zero (z : K71Torus.ofIdeal f U.val) :
    parametrization f U z = 0 ↔ z = 0 := by
  change PeriodCurve.torusPoint (periods f U) (periodTorusEquiv f U z) = 0 ↔ z = 0
  rw [PeriodCurve.torusPoint_eq_zero]
  exact (periodTorusEquiv f U).map_eq_zero_iff

theorem parametrization_neg (z : K71Torus.ofIdeal f U.val) :
    parametrization f U (-z) = -parametrization f U z := by
  change PeriodCurve.torusPoint (periods f U) (periodTorusEquiv f U (-z)) =
    -PeriodCurve.torusPoint (periods f U) (periodTorusEquiv f U z)
  rw [map_neg, PeriodCurve.torusPoint_neg]

/-- Every point on the actual elliptic curve comes from the original ideal torus. -/
theorem parametrization_surjective : Function.Surjective (parametrization f U) :=
  (PeriodCurve.torusPoint_surjective _).comp (periodTorusEquiv f U).surjective

theorem parametrization_injective : Function.Injective (parametrization f U) :=
  (PeriodCurve.torusPoint_injective _).comp (periodTorusEquiv f U).injective

/-- The actual Weierstrass parametrization is a bijection from the original
ideal torus to its nonsingular curve points. -/
def pointEquiv : K71Torus.ofIdeal f U.val ≃ (curve f U).toAffine.Point :=
  (periodTorusEquiv f U).toEquiv.trans (PeriodCurve.pointEquiv (periods f U))

@[simp] theorem pointEquiv_apply (z : K71Torus.ofIdeal f U.val) :
    pointEquiv f U z = parametrization f U z := rfl

@[simp] theorem pointEquiv_mk (z : ℂ) :
    pointEquiv f U (Torus.mk (K71Lattice.idealLattice f U.val) z) =
      PeriodCurve.point (periods f U) z := rfl

@[simp] theorem pointEquiv_zero : pointEquiv f U 0 = 0 := parametrization_zero f U

@[simp] theorem pointEquiv_neg (z : K71Torus.ofIdeal f U.val) :
    pointEquiv f U (-z) = -pointEquiv f U z := parametrization_neg f U z

/-- The associated j-invariant uses the exact normalization of the actual
lattice sums. -/
theorem curve_j : (curve f U).j =
    1728 * (periods f U).g₂ ^ 3 /
      ((periods f U).g₂ ^ 3 - 27 * (periods f U).g₃ ^ 2) :=
  PeriodCurve.curve_j _

end

end Exp7.K71IdealCurve
