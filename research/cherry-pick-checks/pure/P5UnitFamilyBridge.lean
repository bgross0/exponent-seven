import BSDCMPeriods
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order

/-!
Conditional algebraic bridge from the existing exact order-seven period seed.

STATUS: source-composed draft, not compiled in this workspace. No `sorry`,
new axiom, arithmetic family construction, or CM identification is supplied.
Place alongside BSDCMPeriods.lean in its existing Lake project to check it.

BSD source pin: 42521920ce4b38bddf458128b61d389f27b14313.
Checked API signatures at the project's Mathlib pin
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and current Mathlib pin
02a839bc624a28155c9f37ede1e7945c955633f4.
-/

namespace P5UnitFamilyBridge

open scoped BigOperators

section Algebra

variable {R S k : Type*} [CommRing R] [CommRing S] [CommRing k]

/-- A unit constant coefficient remains a unit at every finite evaluation
whose argument reduces to zero under a local homomorphism. In the p = 5
application, the argument is a 5-power root of unity minus one. -/
theorem finite_unit_at_residue_zero
    (P : Polynomial R) (φ : R →+* S) (ρ : S →+* k) [IsLocalHom ρ]
    (x : S) (hx : ρ x = 0) (h0 : IsUnit (P.coeff 0)) :
    IsUnit (P.eval₂ φ x) := by
  apply (isUnit_map_iff ρ _).mp
  rw [Polynomial.hom_eval₂, hx, Polynomial.eval₂_at_zero]
  exact h0.map (ρ.comp φ)

/-- Exact finite-character corollary; the actual finite family and its
complete normalization must establish the displayed augmentation equality. -/
theorem finite_period389_unit
    (P : Polynomial R) (z u : R)
    (hz : BSDCMPeriods.phi7 z = 0) (h7 : IsUnit (7 : R)) (hu : IsUnit u)
    (haug : P.coeff 0 = BSDCMPeriods.period389 z * u)
    (φ : R →+* S) (ρ : S →+* k) [IsLocalHom ρ]
    (x : S) (hx : ρ x = 0) :
    IsUnit (P.eval₂ φ x) := by
  apply finite_unit_at_residue_zero P φ ρ x hx
  rw [haug]
  exact (BSDCMPeriods.period389_isUnit_of_phi7 z hz h7).mul hu

/-- The exact period seed controls any integral series with the stated
augmentation. This does not construct or identify an arithmetic series. -/
theorem series_unit_of_period389_augmentation
    (F : PowerSeries R) (z u : R)
    (hz : BSDCMPeriods.phi7 z = 0) (h7 : IsUnit (7 : R)) (hu : IsUnit u)
    (haug : PowerSeries.constantCoeff F = BSDCMPeriods.period389 z * u) :
    IsUnit F := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [haug]
  exact (BSDCMPeriods.period389_isUnit_of_phi7 z hz h7).mul hu

/-- The same finite-character implication for the existing E433 seed. -/
theorem finite_period433_unit
    (P : Polynomial R) (z u : R)
    (hz : BSDCMPeriods.phi7 z = 0) (h7 : IsUnit (7 : R)) (hu : IsUnit u)
    (haug : P.coeff 0 = BSDCMPeriods.period433 z * u)
    (φ : R →+* S) (ρ : S →+* k) [IsLocalHom ρ]
    (x : S) (hx : ρ x = 0) :
    IsUnit (P.eval₂ φ x) := by
  apply finite_unit_at_residue_zero P φ ρ x hx
  rw [haug]
  exact (BSDCMPeriods.period433_isUnit_of_phi7 z hz h7).mul hu

/-- The same power-series implication for the existing E433 seed. -/
theorem series_unit_of_period433_augmentation
    (F : PowerSeries R) (z u : R)
    (hz : BSDCMPeriods.phi7 z = 0) (h7 : IsUnit (7 : R)) (hu : IsUnit u)
    (haug : PowerSeries.constantCoeff F = BSDCMPeriods.period433 z * u) :
    IsUnit F := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [haug]
  exact (BSDCMPeriods.period433_isUnit_of_phi7 z hz h7).mul hu

/-- Includes finite-character evaluation when the analytic evaluation
homomorphism has been constructed, for example by PowerSeries.eval₂Hom. -/
theorem every_ring_specialization_isUnit
    (F : PowerSeries R) (hF : IsUnit F) (ev : PowerSeries R →+* S) :
    IsUnit (ev F) :=
  hF.map ev

/-- Order zero after coefficient reduction. For an integral series over a
DVR this is the concrete fact giving both Iwasawa invariants mu = lambda = 0. -/
theorem residue_order_zero [Nontrivial k]
    (F : PowerSeries R) (hF : IsUnit F) (ρ : R →+* k) :
    (F.map ρ).order = 0 :=
  PowerSeries.order_zero_of_isUnit (hF.map (PowerSeries.map ρ))

/-- If the trivial tame component is T^2 times a unit and every other
component is a unit, their product still has exactly that factorization.
This is an algebraic statement, without an L-function interpretation. -/
theorem product_preserves_quadratic_unit
    {ι : Type*} [Fintype ι]
    (F₀ V : PowerSeries R) (F : ι → PowerSeries R)
    (h₀ : F₀ = PowerSeries.X ^ 2 * V) (hV : IsUnit V)
    (hF : ∀ i, IsUnit (F i)) :
    ∃ U : PowerSeries R, IsUnit U ∧
      F₀ * (∏ i, F i) = PowerSeries.X ^ 2 * U := by
  refine ⟨V * (∏ i, F i), hV.mul (IsUnit.prod_univ_iff.mpr hF), ?_⟩
  rw [h₀, mul_assoc]

end Algebra

section PrimitiveRoots

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Direct composition with the existing theorem about all six nontrivial
order-seven evaluations. It asserts no other tame character component. -/
theorem series_unit_of_nontrivial_seventh_augmentation
    (F : PowerSeries R) (z u : R) (hz : IsPrimitiveRoot z 7)
    (j : ℕ) (hj0 : j ≠ 0) (hj7 : j < 7)
    (h7 : IsUnit (7 : R)) (hu : IsUnit u)
    (haug : PowerSeries.constantCoeff F = BSDCMPeriods.period389 (z ^ j) * u) :
    IsUnit F := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [haug]
  exact (BSDCMPeriods.period389_pow_isUnit z hz j hj0 hj7 h7).mul hu

end PrimitiveRoots

end P5UnitFamilyBridge
