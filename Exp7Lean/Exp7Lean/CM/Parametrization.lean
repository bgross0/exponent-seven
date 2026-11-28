import Exp7Lean.CM.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Exp7Lean.CM.Torus

/-!
# The Weierstrass curve and its actual periodic parametrization

The curve coefficients come from Mathlib's lattice sums. The map to its
points uses the actual functions `℘` and `℘'`, with the period lattice sent
to the point at infinity.
-/

noncomputable section

open Complex

namespace Exp7.CM.PeriodCurve

variable (L : PeriodPair)

/-- The short Weierstrass equation attached to the actual period pair. -/
def curve : WeierstrassCurve ℂ :=
  ⟨0, 0, 0, -L.g₂ / 4, -L.g₃ / 4⟩

@[simp] theorem curve_a₁ : (curve L).a₁ = 0 := rfl
@[simp] theorem curve_a₂ : (curve L).a₂ = 0 := rfl
@[simp] theorem curve_a₃ : (curve L).a₃ = 0 := rfl
@[simp] theorem curve_a₄ : (curve L).a₄ = -L.g₂ / 4 := rfl
@[simp] theorem curve_a₆ : (curve L).a₆ = -L.g₃ / 4 := rfl

/-- The classical discriminant, in the exact normalization of the curve. -/
theorem curve_delta : (curve L).Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, curve]
  ring

/-- The analytic discriminant theorem makes the actual lattice cubic an
elliptic curve over `ℂ`, without a nonsingularity hypothesis. -/
instance curve_isElliptic : (curve L).IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr (curve_delta L ▸ discriminant_ne_zero L)

theorem curve_c₄ : (curve L).c₄ = 12 * L.g₂ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, curve]
  ring

theorem curve_c₆ : (curve L).c₆ = 216 * L.g₃ := by
  simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, curve]
  ring

/-- Changing the basis while keeping the literal lattice does not change
the resulting Weierstrass curve. -/
theorem curve_eq_of_lattice_eq {M : PeriodPair} (h : L.lattice = M.lattice) :
    curve L = curve M := by
  have hG (n : ℕ) : L.G n = M.G n :=
    congrArg (fun (Λ : Submodule ℤ ℂ) => ∑' l : Λ, ((l : ℂ) ^ n)⁻¹) h
  simp only [curve, PeriodPair.g₂, PeriodPair.g₃, hG]

theorem weierstrassP_eq_of_lattice_eq {M : PeriodPair} (h : L.lattice = M.lattice) :
    L.weierstrassP = M.weierstrassP := by
  funext z
  exact congrArg (fun (Λ : Submodule ℤ ℂ) =>
    ∑' l : Λ, (1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)) h

theorem derivWeierstrassP_eq_of_lattice_eq {M : PeriodPair}
    (h : L.lattice = M.lattice) : L.derivWeierstrassP = M.derivWeierstrassP := by
  funext z
  exact congrArg (fun (Λ : Submodule ℤ ℂ) =>
    -∑' l : Λ, 2 / (z - (l : ℂ)) ^ 3) h

theorem curve_equation_iff (x y : ℂ) : (curve L).toAffine.Equation x y ↔
    y ^ 2 = x ^ 3 - L.g₂ / 4 * x - L.g₃ / 4 := by
  simp [WeierstrassCurve.Affine.equation_iff, curve, sub_eq_add_neg, neg_div]

/-- The actual analytic differential equation places the parametrized point
on the algebraic Weierstrass cubic. -/
theorem equation_weierstrass (z : ℂ) (hz : z ∉ L.lattice) :
    (curve L).toAffine.Equation (L.weierstrassP z) (L.derivWeierstrassP z / 2) := by
  rw [curve_equation_iff]
  have h := L.derivWeierstrassP_sq z hz
  linear_combination h / 4

section Elliptic

theorem curve_j : (curve L).j =
    1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
  rw [WeierstrassCurve.j_eq, curve_delta, curve_c₄]
  ring

/-- The actual Weierstrass functions, with each lattice point sent to infinity. -/
def point (z : ℂ) : (curve L).toAffine.Point := by
  classical
  exact if hz : z ∈ L.lattice then 0 else
    WeierstrassCurve.Affine.Point.mk (equation_weierstrass L z hz)

theorem point_of_mem (z : ℂ) (hz : z ∈ L.lattice) : point L z = 0 := by
  simp [point, hz]

theorem point_of_notMem (z : ℂ) (hz : z ∉ L.lattice) :
    point L z = WeierstrassCurve.Affine.Point.mk (equation_weierstrass L z hz) := by
  simp [point, hz]

@[simp] theorem point_zero : point L 0 = 0 := point_of_mem L 0 L.lattice.zero_mem

@[simp] theorem point_eq_zero (z : ℂ) : point L z = 0 ↔ z ∈ L.lattice := by
  classical
  by_cases hz : z ∈ L.lattice
  · simp [point, hz]
  · simp [point, hz, WeierstrassCurve.Affine.Point.mk,
      WeierstrassCurve.Affine.Point.some_ne_zero]

theorem point_periodic (z : ℂ) (w : L.lattice) : point L (z + w) = point L z := by
  classical
  have hm : z + (w : ℂ) ∈ L.lattice ↔ z ∈ L.lattice :=
    ⟨fun h => (L.lattice.add_mem_iff_left w.property).mp h,
      fun h => L.lattice.add_mem h w.property⟩
  by_cases hz : z ∈ L.lattice
  · rw [point_of_mem L _ (hm.mpr hz), point_of_mem L _ hz]
  · rw [point_of_notMem L _ (mt hm.mp hz), point_of_notMem L _ hz]
    simp only [WeierstrassCurve.Affine.Point.mk, L.weierstrassP_add_coe,
      L.derivWeierstrassP_add_coe]

theorem point_neg (z : ℂ) : point L (-z) = -point L z := by
  classical
  by_cases hz : z ∈ L.lattice
  · rw [point_of_mem L _ (L.lattice.neg_mem hz), point_of_mem L _ hz]
    rfl
  · have hnz : -z ∉ L.lattice := by simpa using hz
    rw [point_of_notMem L _ hnz, point_of_notMem L _ hz]
    simp [WeierstrassCurve.Affine.Point.mk, WeierstrassCurve.Affine.negY,
      L.weierstrassP_neg, L.derivWeierstrassP_neg, neg_div]

/-- Surjectivity follows from the finite-value theorem for `℘`; replacing
the argument by its negative selects the required sign of the y-coordinate. -/
theorem point_surjective_of_exists
    (hsurj : ∀ x : ℂ, ∃ z : ℂ, z ∉ L.lattice ∧ L.weierstrassP z = x) :
    Function.Surjective (point L) := by
  intro P
  cases P with
  | zero => exact ⟨0, point_zero L⟩
  | some x y h =>
    obtain ⟨z, hz, hx⟩ := hsurj x
    have hp := (curve_equation_iff L _ _).mp (equation_weierstrass L z hz)
    have hy := (curve_equation_iff L _ _).mp h.1
    rw [hx, ← hy] at hp
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hp with he | he
    · refine ⟨z, ?_⟩
      rw [point_of_notMem L _ hz]
      simp only [WeierstrassCurve.Affine.Point.mk,
        WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx, he⟩
    · refine ⟨-z, ?_⟩
      have hnz : -z ∉ L.lattice := by simpa using hz
      rw [point_of_notMem L _ hnz]
      simp only [WeierstrassCurve.Affine.Point.mk,
        L.weierstrassP_neg, L.derivWeierstrassP_neg, neg_div, hx, he, neg_neg]

/-- Every actual point on the nonsingular lattice curve is parametrized. -/
theorem point_surjective : Function.Surjective (point L) :=
  point_surjective_of_exists L (exists_weierstrassP_eq L)

/-- Periodicity descends the analytic map to the literal quotient `ℂ / Λ`. -/
def torusPoint : Torus L.lattice → (curve L).toAffine.Point :=
  Quotient.lift (point L) (fun z w h => by
    have hzw : z - w ∈ L.lattice := L.lattice.quotientRel_def.mp h
    have hp := point_periodic L w ⟨z - w, hzw⟩
    simpa using hp)

@[simp] theorem torusPoint_mk (z : ℂ) :
    torusPoint L (Torus.mk L.lattice z) = point L z := rfl

@[simp] theorem torusPoint_zero : torusPoint L 0 = 0 := point_zero L

/-- Infinity has precisely the zero coset as its inverse image. -/
@[simp] theorem torusPoint_eq_zero (z : Torus L.lattice) :
    torusPoint L z = 0 ↔ z = 0 := by
  obtain ⟨w, rfl⟩ := Torus.mk_surjective L.lattice z
  rw [torusPoint_mk, point_eq_zero, Torus.mk_eq_zero]

theorem torusPoint_neg (z : Torus L.lattice) : torusPoint L (-z) = -torusPoint L z := by
  obtain ⟨w, rfl⟩ := Torus.mk_surjective L.lattice z
  rw [← map_neg, torusPoint_mk, torusPoint_mk, point_neg]

theorem torusPoint_surjective_of_exists
    (hsurj : ∀ x : ℂ, ∃ z : ℂ, z ∉ L.lattice ∧ L.weierstrassP z = x) :
    Function.Surjective (torusPoint L) := by
  intro P
  obtain ⟨z, hz⟩ := point_surjective_of_exists L hsurj P
  exact ⟨Torus.mk L.lattice z, hz⟩

/-- The literal complex torus surjects onto the points of its actual
nonsingular Weierstrass curve. -/
theorem torusPoint_surjective : Function.Surjective (torusPoint L) :=
  torusPoint_surjective_of_exists L (exists_weierstrassP_eq L)

end Elliptic

end Exp7.CM.PeriodCurve
