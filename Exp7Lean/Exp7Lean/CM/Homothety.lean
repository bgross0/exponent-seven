import Exp7Lean.CM.Parametrization

/-!
# Homothetic lattices give the same actual elliptic-curve invariant

The scaling laws below follow by reindexing the defining lattice sums.
In particular, the invariant descends through actual complex homotheties;
no identification with a supplied polynomial root is used.
-/

noncomputable section

open Complex
open scoped Pointwise

namespace Exp7.CM.PeriodCurve

variable (L M : PeriodPair) (a : ℂˣ)

/-- The linear equivalence furnished by a literal scalar homothety of lattices. -/
def latticeHomothetyEquiv
    (h : L.lattice.map (LinearMap.mulLeft ℤ (a : ℂ)) = M.lattice) :
    L.lattice ≃ₗ[ℤ] M.lattice :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft ℤ (a : ℂ))
    (mul_right_injective₀ a.ne_zero) L.lattice).trans (LinearEquiv.ofEq _ _ h)

@[simp] theorem latticeHomothetyEquiv_apply
    (h : L.lattice.map (LinearMap.mulLeft ℤ (a : ℂ)) = M.lattice)
    (z : L.lattice) : (latticeHomothetyEquiv L M a h z : ℂ) = (a : ℂ) * z := rfl

/-- The Eisenstein lattice sums obey their exact scaling law. -/
theorem G_of_homothety
    (h : L.lattice.map (LinearMap.mulLeft ℤ (a : ℂ)) = M.lattice) (n : ℕ) :
    M.G n = ((a : ℂ) ^ n)⁻¹ * L.G n := by
  let e := latticeHomothetyEquiv L M a h
  calc
    M.G n = ∑' z : L.lattice, ((e z : ℂ) ^ n)⁻¹ :=
      (e.toEquiv.tsum_eq (fun z : M.lattice => ((z : ℂ) ^ n)⁻¹)).symm
    _ = ∑' z : L.lattice, ((a : ℂ) ^ n)⁻¹ * ((z : ℂ) ^ n)⁻¹ := by
      apply tsum_congr
      intro z
      simp [e, mul_pow, mul_inv_rev, mul_comm]
    _ = ((a : ℂ) ^ n)⁻¹ * L.G n := tsum_mul_left

theorem g₂_of_homothety
    (h : L.lattice.map (LinearMap.mulLeft ℤ (a : ℂ)) = M.lattice) :
    M.g₂ = ((a : ℂ) ^ 4)⁻¹ * L.g₂ := by
  rw [PeriodPair.g₂, G_of_homothety L M a h, PeriodPair.g₂]
  ring

theorem g₃_of_homothety
    (h : L.lattice.map (LinearMap.mulLeft ℤ (a : ℂ)) = M.lattice) :
    M.g₃ = ((a : ℂ) ^ 6)⁻¹ * L.g₃ := by
  rw [PeriodPair.g₃, G_of_homothety L M a h, PeriodPair.g₃]
  ring

/-- The actual analytic x-coordinate transforms by the square of the
homothety scalar. The statement includes the lattice junk values. -/
theorem weierstrassP_of_homothety
    (h : L.lattice.map (LinearMap.mulLeft ℤ (a : ℂ)) = M.lattice) (z : ℂ) :
    M.weierstrassP ((a : ℂ) * z) = ((a : ℂ) ^ 2)⁻¹ * L.weierstrassP z := by
  let e := latticeHomothetyEquiv L M a h
  calc
    M.weierstrassP ((a : ℂ) * z) =
        ∑' w : L.lattice,
          (1 / ((a : ℂ) * z - (e w : ℂ)) ^ 2 - 1 / (e w : ℂ) ^ 2) :=
      (e.toEquiv.tsum_eq (fun w : M.lattice =>
        1 / ((a : ℂ) * z - (w : ℂ)) ^ 2 - 1 / (w : ℂ) ^ 2)).symm
    _ = ∑' w : L.lattice, ((a : ℂ) ^ 2)⁻¹ *
        (1 / (z - (w : ℂ)) ^ 2 - 1 / (w : ℂ) ^ 2) := by
      apply tsum_congr
      intro w
      simp only [e, latticeHomothetyEquiv_apply, ← mul_sub, mul_pow,
        one_div, mul_inv_rev]
      ring
    _ = ((a : ℂ) ^ 2)⁻¹ * L.weierstrassP z := tsum_mul_left

/-- The actual analytic derivative transforms by the cube of the homothety scalar. -/
theorem derivWeierstrassP_of_homothety
    (h : L.lattice.map (LinearMap.mulLeft ℤ (a : ℂ)) = M.lattice) (z : ℂ) :
    M.derivWeierstrassP ((a : ℂ) * z) =
      ((a : ℂ) ^ 3)⁻¹ * L.derivWeierstrassP z := by
  let e := latticeHomothetyEquiv L M a h
  have hs : (∑' w : M.lattice, 2 / ((a : ℂ) * z - (w : ℂ)) ^ 3) =
      ((a : ℂ) ^ 3)⁻¹ * ∑' w : L.lattice, 2 / (z - (w : ℂ)) ^ 3 := by
    calc
      (∑' w : M.lattice, 2 / ((a : ℂ) * z - (w : ℂ)) ^ 3) =
          ∑' w : L.lattice, 2 / ((a : ℂ) * z - (e w : ℂ)) ^ 3 :=
        (e.toEquiv.tsum_eq _).symm
      _ = ∑' w : L.lattice, ((a : ℂ) ^ 3)⁻¹ *
          (2 / (z - (w : ℂ)) ^ 3) := by
        apply tsum_congr
        intro w
        simp only [e, latticeHomothetyEquiv_apply, ← mul_sub, mul_pow,
          div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := tsum_mul_left
  simp only [PeriodPair.derivWeierstrassP, hs, mul_neg]

/-- Scalar homothety of lattices gives an explicit admissible change of
variables of their actual algebraic Weierstrass equations. -/
theorem curve_variableChange_of_homothety
    (h : L.lattice.map (LinearMap.mulLeft ℤ (a : ℂ)) = M.lattice) :
    curve M = (⟨a, 0, 0, 0⟩ : WeierstrassCurve.VariableChange ℂ) • curve L := by
  ext <;> simp [curve, WeierstrassCurve.variableChange_def,
    g₂_of_homothety L M a h, g₃_of_homothety L M a h,
    Units.val_inv_eq_inv_val, inv_pow] <;> ring

/-- The `j`-invariant of the actual lattice curve is invariant under
complex scalar homothety. -/
theorem j_eq_of_homothety_map
    (h : L.lattice.map (LinearMap.mulLeft ℤ (a : ℂ)) = M.lattice) :
    (curve L).j = (curve M).j := by
  rw [curve_j L, curve_j M, g₂_of_homothety L M a h, g₃_of_homothety L M a h]
  field_simp [a.ne_zero, discriminant_ne_zero L]

/-- Setwise complex homothety, as supplied by actual ideal-class equality,
is exactly the lattice-map hypothesis used in the analytic scaling proof. -/
theorem lattice_map_eq_of_homothety
    (h : (a : ℂ) • (L.lattice : Set ℂ) = (M.lattice : Set ℂ)) :
    L.lattice.map (LinearMap.mulLeft ℤ (a : ℂ)) = M.lattice := by
  apply SetLike.coe_injective
  change (fun z : ℂ => (a : ℂ) * z) '' (L.lattice : Set ℂ) = _
  exact h

/-- Homothetic literal ideal lattices therefore have equal actual elliptic
curve `j`-invariants. -/
theorem j_eq_of_homothety
    (h : (a : ℂ) • (L.lattice : Set ℂ) = (M.lattice : Set ℂ)) :
    (curve L).j = (curve M).j :=
  j_eq_of_homothety_map L M a (lattice_map_eq_of_homothety L M a h)

end Exp7.CM.PeriodCurve
