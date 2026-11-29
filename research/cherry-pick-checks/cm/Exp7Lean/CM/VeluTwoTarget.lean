import Exp7Lean.CM.ShortTwoIsogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import Mathlib.Tactic

/-!
# Identification of the actual Vélu quotient for a two-point kernel

Verification status is recorded in the source-bound CI receipt.

The geometric inputs are a short nonsingular Weierstrass model and a
genuine finite subgroup consisting of infinity and (e,0). The coordinate
identities are proved from TauCeti's actual translation functions, not
postulated as hypotheses. The target is then identified by
eq_veluCurve_of_equation.
-/

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine
open scoped BigOperators

attribute [local instance] Fintype.ofFinite

namespace Exp7.CM.ShortTwoIsogeny

private theorem sum_two_of_cover {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommMonoid A]
    (p q : ι) (hpq : p ≠ q) (hcover : ∀ i, i = p ∨ i = q)
    (f : ι → A) :
    ∑ i, f i = f p + f q := by
  have hu : (Finset.univ : Finset ι) = {p, q} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hcover i
  rw [hu, Finset.sum_pair hpq]

variable {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (e : F) (he : (W⁄F).toAffine.Nonsingular e 0)

include h₁ h₂ h₃ in
private theorem short_generic_equation :
    W.genericY ^ 2 = W.genericX ^ 3 +
      algebraMap F W.FunctionField W.a₄ * W.genericX +
      algebraMap F W.FunctionField W.a₆ := by
  have h := (equation_baseChange_iff _ _ _).mp W.equation_genericX_genericY
  simpa [h₁, h₂, h₃] using h

include h₁ h₂ h₃ he in
private theorem short_root_equation : e ^ 3 + W.a₄ * e + W.a₆ = 0 := by
  have h := (equation_baseChange_iff _ _ _).mp he.1
  simpa [h₁, h₂, h₃] using h.symm

include h₁ h₂ h₃ he in
private theorem short_root_equation_map :
    (algebraMap F W.FunctionField e) ^ 3 +
      algebraMap F W.FunctionField W.a₄ * algebraMap F W.FunctionField e +
      algebraMap F W.FunctionField W.a₆ = 0 := by
  have h := congrArg (algebraMap F W.FunctionField)
    (short_root_equation W h₁ h₂ h₃ e he)
  simpa only [map_add, map_mul, map_pow, map_zero] using h

include h₁ h₂ h₃ in
theorem translationX_twoTorsion :
    translation W (.some e 0 he) W.genericX =
      algebraMap F W.FunctionField e +
        (3 * (algebraMap F W.FunctionField e) ^ 2 +
          algebraMap F W.FunctionField W.a₄) /
            (W.genericX - algebraMap F W.FunctionField e) := by
  rw [translation_apply_genericX_some,
    WeierstrassCurve.Affine.slope_of_X_ne (W.genericX_ne_algebraMap e)]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    h₁, h₂, map_zero, zero_mul, add_zero, sub_zero]
  exact translateX _ _ _ _ _
    (short_generic_equation W h₁ h₂ h₃)
    (short_root_equation_map W h₁ h₂ h₃ e he)
    (sub_ne_zero.mpr (W.genericX_ne_algebraMap e))

include h₁ h₂ h₃ in
theorem translationY_twoTorsion :
    translation W (.some e 0 he) W.genericY =
      -(W.genericY * (3 * (algebraMap F W.FunctionField e) ^ 2 +
        algebraMap F W.FunctionField W.a₄)) /
          (W.genericX - algebraMap F W.FunctionField e) ^ 2 := by
  have hx := translationX_twoTorsion W h₁ h₂ h₃ e he
  rw [translation_apply_genericX_some] at hx
  rw [translation_apply_genericY_some, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, hx]
  rw [WeierstrassCurve.Affine.slope_of_X_ne (W.genericX_ne_algebraMap e)]
  simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
    h₁, h₃, map_zero, zero_mul, sub_zero, neg_add_rev]
  convert translateY
    (algebraMap F W.FunctionField W.a₄) (algebraMap F W.FunctionField e)
    W.genericX W.genericY (sub_ne_zero.mpr (W.genericX_ne_algebraMap e)) using 1 <;> ring

variable (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]
    (hmem : (.some e 0 he : (W⁄F).toAffine.Point) ∈ Φ)
    (hcover : ∀ Q ∈ Φ, Q = 0 ∨ Q = .some e 0 he)

include hmem hcover in
private theorem sum_over_two_kernel {A : Type*} [AddCommMonoid A]
    (f : (W⁄F).toAffine.Point → A) :
    ∑ Q : Φ, f Q = f 0 + f (.some e 0 he) := by
  classical
  letI : Fintype Φ := Fintype.ofFinite Φ
  let p : Φ := ⟨.some e 0 he, hmem⟩
  have h0p : (0 : Φ) ≠ p := by
    intro h
    have hv := congrArg Subtype.val h
    exact (Point.some_ne_zero he) (by simpa [p] using hv.symm)
  have hc : ∀ Q : Φ, Q = 0 ∨ Q = p := by
    intro Q
    rcases hcover Q Q.property with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  exact sum_two_of_cover 0 p h0p hc (fun Q : Φ ↦ f Q)

include h₁ h₂ h₃ hmem hcover in
theorem veluX_twoTorsion :
    veluX W Φ = mapX (algebraMap F W.FunctionField W.a₄)
      (algebraMap F W.FunctionField e) W.genericX := by
  classical
  rw [veluX_def,
    sum_over_two_kernel W e he Φ hmem hcover
      (fun Q ↦ translation W Q W.genericX),
    sum_over_two_kernel W e he Φ hmem hcover Point.xCoord]
  simp only [translation_zero, AlgEquiv.one_apply, Point.xCoord_zero,
    Point.xCoord_some, zero_add]
  rw [translationX_twoTorsion W h₁ h₂ h₃ e he]
  unfold mapX
  ring

include h₁ h₂ h₃ hmem hcover in
theorem veluY_twoTorsion :
    veluY W Φ = mapY (algebraMap F W.FunctionField W.a₄)
      (algebraMap F W.FunctionField e) W.genericX W.genericY := by
  classical
  rw [veluY_def,
    sum_over_two_kernel W e he Φ hmem hcover
      (fun Q ↦ translation W Q W.genericY),
    sum_over_two_kernel W e he Φ hmem hcover Point.yCoord]
  simp only [translation_zero, AlgEquiv.one_apply, Point.yCoord_zero,
    Point.yCoord_some, zero_add, map_zero, sub_zero]
  rw [translationY_twoTorsion W h₁ h₂ h₃ e he]
  unfold mapY
  ring

include h₁ h₂ h₃ hmem hcover in
/-- Vélu's actual quotient is the explicitly computed short target curve. -/
theorem target_eq_veluCurve :
    target W.a₄ e = veluCurve W Φ := by
  apply WeierstrassCurve.Affine.eq_veluCurve_of_equation
  rw [veluX_twoTorsion W h₁ h₂ h₃ e he Φ hmem hcover,
    veluY_twoTorsion W h₁ h₂ h₃ e he Φ hmem hcover,
    equation_baseChange_iff]
  simpa [target, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat] using
    rationalEquation
      (algebraMap F W.FunctionField W.a₄)
      (algebraMap F W.FunctionField W.a₆)
      (algebraMap F W.FunctionField e) W.genericX W.genericY
      (short_generic_equation W h₁ h₂ h₃)
      (short_root_equation_map W h₁ h₂ h₃ e he)
      (sub_ne_zero.mpr (W.genericX_ne_algebraMap e))

include h₁ h₂ h₃ hmem hcover in
/-- The actual algebraic degree-two isogeny to the explicit target. -/
theorem exists_isogeny_to_target_of_card_two (hcard : Nat.card Φ = 2) :
    ∃ φ : TauCeti.Isogeny W (target W.a₄ e).toAffine, φ.degree = 2 := by
  rw [target_eq_veluCurve W h₁ h₂ h₃ e he Φ hmem hcover]
  exact ⟨veluIsogeny W Φ, by rw [degree_veluIsogeny, hcard]⟩

end Exp7.CM.ShortTwoIsogeny
