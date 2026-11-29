import Exp7Lean.CM.Uniformization
import Exp7Lean.CM.IndexTwoInvariants
import Exp7Lean.CM.VeluTwoTarget

/-!
# Algebraic quotient between the actual period curves

Verification status is recorded in the source-bound CI receipt.

The source is the project's existing period curve. The target is the actual
period curve of the prescribed two-coset overlattice. A representative-compatible
additive map with its already proved kernel cardinality supplies the kernel;
the algebraic isogeny is constructed independently by TauCeti's Vélu theorem.

This file establishes existence and degree. It does not yet assert equality of
the induced point map with the original analytic quotient map.
-/

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine

namespace Exp7.CM.PeriodCurve

variable {L M : PeriodPair}
    (g : (curve L).toAffine.Point →+ (curve M).toAffine.Point)
    (hg : ∀ z : ℂ, g (point L z) = point M z)
    {u : ℂ} (hu : u ∉ L.lattice)
    (hM : ∀ z : ℂ, z ∈ M.lattice ↔ z ∈ L.lattice ∨ z + u ∈ L.lattice)

include hg hu hM in
/-- The representative-compatible quotient has exactly the expected kernel
points; this is a statement about the actual point map, not its fiber size. -/
theorem kernel_two_points :
    point L u ∈ g.ker ∧
      ∀ P ∈ g.ker, P = 0 ∨ P = point L u := by
  have h2u := PeriodPair.two_mul_mem_lattice_of_mem_iff hu hM
  have huM : u ∈ M.lattice := by
    apply (hM u).mpr
    exact Or.inr (by simpa only [two_mul] using h2u)
  refine ⟨?_, ?_⟩
  · change g (point L u) = 0
    rw [hg, point_of_mem M u huM]
  · intro P hP
    obtain ⟨z, rfl⟩ := point_surjective L P
    have hzM : z ∈ M.lattice := by
      apply (point_eq_zero M z).mp
      change g (point L z) = 0 at hP
      simpa only [hg] using hP
    rcases (hM z).mp hzM with hz | hz
    · exact Or.inl (point_of_mem L z hz)
    · apply Or.inr
      apply (point_eq_point_iff L z u).mpr
      convert L.lattice.sub_mem hz h2u using 1 <;> ring

include hg hu hM in
/-- A genuine algebraic degree-two isogeny to the actual target period curve.
The index-two invariant identities and the Vélu coordinate identities are
proved in the imported modules, rather than required as new hypotheses. -/
theorem exists_algebraic_isogeny_of_two_cosets
    (hcard : Nat.card g.ker = 2) :
    ∃ φ : TauCeti.Isogeny (curve L).toAffine (curve M).toAffine,
      φ.degree = 2 := by
  classical
  let W : WeierstrassCurve.Affine ℂ := (curve L).toAffine
  let E : W.Point ≃+ (W⁄ℂ).toAffine.Point := Point.equivBaseChangeSelf W
  let Φ : AddSubgroup (W⁄ℂ).toAffine.Point :=
    g.ker.comap E.symm.toAddMonoidHom
  let ek : g.ker ≃ Φ :=
    { toFun := fun P ↦ ⟨E P, by
        change g (E.symm (E P)) = 0
        simpa only [E.symm_apply_apply] using (show g P = 0 from P.property)⟩
      invFun := fun Q ↦ ⟨E.symm Q, Q.property⟩
      left_inv := fun P ↦ Subtype.ext (E.symm_apply_apply P)
      right_inv := fun Q ↦ Subtype.ext (E.apply_symm_apply Q) }
  letI : Finite g.ker :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  letI : Finite Φ := Finite.of_equiv g.ker ek
  have hΦcard : Nat.card Φ = 2 := (Nat.card_congr ek).symm.trans hcard
  have h2u := PeriodPair.two_mul_mem_lattice_of_mem_iff hu hM
  have hy : L.derivWeierstrassP u = 0 :=
    (L.derivWeierstrassP_eq_zero_iff u).mpr h2u
  have heS : W.Nonsingular (L.weierstrassP u) 0 := by
    apply W.equation_iff_nonsingular.mp
    simpa only [hy, zero_div] using equation_weierstrass L u hu
  have he : (W⁄ℂ).toAffine.Nonsingular (L.weierstrassP u) 0 :=
    W.baseChange_self.symm ▸ heS
  have hP : E (point L u) = .some (L.weierstrassP u) 0 he := by
    simp only [E, point_of_notMem L u hu, Point.mk,
      Point.equivBaseChangeSelf_some, hy, zero_div]
  obtain ⟨hmem, hcover⟩ := kernel_two_points g hg hu hM
  have hmem' : (.some (L.weierstrassP u) 0 he : (W⁄ℂ).toAffine.Point) ∈ Φ := by
    rw [← hP]
    change g (E.symm (E (point L u))) = 0
    simpa only [E.symm_apply_apply] using (show g (point L u) = 0 from hmem)
  have hcover' : ∀ Q ∈ Φ,
      Q = 0 ∨ Q = .some (L.weierstrassP u) 0 he := by
    intro Q hQ
    rcases hcover (E.symm Q) hQ with h | h
    · exact Or.inl (by simpa only [E.apply_symm_apply, map_zero] using congrArg E h)
    · exact Or.inr (by simpa only [E.apply_symm_apply, hP] using congrArg E h)
  have ht : curve M = ShortTwoIsogeny.target W.a₄ (L.weierstrassP u) := by
    simpa only [W, curve_a₄, twoQuotientCurve, ShortTwoIsogeny.target] using
      curve_eq_twoQuotientCurve hu hM
  rw [ht]
  exact ShortTwoIsogeny.exists_isogeny_to_target_of_card_two W
    (curve_a₁ L) (curve_a₂ L) (curve_a₃ L)
    (L.weierstrassP u) he Φ hmem' hcover' hΦcard

end Exp7.CM.PeriodCurve
