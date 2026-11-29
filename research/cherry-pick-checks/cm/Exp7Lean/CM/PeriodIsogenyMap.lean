import Exp7Lean.CM.PeriodTwoIsogeny
import Exp7Lean.CM.PeriodPointMap
import Exp7Lean.CM.VeluPointMap

/-!
# The algebraic isogeny induces the actual period quotient map

The source kernel, the target coefficient comparison, and the rational
point-evaluation formulas are derived in the imported modules. This file
retains a concrete Vélu witness, transports it to the actual target curve,
and proves equality with the original representative-compatible map.

Verification status is recorded in the source-bound CI receipt.
-/

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine

namespace Exp7.CM.PeriodCurve

private def castIsogeny {W V V' : WeierstrassCurve.Affine ℂ}
    (h : V = V') (φ : TauCeti.Isogeny W V) : TauCeti.Isogeny W V' := h ▸ φ

private def castPoint {V V' : WeierstrassCurve.Affine ℂ}
    (h : V = V') : V.Point ≃+ V'.Point := by
  cases h
  exact AddEquiv.refl _

private theorem castPoint_some {V V' : WeierstrassCurve.Affine ℂ}
    (h : V = V') {x y : ℂ} (hp : V.Nonsingular x y)
    (hp' : V'.Nonsingular x y) :
    castPoint h (.some x y hp) = .some x y hp' := by
  cases h
  rfl

private theorem castIsogeny_degree {W V V' : WeierstrassCurve.Affine ℂ}
    [W.IsElliptic] [V.IsElliptic] [V'.IsElliptic]
    (h : V = V') (φ : TauCeti.Isogeny W V) :
    (castIsogeny h φ).degree = φ.degree := by
  cases h
  rfl

private theorem castIsogeny_toPointHom {W V V' : WeierstrassCurve.Affine ℂ}
    [W.IsElliptic] [V.IsElliptic] [V'.IsElliptic]
    (h : V = V') (φ : TauCeti.Isogeny W V) (P : W.Point) :
    (castIsogeny h φ).toPointHom P = castPoint h (φ.toPointHom P) := by
  cases h
  rfl

variable {L M : PeriodPair}
    (g : (curve L).toAffine.Point →+ (curve M).toAffine.Point)
    (hg : ∀ z : ℂ, g (point L z) = point M z)
    {u : ℂ} (hu : u ∉ L.lattice)
    (hM : ∀ z : ℂ, z ∈ M.lattice ↔ z ∈ L.lattice ∨ z + u ∈ L.lattice)

include hg hu hM in
/-- The actual analytic quotient is induced by an algebraic isogeny of
exact degree two, with no point-evaluation hypotheses added. -/
theorem exists_algebraic_isogeny_inducing_of_two_cosets
    (hcard : Nat.card g.ker = 2) :
    ∃ φ : TauCeti.Isogeny (curve L).toAffine (curve M).toAffine,
      φ.degree = 2 ∧ φ.toPointHom = g := by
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
  have hcoeff : curve M = ShortTwoIsogeny.target W.a₄ (L.weierstrassP u) := by
    simpa only [W, curve_a₄, twoQuotientCurve, ShortTwoIsogeny.target] using
      curve_eq_twoQuotientCurve hu hM
  have ht : (veluCurve W Φ).toAffine = (curve M).toAffine := by
    rw [hcoeff, ShortTwoIsogeny.target_eq_veluCurve W
      (curve_a₁ L) (curve_a₂ L) (curve_a₃ L)
      (L.weierstrassP u) he Φ hmem' hcover']
  let φ : TauCeti.Isogeny W (curve M).toAffine :=
    castIsogeny ht (veluIsogeny W Φ)
  have hdegree : φ.degree = 2 := by
    dsimp only [φ]
    rw [castIsogeny_degree, degree_veluIsogeny, hΦcard]
  have hpoint : (φ.toPointHom : W.Point → (curve M).toAffine.Point) = g := by
    apply pointMap_eq_of_two_cosets hu hM hg
    · exact map_zero φ.toPointHom
    · have hk : (veluIsogeny W Φ).toPointHom (point L u) = 0 := by
        apply (ShortTwoIsogeny.toPointHom_veluIsogeny_eq_zero_iff W Φ _).mpr
        change E (point L u) ∈ Φ
        rw [hP]
        exact hmem'
      change (castIsogeny ht (veluIsogeny W Φ)).toPointHom (point L u) = 0
      rw [castIsogeny_toPointHom, hk, map_zero]
    · intro z hz
      have hzL : z ∉ L.lattice := fun h ↦ hz ((hM z).mpr (Or.inl h))
      have hd : L.weierstrassP z ≠ L.weierstrassP u :=
        sub_ne_zero.mp (PeriodPair.weierstrassP_sub_ne_zero_of_two_cosets hu hM hz)
      have hs : W.Nonsingular (L.weierstrassP z) (L.derivWeierstrassP z / 2) :=
        W.equation_iff_nonsingular.mp (equation_weierstrass L z hzL)
      have hsource : point L z = (.some (L.weierstrassP z)
          (L.derivWeierstrassP z / 2) hs : W.Point) := by
        rw [point_of_notMem L z hzL]
        rfl
      have hm : (curve M).toAffine.Nonsingular
          (ShortTwoIsogeny.mapX W.a₄ (L.weierstrassP u) (L.weierstrassP z))
          (ShortTwoIsogeny.mapY W.a₄ (L.weierstrassP u) (L.weierstrassP z)
            (L.derivWeierstrassP z / 2)) := by
        have h := (curve M).toAffine.equation_iff_nonsingular.mp
          (equation_weierstrass M z hz)
        simpa only [W, curve_a₄,
          PeriodPair.weierstrassP_eq_shortTwo_mapX hu hM hz,
          PeriodPair.derivWeierstrassP_div_two_eq_shortTwo_mapY hu hM hz] using h
      have hv : (veluCurve W Φ).toAffine.Nonsingular
          (ShortTwoIsogeny.mapX W.a₄ (L.weierstrassP u) (L.weierstrassP z))
          (ShortTwoIsogeny.mapY W.a₄ (L.weierstrassP u) (L.weierstrassP z)
            (L.derivWeierstrassP z / 2)) := ht.symm ▸ hm
      change (castIsogeny ht (veluIsogeny W Φ)).toPointHom (point L z) = point M z
      rw [castIsogeny_toPointHom, hsource,
        ShortTwoIsogeny.toPointHom_veluIsogeny_some_twoTorsion W
          (curve_a₁ L) (curve_a₂ L) (curve_a₃ L)
          (L.weierstrassP u) he Φ hmem' hcover' hs hd hv,
        castPoint_some ht hv hm]
      simpa only [W, curve_a₄] using
        (point_eq_some_shortTwo_of_two_cosets hu hM hz hm).symm
  exact ⟨φ, hdegree, AddMonoidHom.ext (fun P ↦ congrFun hpoint P)⟩

end Exp7.CM.PeriodCurve
