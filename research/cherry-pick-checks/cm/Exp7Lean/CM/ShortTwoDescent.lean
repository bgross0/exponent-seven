import Exp7Lean.CM.VeluPointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree

/-!
# Base-field two-isogenies and normalized descent data

Candidate: verification is pending the scoped CM CI receipt. The base-field
construction does not assume that the unscaled complex period coefficients
are algebraic. The final identities isolate the arithmetic inputs needed for
a normalized model.
-/

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti

namespace Exp7.CM.ShortTwoIsogeny

section Functoriality

variable {F K : Type*} [Field F] [Field K]

theorem mapX_ringHom (i : F →+* K) (a e x : F) :
    i (mapX a e x) = mapX (i a) (i e) (i x) := by
  simp [mapX, map_ofNat]

theorem mapY_ringHom (i : F →+* K) (a e x y : F) :
    i (mapY a e x y) = mapY (i a) (i e) (i x) (i y) := by
  simp [mapY, map_ofNat]

theorem target_ringHom (i : F →+* K) (a e : F) :
    (target a e).map i = target (i a) (i e) := by
  ext <;> simp [target, map_ofNat]

/-- Both explicit pullbacks survive arbitrary extension of the base field.
This applies to an actual isogeny, not just a rational map on coordinates. -/
theorem mapped_isogeny_coordinates
    {W V : WeierstrassCurve.Affine F}
    (φ : TauCeti.Isogeny W V) (i : F →+* K) (e : F)
    (hx : φ.fieldPullback V.genericX =
      mapX (algebraMap F W.FunctionField W.a₄)
        (algebraMap F W.FunctionField e) W.genericX)
    (hy : φ.fieldPullback V.genericY =
      mapY (algebraMap F W.FunctionField W.a₄)
        (algebraMap F W.FunctionField e) W.genericX W.genericY) :
    (φ.map i).degree = φ.degree ∧
    (φ.map i).fieldPullback (V.map i).genericX =
      mapX (algebraMap K (W.map i).FunctionField (i W.a₄))
        (algebraMap K (W.map i).FunctionField (i e)) (W.map i).genericX ∧
    (φ.map i).fieldPullback (V.map i).genericY =
      mapY (algebraMap K (W.map i).FunctionField (i W.a₄))
        (algebraMap K (W.map i).FunctionField (i e))
        (W.map i).genericX (W.map i).genericY := by
  refine ⟨φ.degree_map i, ?_, ?_⟩
  · calc
      _ = FunctionField.map W i (φ.fieldPullback V.genericX) := by
        rw [← φ.map_fieldPullback_map, FunctionField.map_genericX]
      _ = _ := by
        rw [hx, mapX_ringHom, FunctionField.map_algebraMap,
          FunctionField.map_algebraMap, FunctionField.map_genericX]
  · calc
      _ = FunctionField.map W i (φ.fieldPullback V.genericY) := by
        rw [← φ.map_fieldPullback_map, FunctionField.map_genericY]
      _ = _ := by
        rw [hy, mapY_ringHom, FunctionField.map_algebraMap,
          FunctionField.map_algebraMap, FunctionField.map_genericX,
          FunctionField.map_genericY]

end Functoriality

section RationalKernel

variable {F : Type*} [Field F] [DecidableEq F]

/-- A nonzero point killed by two gives a finite subgroup of exactly two
elements. The construction retains its actual membership predicate. -/
theorem exists_twoPointSubgroup {G : Type*} [AddCommGroup G]
    (T : G) (hne : T ≠ 0) (hTT : T + T = 0) :
    ∃ H : AddSubgroup G, Nat.card H = 2 ∧ T ∈ H ∧
      ∀ P ∈ H, P = 0 ∨ P = T := by
  classical
  have hn : -T = T := by
    calc
      -T = -T + (T + T) := by rw [hTT, add_zero]
      _ = T := by abel
  let H : AddSubgroup G :=
    { carrier := {P | P = 0 ∨ P = T}
      zero_mem' := Or.inl rfl
      add_mem' := by
        intro a b ha hb
        change a = 0 ∨ a = T at ha
        change b = 0 ∨ b = T at hb
        change a + b = 0 ∨ a + b = T
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp [hTT]
      neg_mem' := by
        intro a ha
        change a = 0 ∨ a = T at ha
        change -a = 0 ∨ -a = T
        rcases ha with rfl | rfl <;> simp [hn] }
  let E : Bool ≃ H :=
    { toFun := fun b => if b then ⟨T, Or.inr rfl⟩ else ⟨0, Or.inl rfl⟩
      invFun := fun P => if P.val = 0 then false else true
      left_inv := by intro b; cases b <;> simp [hne]
      right_inv := by
        intro P
        apply Subtype.ext
        have hP : P.val = 0 ∨ P.val = T := P.property
        rcases hP with h | h <;> simp [h, hne] }
  exact ⟨H, by simpa using (Nat.card_congr E).symm, Or.inr rfl,
    fun P hP => hP⟩

/-- A rational root of the short cubic suffices to construct the actual
degree-two Vélu isogeny over the base field, with both pullback formulas. -/
theorem exists_isogeny_of_rational_root
    (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (e : F) (he : e ^ 3 + W.a₄ * e + W.a₆ = 0) :
    ∃ φ : TauCeti.Isogeny W (target W.a₄ e).toAffine,
      φ.degree = 2 ∧
      φ.fieldPullback (target W.a₄ e).toAffine.genericX =
        mapX (algebraMap F W.FunctionField W.a₄)
          (algebraMap F W.FunctionField e) W.genericX ∧
      φ.fieldPullback (target W.a₄ e).toAffine.genericY =
        mapY (algebraMap F W.FunctionField W.a₄)
          (algebraMap F W.FunctionField e) W.genericX W.genericY := by
  have hE : W.Equation e 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simpa [h₁, h₂, h₃] using he.symm
  have hN : W.Nonsingular e 0 := W.equation_iff_nonsingular.mp hE
  have hT : (W⁄F).toAffine.Nonsingular e 0 := W.baseChange_self.symm ▸ hN
  let T : (W⁄F).toAffine.Point := .some e 0 hT
  have hT0 : T ≠ 0 := Point.some_ne_zero hT
  have hTT : T + T = 0 := by
    apply Point.add_self_of_Y_eq
    simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, h₁, h₃]
  obtain ⟨Φ, hcard, hmem, hcover⟩ := exists_twoPointSubgroup T hT0 hTT
  letI : Finite Φ := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  rw [target_eq_veluCurve W h₁ h₂ h₃ e hT Φ hmem hcover]
  refine ⟨veluIsogeny W Φ, ?_, ?_, ?_⟩
  · rw [degree_veluIsogeny, hcard]
  · rw [fieldPullback_veluIsogeny_genericX, veluX_twoTorsion W h₁ h₂ h₃ e hT Φ hmem hcover]
  · rw [fieldPullback_veluIsogeny_genericY, veluY_twoTorsion W h₁ h₂ h₃ e hT Φ hmem hcover]

end RationalKernel

section Normalization

variable {F : Type*} [Field F]

/-- Rescaling commutes with the short Vélu abscissa. -/
theorem mapX_scale (a e x s : F) (hs : s ≠ 0) (hx : x - e ≠ 0) :
    mapX (s ^ 4 * a) (s ^ 2 * e) (s ^ 2 * x) =
      s ^ 2 * mapX a e x := by
  have hd : s ^ 2 * x - s ^ 2 * e ≠ 0 := by
    rw [← mul_sub]
    exact mul_ne_zero (pow_ne_zero _ hs) hx
  unfold mapX
  field_simp [hx, hd] <;> ring

/-- Rescaling commutes with the short Vélu ordinate, with its sign retained. -/
theorem mapY_scale (a e x y s : F) (hs : s ≠ 0) (hx : x - e ≠ 0) :
    mapY (s ^ 4 * a) (s ^ 2 * e) (s ^ 2 * x) (s ^ 3 * y) =
      s ^ 3 * mapY a e x y := by
  have hd : s ^ 2 * x - s ^ 2 * e ≠ 0 := by
    rw [← mul_sub]
    exact mul_ne_zero (pow_ne_zero _ hs) hx
  unfold mapY
  field_simp [hx, hd] <;> ring

/-- A normalized short model with a₄=1 satisfies a quadratic equation
for its a₆ coefficient determined by its j-invariant. The hypothesis is
the denominator-cleared standard j formula, not an algebraicity claim. -/
theorem normalized_b_relation (j b : F)
    (hj : j * (4 + 27 * b ^ 2) = 6912) :
    27 * j * b ^ 2 = 4 * (1728 - j) := by
  linear_combination hj

/-- Eliminating the normalized a₆ coefficient produces a degree-six
polynomial relation for the normalized two-torsion abscissa. -/
theorem normalized_kernel_relation (j b e : F)
    (hj : j * (4 + 27 * b ^ 2) = 6912)
    (he : e ^ 3 + e + b = 0) :
    27 * j * (e ^ 3 + e) ^ 2 = 4 * (1728 - j) := by
  have h : e ^ 3 + e = -b := by linear_combination he
  rw [h, neg_sq]
  exact normalized_b_relation j b hj

end Normalization

end Exp7.CM.ShortTwoIsogeny
