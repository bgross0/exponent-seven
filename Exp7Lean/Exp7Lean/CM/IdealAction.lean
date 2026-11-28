import Exp7Lean.RingClass.NormTwoIndex71

/-!
# Arithmetic action of invertible ideals on actual submodules

The objects here are literal invertible submodules of an ambient fraction
field. Their multiplier ring is the embedded coefficient ring. Multiplying
by the actual norm-two ideal gives a submodule with quotient cardinality two.
Scalar homothety is compared with the existing fractional-ideal class group.
-/

namespace Exp7.CMIdealAction

open scoped nonZeroDivisors TensorProduct Pointwise

noncomputable section

section Multipliers

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-- The ideal quotient of an invertible actual submodule by itself is the
embedded coefficient ring. -/
theorem unitSubmodule_div_self (I : (Submodule R K)ˣ) :
    I.val / I.val = (1 : Submodule R K) := by
  apply le_antisymm
  · have h : (I.val / I.val) * I.val ≤ I.val :=
      Submodule.le_div_iff_mul_le.mp le_rfl
    have h' := mul_le_mul_left h (I⁻¹).val
    simpa [mul_assoc] using h'
  · exact Submodule.le_div_iff_mul_le.mpr (by simp)

/-- Precisely the scalars from the coefficient ring preserve an invertible
submodule. This is an assertion about its actual elements. -/
theorem multiplier_iff (I : (Submodule R K)ˣ) (x : K) :
    (∀ y ∈ I.val, x * y ∈ I.val) ↔ ∃ r : R, algebraMap R K r = x := by
  change x ∈ I.val / I.val ↔ _
  rw [unitSubmodule_div_self, Submodule.mem_one]

/-- The multiplier ring of an actual submodule of a commutative algebra. -/
def multiplierRing (I : Submodule R K) : Subring K where
  carrier := {x | ∀ y ∈ I, x * y ∈ I}
  zero_mem' := by intro y hy; simp
  one_mem' := by intro y hy; simpa using hy
  add_mem' hx hy := by
    intro z hz
    simpa only [add_mul] using I.add_mem (hx z hz) (hy z hz)
  neg_mem' hx := by
    intro z hz
    simpa only [neg_mul] using I.neg_mem (hx z hz)
  mul_mem' {x y} hx hy := by
    intro z hz
    simpa only [mul_assoc] using hx (y * z) (hy z hz)

/-- The actual multiplier ring of any invertible submodule is exactly the
image of the coefficient ring, with no maximal-order hypothesis. -/
theorem multiplierRing_eq_range (I : (Submodule R K)ˣ) :
    multiplierRing I.val = (algebraMap R K).range := by
  ext x
  exact multiplier_iff I x

end Multipliers

section EmbeddedIdealAction

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-- Multiplication by the embedded integral ideal is precisely the usual
ideal scalar action on the actual ambient submodule. -/
theorem integralIdeal_mul_eq_smul (J : Ideal R) (I : Submodule R K) :
    ((J : FractionalIdeal R⁰ K) : Submodule R K) * I = J • I := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    intro a ha b hb
    obtain ⟨r, hr, rfl⟩ := ha
    simpa only [Algebra.linearMap_apply, Algebra.smul_def] using
      (Submodule.smul_mem_smul hr hb : r • b ∈ J • I)
  · rw [Submodule.smul_le]
    intro r hr b hb
    rw [Algebra.smul_def]
    exact Submodule.mul_mem_mul
      (show algebraMap R K r ∈ ((J : FractionalIdeal R⁰ K) : Submodule R K) from
        ⟨r, hr, rfl⟩) hb

/-- The literal ideal-multiplication submodule is contained in the original
submodule. -/
theorem integralIdeal_mul_le (J : Ideal R) (I : Submodule R K) :
    ((J : FractionalIdeal R⁰ K) : Submodule R K) * I ≤ I := by
  rw [integralIdeal_mul_eq_smul]
  exact Submodule.smul_le_right

/-- The internal ideal multiple is the pullback of the literal multiplied
submodule in the ambient field. This identifies the quotient used below. -/
theorem ideal_action_internal (J : Ideal R) (I : Submodule R K) :
    J • (⊤ : Submodule R I) =
      Submodule.comap I.subtype (((J : FractionalIdeal R⁰ K) : Submodule R K) * I) := by
  rw [integralIdeal_mul_eq_smul]
  ext x
  exact Submodule.mem_smul_top_iff J I x

end EmbeddedIdealAction

section QuotientIndex

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Invertible R M]

/-- Reducing an invertible module modulo a maximal ideal preserves the
cardinality of the residue field. The proof uses actual tensor base change. -/
theorem invertible_quotient_card (J : Ideal R) [J.IsMaximal] :
    Nat.card (M ⧸ (J • (⊤ : Submodule R M))) = Nat.card (R ⧸ J) := by
  let := Ideal.Quotient.field J
  have e : Nonempty (((R ⧸ J) ⊗[R] M) ≃ₗ[R ⧸ J] (R ⧸ J)) :=
    Module.Invertible.free_iff_linearEquiv.mp inferInstance
  exact Nat.card_congr ((TensorProduct.quotTensorEquivQuotSMul M J).symm.toEquiv.trans
    e.some.toEquiv)

end QuotientIndex

section Homothety

variable (R K : Type*) [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- Homothety classes of actual invertible fractional ideals in the specified
fraction field. Equality is characterized by scalar equality of their literal
ambient submodules in `latticeClass_eq_iff`. -/
abbrev HomothetyClasses :=
  (FractionalIdeal R⁰ K)ˣ ⧸ (toPrincipalIdeal R K).range

/-- The homothety class of an actual invertible fractional ideal. -/
def latticeClass (I : (FractionalIdeal R⁰ K)ˣ) : HomothetyClasses R K :=
  QuotientGroup.mk' (toPrincipalIdeal R K).range I

/-- The existing actual class group identifies with these literal ideal
homothety classes in any chosen common fraction field. -/
def classGroupEquiv : ClassGroup R ≃* HomothetyClasses R K := ClassGroup.equiv K

variable {R K}

omit [IsDomain R] in
/-- Equality of these quotient objects means actual scalar homothety in the
ambient field, not equality of assigned finite labels. -/
theorem latticeClass_eq_iff (I J : (FractionalIdeal R⁰ K)ˣ) :
    latticeClass R K I = latticeClass R K J ↔
      ∃ a : Kˣ, (a : K) • (I.val : Submodule R K) = (J.val : Submodule R K) := by
  rw [latticeClass, latticeClass, QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨U, ⟨a, rfl⟩, h⟩
    refine ⟨a, ?_⟩
    have h' := congrArg (fun V : (FractionalIdeal R⁰ K)ˣ =>
      (V.val : Submodule R K)) h
    simp only [Units.val_mul, FractionalIdeal.coeToSubmodule_mul,
      coe_toPrincipalIdeal, FractionalIdeal.coeToSubmodule_spanSingleton] at h'
    rwa [mul_comm, Submodule.span_singleton_mul] at h'
  · rintro ⟨a, ha⟩
    refine ⟨toPrincipalIdeal R K a, ⟨a, rfl⟩, ?_⟩
    apply Units.ext
    apply FractionalIdeal.coeToSubmodule_injective
    simpa only [Units.val_mul, FractionalIdeal.coeToSubmodule_mul,
      coe_toPrincipalIdeal, FractionalIdeal.coeToSubmodule_spanSingleton,
      mul_comm (I.val : Submodule R K), Submodule.span_singleton_mul] using ha

@[simp] theorem classGroupEquiv_mk (I : (FractionalIdeal R⁰ K)ˣ) :
    classGroupEquiv R K (ClassGroup.mk K I) = latticeClass R K I := by
  change ClassGroup.equiv K (ClassGroup.mk K I) = _
  rw [ClassGroup.equiv_mk]
  congr 1
  apply Units.ext
  simp

/-- Two actual ideal representatives have equal class-group classes exactly
when one is an actual scalar multiple of the other. -/
theorem classGroup_mk_eq_iff (I J : (FractionalIdeal R⁰ K)ˣ) :
    ClassGroup.mk K I = ClassGroup.mk K J ↔
      ∃ a : Kˣ, (a : K) • (I.val : Submodule R K) = (J.val : Submodule R K) := by
  rw [← (classGroupEquiv R K).injective.eq_iff,
    classGroupEquiv_mk, classGroupEquiv_mk, latticeClass_eq_iff]

/-- The class-group action is multiplication of actual ideals followed by
scalar homothety; its representative formula is proved below. -/
instance : MulAction (ClassGroup R) (HomothetyClasses R K) :=
  MulAction.compHom (HomothetyClasses R K) (classGroupEquiv R K).toMonoidHom

/-- The descended action agrees with literal ideal multiplication. -/
theorem classGroup_mk_smul (I J : (FractionalIdeal R⁰ K)ˣ) :
    ClassGroup.mk K I • latticeClass R K J = latticeClass R K (I * J) := by
  change classGroupEquiv R K (ClassGroup.mk K I) * latticeClass R K J = _
  rw [classGroupEquiv_mk]
  exact (map_mul (QuotientGroup.mk' (toPrincipalIdeal R K).range) I J).symm

/-- Every pair of actual ideal homothety classes is related by a unique
class-group element: this is the arithmetic ideal-class torsor statement. -/
theorem action_simply_transitive (x y : HomothetyClasses R K) :
    ∃! c : ClassGroup R, c • x = y := by
  refine ⟨(classGroupEquiv R K).symm (y * x⁻¹), ?_, ?_⟩
  · change classGroupEquiv R K ((classGroupEquiv R K).symm (y * x⁻¹)) * x = y
    rw [MulEquiv.apply_symm_apply, mul_assoc, inv_mul_cancel, mul_one]
  · intro c hc
    apply (classGroupEquiv R K).injective
    rw [MulEquiv.apply_symm_apply]
    change classGroupEquiv R K c * x = y at hc
    exact eq_mul_inv_iff_mul_eq.mpr hc

end Homothety

section EmbeddingHomothety

variable {K L : Type*} [Field K] [Field L]

/-- A field embedding transports literal scalar multiples of actual sets. -/
theorem embedding_image_smul (e : K →+* L) (a : K) (S : Set K) :
    e '' (a • S) = e a • (e '' S) := by
  change e '' ((fun b : K => a * b) '' S) =
    (fun b : L => e a * b) '' (e '' S)
  rw [Set.image_image, Set.image_image]
  congr 1
  funext b
  exact e.map_mul a b

/-- Homothety of embedded nonzero sets already comes from the original
field: any multiplier is the ratio of one image point to a nonzero source
point. This also applies when the target field is `ℂ`. -/
theorem embedding_homothety_iff (e : K →+* L) (S T : Set K)
    (hS : ∃ b ∈ S, b ≠ 0) :
    (∃ z : Lˣ, (z : L) • (e '' S) = e '' T) ↔
      ∃ a : Kˣ, (a : K) • S = T := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨b, hb, hb0⟩ := hS
    have hbL : e b ≠ 0 := (map_ne_zero e).mpr hb0
    have hzeb : (z : L) * e b ∈ e '' T := by
      rw [← hz]
      exact Set.smul_mem_smul_set ⟨b, hb, rfl⟩
    obtain ⟨c, _, hce⟩ := hzeb
    have hc0 : c ≠ 0 := by
      intro h
      simp only [h, map_zero] at hce
      exact mul_ne_zero z.ne_zero hbL hce.symm
    let a : Kˣ := Units.mk0 (c / b) (div_ne_zero hc0 hb0)
    have hea : e (a : K) = z := by
      change e (c / b) = z
      rw [map_div₀]
      exact (div_eq_iff hbL).mpr hce
    refine ⟨a, e.injective.image_injective ?_⟩
    rw [embedding_image_smul, hea, hz]
  · rintro ⟨a, ha⟩
    refine ⟨Units.map e.toMonoidHom a, ?_⟩
    change e (a : K) • (e '' S) = e '' T
    rw [← embedding_image_smul, ha]

end EmbeddingHomothety

section IdealEmbeddingHomothety

variable {R K L : Type*} [CommRing R] [IsDomain R] [Field K] [Field L]
  [Algebra R K] [IsFractionRing R K]

/-- Two actual invertible ideals have equal class-group classes exactly when
their embedded images are scalar homothetic, even allowing all nonzero
scalars of the larger field. -/
theorem classGroup_eq_iff_embedded_homothety (e : K →+* L)
    (I J : (FractionalIdeal R⁰ K)ˣ) :
    ClassGroup.mk K I = ClassGroup.mk K J ↔
      ∃ z : Lˣ, (z : L) • (e '' (I.val : Set K)) = e '' (J.val : Set K) := by
  have hI : ∃ b ∈ (I.val : Set K), b ≠ 0 := by
    obtain ⟨r, hr, hmem⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger I.ne_zero
    refine ⟨algebraMap R K r, hmem, ?_⟩
    simpa only [map_zero] using (IsFractionRing.injective R K).ne hr
  rw [embedding_homothety_iff e _ _ hI, classGroup_mk_eq_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, congrArg (fun M : Submodule R K => (M : Set K)) ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, SetLike.coe_injective ha⟩

end IdealEmbeddingHomothety

/-- Every invertible ambient submodule has the same quotient index under an
integral maximal ideal as the coefficient ring does. -/
theorem invertible_submodule_step_card {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [FaithfulSMul R K] (J : Ideal R) [J.IsMaximal]
    (I : (Submodule R K)ˣ) :
    Nat.card (I.val ⧸ Submodule.comap I.val.subtype
      (((J : FractionalIdeal R⁰ K) : Submodule R K) * I.val)) = Nat.card (R ⧸ J) := by
  rw [← ideal_action_internal]
  exact invertible_quotient_card J

/-- At every actual conductor order, multiplication by the named ideal above
two has quotient cardinality two on every invertible module. -/
theorem normTwo_quotient_card (f : ℕ) (M : Type*) [AddCommGroup M]
    [Module (K71Order.order f) M] [Module.Invertible (K71Order.order f) M] :
    Nat.card (M ⧸ (K71ClassMap.idealTwo f • (⊤ : Submodule (K71Order.order f) M))) = 2 := by
  let := K71NormTwo.idealTwo_isMaximal f
  rw [invertible_quotient_card, K71NormTwo.idealTwo_quotient_card]

/-- The norm-two step on every actual invertible submodule has exactly two
cosets, with its multiplied submodule represented inside the ambient algebra. -/
theorem normTwo_submodule_step_card (f : ℕ) {K : Type*} [CommRing K]
    [Algebra (K71Order.order f) K] [FaithfulSMul (K71Order.order f) K]
    (I : (Submodule (K71Order.order f) K)ˣ) :
    Nat.card (I.val ⧸ Submodule.comap I.val.subtype
      (((K71ClassMap.idealTwo f : FractionalIdeal (K71Order.order f)⁰ K) :
        Submodule (K71Order.order f) K) * I.val)) = 2 := by
  let := K71NormTwo.idealTwo_isMaximal f
  rw [invertible_submodule_step_card, K71NormTwo.idealTwo_quotient_card]

end

end Exp7.CMIdealAction
