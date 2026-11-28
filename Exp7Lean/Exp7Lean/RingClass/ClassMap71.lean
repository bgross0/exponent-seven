import Exp7Lean.RingClass.Order71
import Exp7Lean.ClassGroup.SeventyOne

/-!
# Extension of actual ring-class groups to the maximal order

For every odd conductor `f`, the ideal `(2,f*omega)` of `order f` is explicitly
invertible. Its class extends to the chosen generator of `ClassGroup (OK 71)`.
Consequently the actual class-group extension map is surjective.
Base change on Picard groups is also surjective and is proved compatible
with the class-group extension through the class-group/Picard equivalence.

The construction uses Mathlib's class group of invertible fractional ideals,
which is defined for every domain. No Dedekind-domain instance is assumed for
the nonmaximal order, and no kernel cardinality is asserted here.
-/

namespace Exp7.K71ClassMap

open QuadraticAlgebra K71Order
open scoped nonZeroDivisors

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

/-- The integral quadratic generator of the actual order of conductor `f`. -/
def beta (f : ℕ) : order f := ⟨(f : OK 71) * ω, mul_mem_order f ω⟩

@[simp] theorem coe_beta (f : ℕ) : (beta f : OK 71) = (f : OK 71) * ω := rfl

/-- The ideal above two selected by the root zero. -/
def idealTwo (f : ℕ) : Ideal (order f) := Ideal.span {2, beta f}

/-- The conjugate ideal above two. -/
def idealTwoBar (f : ℕ) : Ideal (order f) :=
  Ideal.span {2, (f : order f) - beta f}

theorem beta_mul_conjugate (f : ℕ) :
    beta f * ((f : order f) - beta f) = 18 * (f : order f) ^ 2 := by
  apply Subtype.ext
  change ((f : OK 71) * ω) * ((f : OK 71) - (f : OK 71) * ω) =
    18 * (f : OK 71) ^ 2
  ext <;> norm_num [pow_two, aOf]
  ring

/-- An explicit ideal identity proving invertibility at every odd conductor. -/
theorem idealTwo_mul_bar {f : ℕ} (hf : Odd f) :
    idealTwo f * idealTwoBar f = Ideal.span {(2 : order f)} := by
  rcases hf with ⟨k, hk⟩
  have hk' : (f : order f) = 2 * (k : order f) + 1 := by exact_mod_cast hk
  unfold idealTwo idealTwoBar
  rw [Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases hx with rfl | rfl | rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · rw [beta_mul_conjugate]
      exact ⟨9 * (f : order f) ^ 2, by ring⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have key : (2 : order f) =
        -(k : order f) * (2 * 2) +
          (2 * ((f : order f) - beta f) + beta f * 2) := by
      linear_combination -2 * hk'
    have hmem : -(k : order f) * (2 * 2) +
        (2 * ((f : order f) - beta f) + beta f * 2) ∈
          Ideal.span {(2 : order f) * 2, 2 * ((f : order f) - beta f),
            beta f * 2, beta f * ((f : order f) - beta f)} := by
      apply Ideal.add_mem
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    rwa [← key] at hmem

/-- The displayed integral ideal is a unit among fractional ideals; this is
proved explicitly and does not use a Dedekind-domain instance. -/
theorem idealTwo_isUnit {f : ℕ} (hf : Odd f) :
    IsUnit (idealTwo f : FractionalIdeal (order f)⁰ (FractionRing (order f))) := by
  apply isUnit_of_mul_isUnit_left (y :=
    (idealTwoBar f : FractionalIdeal (order f)⁰ (FractionRing (order f))))
  rw [← FractionalIdeal.coeIdeal_mul, idealTwo_mul_bar hf,
    FractionalIdeal.coeIdeal_span_singleton]
  refine ⟨toPrincipalIdeal (order f) (FractionRing (order f))
    (Units.mk0 (algebraMap (order f) (FractionRing (order f)) 2) ?_), ?_⟩
  · norm_num
  · simp

/-- The invertible fractional ideal represented by `(2,f*omega)`. -/
noncomputable def twoIdealUnit (f : ℕ) (hf : Odd f) :
    (FractionalIdeal (order f)⁰ (FractionRing (order f)))ˣ :=
  (idealTwo_isUnit hf).unit

@[simp] theorem coe_twoIdealUnit (f : ℕ) (hf : Odd f) :
    (twoIdealUnit f hf : FractionalIdeal (order f)⁰ (FractionRing (order f))) =
      idealTwo f := (idealTwo_isUnit hf).unit_spec

/-- The selected class in the actual nonmaximal-order class group. -/
noncomputable def twoClass (f : ℕ) (hf : Odd f) : ClassGroup (order f) :=
  ClassGroup.mk (FractionRing (order f)) (twoIdealUnit f hf)

/-- Extension along the actual order inclusion. -/
noncomputable def extend (f : ℕ) : ClassGroup (order f) →* ClassGroup (OK 71) :=
  ClassGroup.map (order f).subtype (order f).subtype_injective

/-- The selected ideal extends to the norm-two ideal in the maximal order. -/
theorem idealTwo_map {f : ℕ} (hf : Odd f) :
    (idealTwo f).map (order f).subtype = idealI 71 2 0 := by
  rcases hf with ⟨k, hk⟩
  have hk' : (f : OK 71) = 2 * (k : OK 71) + 1 := by exact_mod_cast hk
  unfold idealTwo idealI
  rw [Ideal.map_span, Set.image_pair]
  simp only [map_ofNat, Subring.subtype_apply, coe_beta, Int.cast_zero, sub_zero]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · have key : (ω : OK 71) =
          (f : OK 71) * ω - ((k : OK 71) * ω) * 2 := by
        linear_combination -ω * hk'
      have hmem : (f : OK 71) * ω - ((k : OK 71) * ω) * 2 ∈
          Ideal.span {(2 : OK 71), (f : OK 71) * ω} :=
        Ideal.sub_mem _ (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      rwa [← key] at hmem

set_option backward.isDefEq.respectTransparency false in
/-- The actual extension sends the selected order class to the proved generator. -/
theorem extend_twoClass (f : ℕ) (hf : Odd f) :
    extend f (twoClass f hf) = K71.twoClass := by
  unfold extend twoClass
  rw [← ClassGroup.Quot_mk_eq_mk]
  erw [ClassGroup.map_quotientMk]
  unfold K71.twoClass classOf
  rw [ClassGroup.mk0_eq_quotientMk]
  congr 1
  apply Units.ext
  simp only [Units.coe_map, coe_twoIdealUnit, FractionalIdeal.coe_mk0]
  change (idealTwo f : FractionalIdeal (order f)⁰ (FractionRing (order f))).extended
      (FractionRing (OK 71))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
        (order f).subtype (order f).subtype_injective) = _
  rw [FractionalIdeal.extended_coeIdeal_eq_map, idealTwo_map hf]

/-- Every maximal-order class lifts to the actual class group of any odd order. -/
theorem extend_surjective (f : ℕ) (hf : Odd f) : Function.Surjective (extend f) := by
  intro c
  have hc : c ∈ Subgroup.zpowers K71.twoClass := by
    rw [K71.twoClass_generates]
    trivial
  obtain ⟨n, hn⟩ := hc
  refine ⟨twoClass f hf ^ n, ?_⟩
  rw [map_zpow, extend_twoClass]
  exact hn

/-- Class-group transition maps follow the actual order inclusions. -/
noncomputable def transition {f g : ℕ} (h : f ∣ g) :
    ClassGroup (order g) →* ClassGroup (order f) :=
  ClassGroup.map (Subring.inclusion ((order_le_iff_dvd g f).mpr h))
    (Subring.inclusion_injective _)

/-- Extension to the maximal order commutes with every transition. -/
theorem extend_transition {f g : ℕ} (h : f ∣ g) (c : ClassGroup (order g)) :
    extend f (transition h c) = extend g c := by
  have he : (order f).subtype.comp
      (Subring.inclusion ((order_le_iff_dvd g f).mpr h)) = (order g).subtype := by
    ext x <;> rfl
  simpa only [extend, transition, he] using
    (ClassGroup.map_map (Subring.inclusion ((order_le_iff_dvd g f).mpr h))
      (Subring.inclusion_injective _) (order f).subtype (order f).subtype_injective c)

/-- In particular the extension map is onto at every five-power conductor. -/
theorem extend_five_power_surjective (n : ℕ) :
    Function.Surjective (extend (5 ^ n)) :=
  extend_surjective (5 ^ n) ((by decide : Odd 5).pow (n := n))

section PicardBaseChange

open scoped TensorProduct

variable {R A K : Type*} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
  [Field K] [Algebra R K] [Algebra A K] [IsScalarTower R A K]
  [IsFractionRing R K] [FaithfulSMul A K]

/-- Multiplication after base change of an invertible fractional module is
injective. No flatness of the extension ring `A` over `R` is required. -/
theorem invertible_baseChange_injective (I : (Submodule R K)ˣ) :
    Function.Injective (I.val.subtype.liftBaseChange A) := by
  let : Module.Flat R K := IsLocalization.flat K R⁰
  let f : A →ₗ[R] K := (IsScalarTower.toAlgHom R A K).toLinearMap
  have hf : Function.Injective f := FaithfulSMul.algebraMap_injective A K
  have h₁ := Module.Flat.rTensor_preserves_injective_linearMap (M := I.val) f hf
  have h₂ := Module.Flat.lTensor_preserves_injective_linearMap (M := K)
    I.val.subtype I.val.subtype_injective
  have h₃ := (IsLocalization.bijective_linearMap_mul' R⁰ K).1
  have he : (I.val.subtype.liftBaseChange A).restrictScalars R =
      (LinearMap.mul' R K).comp ((I.val.subtype.lTensor K).comp (f.rTensor I.val)) := by
    ext a i
    simp [f, Algebra.smul_def]
  change Function.Injective ((I.val.subtype.liftBaseChange A).restrictScalars R)
  rw [he]
  exact h₃.comp (h₂.comp h₁)

/-- Base change of an invertible module inside the common fraction field is
the actual extended submodule, via multiplication. -/
noncomputable def invertible_baseChange_equiv (I : (Submodule R K)ˣ) :
    A ⊗[R] I.val ≃ₗ[A] Submodule.span A (I.val : Set K) :=
  (LinearEquiv.ofInjective (I.val.subtype.liftBaseChange A)
    (invertible_baseChange_injective I)).trans
      (LinearEquiv.ofEq _ _
        (by rw [LinearMap.range_liftBaseChange, Submodule.range_subtype]))

/-- A proved span identity identifies the actual Picard base-change map. -/
theorem pic_map_unitsToPic_of_span (I : (Submodule R K)ˣ) (J : (Submodule A K)ˣ)
    (h : Submodule.span A (I.val : Set K) = J.val) :
    CommRing.Pic.mapAlgebra R A (Submodule.unitsToPic R K I) =
      Submodule.unitsToPic A K J := by
  apply CommRing.Pic.mk_eq_mk_iff.mpr
  exact ⟨(TensorProduct.AlgebraTensorModule.congr (.refl A A)
    (Submodule.unitsToPicEquiv I)).trans
      ((invertible_baseChange_equiv I).trans (LinearEquiv.ofEq _ _ h))⟩

end PicardBaseChange

/-- The class-group/Picard equivalence on an actual fractional-ideal representative. -/
theorem equivPic_mk {R : Type*} [CommRing R] [IsDomain R]
    (I : (FractionalIdeal R⁰ (FractionRing R))ˣ) :
    ClassGroup.equivPic R (ClassGroup.mk (FractionRing R) I) =
      Submodule.unitsToPic R (FractionRing R) (FractionalIdeal.unitsMulEquivSubmodule I) := by
  rw [← ClassGroup.Quot_mk_eq_mk]
  rfl

/-- Changing the ambient fraction field preserves the represented invertible module. -/
theorem unitsToPic_mapEquiv {R K L : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (g : K ≃ₐ[R] L) (I : (FractionalIdeal R⁰ K)ˣ) :
    Submodule.unitsToPic R L (FractionalIdeal.unitsMulEquivSubmodule
      (Units.map (FractionalIdeal.mapEquiv g).toMonoidHom I)) =
    Submodule.unitsToPic R K (FractionalIdeal.unitsMulEquivSubmodule I) := by
  apply CommRing.Pic.mk_eq_mk_iff.mpr
  exact ⟨(Submodule.equivMapOfInjective g.toLinearMap g.injective
    (I.val : Submodule R K)).symm⟩

/-- Representative compatibility for any chosen fraction field, including the
common fraction field used for the actual nonmaximal and maximal orders. -/
theorem equivPic_mk_of_fractionRing {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (I : (FractionalIdeal R⁰ K)ˣ) :
    ClassGroup.equivPic R (ClassGroup.mk K I) =
      Submodule.unitsToPic R K (FractionalIdeal.unitsMulEquivSubmodule I) := by
  rw [ClassGroup.mk_def]
  change Submodule.unitsToPic R (FractionRing R) (FractionalIdeal.unitsMulEquivSubmodule
    (Units.map (FractionalIdeal.canonicalEquiv R⁰ K (FractionRing R)).toMonoidHom I)) = _
  unfold FractionalIdeal.canonicalEquiv
  exact unitsToPic_mapEquiv _ I

section Naturality

variable {R A K : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
  [Algebra R A] [Module.IsTorsionFree R A] [Field K]
  [Algebra R K] [Algebra A K] [IsScalarTower R A K]
  [IsFractionRing R K] [IsFractionRing A K]

/-- Canonical transport to the common fraction field followed by scalar span
is exactly the actual extension of a fractional ideal. -/
theorem canonical_span_eq_extended (I : FractionalIdeal R⁰ (FractionRing R)) :
    Submodule.span A ((FractionalIdeal.canonicalEquiv R⁰ (FractionRing R) K I :
      FractionalIdeal R⁰ K) : Set K) =
    ((FractionalIdeal.extendedHom K A I) : Submodule A K) := by
  have hm : IsLocalization.map (M := R⁰) (T := R⁰) (S := FractionRing R)
      K (RingHom.id R) (fun _ h => h) =
      IsLocalization.map (S := FractionRing R) K (algebraMap R A)
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
          (algebraMap R A) (FaithfulSMul.algebraMap_injective R A)) := by
    apply IsLocalization.ringHom_ext R⁰
    ext x
    simp only [RingHom.coe_comp, Function.comp_apply]
    erw [IsLocalization.map_eq, IsLocalization.map_eq]
    exact IsScalarTower.algebraMap_apply R A K x
  rw [FractionalIdeal.extendedHom'_apply,
    FractionalIdeal.coeToSubmodule_extended_eq_span]
  congr 1
  ext x
  change (x ∈ FractionalIdeal.canonicalEquiv R⁰ (FractionRing R) K I) ↔ _
  simp only [FractionalIdeal.mem_canonicalEquiv_apply, Set.mem_image]
  rw [hm]
  rfl

end Naturality

/-- The class-group/Picard square commutes for an inclusion of domains sharing
the same fraction field. The two extension maps are compared by a proved
tensor-module isomorphism rather than treated as definitionally equal. -/
theorem equivPic_extendedHom {R A : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Algebra R A] [Module.IsTorsionFree R A]
    [IsFractionRing R (FractionRing A)] (c : ClassGroup R) :
    ClassGroup.equivPic A (ClassGroup.extendedHom R A c) =
      CommRing.Pic.mapAlgebra R A (ClassGroup.equivPic R c) := by
  refine ClassGroup.induction (FractionRing R) (fun I => ?_) c
  rw [ClassGroup.extendedHom_mk, equivPic_mk, equivPic_mk]
  let U : (FractionalIdeal R⁰ (FractionRing A))ˣ := Units.map
    (FractionalIdeal.canonicalEquiv R⁰ (FractionRing R) (FractionRing A)).toMonoidHom I
  let V : (FractionalIdeal A⁰ (FractionRing A))ˣ :=
    Units.map (FractionalIdeal.extendedHom (FractionRing A) A).toMonoidHom I
  have hs : Submodule.unitsToPic R (FractionRing A) (FractionalIdeal.unitsMulEquivSubmodule U) =
      Submodule.unitsToPic R (FractionRing R) (FractionalIdeal.unitsMulEquivSubmodule I) := by
    dsimp only [U]
    unfold FractionalIdeal.canonicalEquiv
    exact unitsToPic_mapEquiv _ I
  have hspan : Submodule.span A
      ((FractionalIdeal.unitsMulEquivSubmodule U).val : Set (FractionRing A)) =
        (FractionalIdeal.unitsMulEquivSubmodule V).val := by
    exact canonical_span_eq_extended I.val
  have hp := pic_map_unitsToPic_of_span
    (FractionalIdeal.unitsMulEquivSubmodule U) (FractionalIdeal.unitsMulEquivSubmodule V) hspan
  rw [hs] at hp
  exact hp.symm

/-- The actual nonmaximal-order class-group extension agrees, under the proved
equivalences, with actual Picard base change. -/
theorem equivPic_extend (f : ℕ) (hf : f ≠ 0) (c : ClassGroup (order f)) :
    ClassGroup.equivPic (OK 71) (extend f c) =
      CommRing.Pic.mapAlgebra (order f) (OK 71) (ClassGroup.equivPic (order f) c) := by
  let : IsFractionRing (order f) (FractionRing (OK 71)) := order_isFractionRing hf
  exact equivPic_extendedHom c

/-- An actual integral ideal and its explicitly invertible fractional-ideal
representative are the same module under the fraction-field embedding. -/
noncomputable def idealEquivFractionalUnit {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (I : Ideal R) (U : (FractionalIdeal R⁰ K)ˣ)
    (h : (U : FractionalIdeal R⁰ K) = I) :
    I ≃ₗ[R] (FractionalIdeal.unitsMulEquivSubmodule U).val :=
  (Submodule.equivMapOfInjective (Algebra.linearMap R K)
    (IsFractionRing.injective R K) I).trans (LinearEquiv.ofEq _ _ (by
      change Submodule.map (Algebra.linearMap R K) I = (U.val : Submodule R K)
      rw [h]
      rfl))

/-- The chosen maximal-order Picard class lifts along actual base change.
The proof uses the tensor-to-extended-ideal isomorphism, so no unproved
naturality identification between the class-group and Picard maps is used. -/
theorem pic_generator_lifts (f : ℕ) (hf : Odd f) :
    ∃ c : CommRing.Pic (order f),
      CommRing.Pic.mapAlgebra (order f) (OK 71) c =
        ClassGroup.equivPic (OK 71) K71.twoClass := by
  let K := FractionRing (OK 71)
  have hf0 : f ≠ 0 := by
    rcases hf with ⟨k, hk⟩
    omega
  let : IsFractionRing (order f) K := order_isFractionRing hf0
  let U : (FractionalIdeal (order f)⁰ K)ˣ :=
    Units.map (FractionalIdeal.canonicalEquiv (order f)⁰ (FractionRing (order f)) K).toMonoidHom
      (twoIdealUnit f hf)
  let V : (FractionalIdeal (OK 71)⁰ K)ˣ := FractionalIdeal.mk0 K
    ⟨idealI 71 2 0,
      mem_nonZeroDivisors_of_ne_zero (idealI_ne_bot (q := 71) (by norm_num : 2 ≠ 0) 0)⟩
  let S : (Submodule (order f) K)ˣ := FractionalIdeal.unitsMulEquivSubmodule U
  let T : (Submodule (OK 71) K)ˣ := FractionalIdeal.unitsMulEquivSubmodule V
  have hU : (U : FractionalIdeal (order f)⁰ K) = idealTwo f := by
    change FractionalIdeal.canonicalEquiv (order f)⁰ (FractionRing (order f)) K
      (twoIdealUnit f hf : FractionalIdeal (order f)⁰ (FractionRing (order f))) = _
    rw [coe_twoIdealUnit, FractionalIdeal.canonicalEquiv_coeIdeal]
  have hspan : Submodule.span (OK 71) (S.val : Set K) = T.val := by
    have hs := FractionalIdeal.coeToSubmodule_extendedHom_eq_span K (OK 71) U.val
    calc
      Submodule.span (OK 71) (S.val : Set K) =
          ((FractionalIdeal.extendedHom K (OK 71) U.val) : Submodule (OK 71) K) := by
        change Submodule.span (OK 71) (U.val : Set K) = _
        simpa only [Algebra.algebraMap_self, RingHom.coe_id, Set.image_id] using hs.symm
      _ = T.val := by
        rw [hU, FractionalIdeal.extendedHom_coeIdeal_eq_map]
        change ((Ideal.map (order f).subtype (idealTwo f) :
          FractionalIdeal (OK 71)⁰ K) : Submodule (OK 71) K) =
            ((idealI 71 2 0 : FractionalIdeal (OK 71)⁰ K) : Submodule (OK 71) K)
        rw [idealTwo_map hf]
  refine ⟨Submodule.unitsToPic (order f) K S, ?_⟩
  rw [pic_map_unitsToPic_of_span S T hspan]
  exact (equivPic_mk V).symm

/-- Actual Picard base change to the maximal order is surjective for every
odd conductor. This is the surjectivity required for the relative Picard
kernel's cardinality formula. -/
theorem pic_extend_surjective (f : ℕ) (hf : Odd f) :
    Function.Surjective (CommRing.Pic.mapAlgebra (order f) (OK 71)) := by
  intro c
  obtain ⟨d, rfl⟩ := (ClassGroup.equivPic (OK 71)).surjective c
  have hd : d ∈ Subgroup.zpowers K71.twoClass := by
    rw [K71.twoClass_generates]
    trivial
  obtain ⟨n, rfl⟩ := hd
  obtain ⟨b, hb⟩ := pic_generator_lifts f hf
  refine ⟨b ^ n, ?_⟩
  rw [map_zpow, hb, map_zpow]

/-- The actual Picard extension is onto at all five-power conductors. -/
theorem pic_extend_five_power_surjective (n : ℕ) :
    Function.Surjective (CommRing.Pic.mapAlgebra (order (5 ^ n)) (OK 71)) :=
  pic_extend_surjective (5 ^ n) ((by decide : Odd 5).pow (n := n))

end Exp7.K71ClassMap
