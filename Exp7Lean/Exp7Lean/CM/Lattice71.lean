import Exp7Lean.CM.Embedding71
import Exp7Lean.CM.IdealAction

/-!
# Complex lattices of actual invertible ideals of the conductor orders

The lattice attached to a fractional ideal is its literal image in the
complex plane under the chosen embedding of the common quadratic fraction
field. A fractional denominator proves discreteness. Any nonzero contained
integer proves that its real span is the whole complex plane.

For an invertible ideal, the complex scalars preserving this lattice are
exactly the embedded conductor order. No Dedekind assumption is made for
the nonmaximal orders.
-/

namespace Exp7.K71Lattice

open K71Order K71Complex
open scoped nonZeroDivisors Pointwise

noncomputable section

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

private abbrev K := FractionRing (OK 71)

local instance (f : ℕ) [NeZero f] : IsFractionRing (order f) K :=
  order_isFractionRing (NeZero.ne f)

/-- Compatibility of the actual fraction-field embedding with each order. -/
@[simp] theorem fieldEmbedding_order (f : ℕ) (r : order f) :
    fieldEmbedding (algebraMap (order f) K r) = orderEmbedding f r := by
  rw [algebraMap_fraction_apply, fieldEmbedding_algebraMap, orderEmbedding_apply]

/-- Integer linearity with the canonical localization scalar action. -/
def fieldLinear : K →ₗ[ℤ] ℂ where
  toFun := fieldEmbedding
  map_add' := fieldEmbedding.map_add
  map_smul' n x := map_zsmul fieldEmbedding n x

@[simp] theorem fieldLinear_apply (x : K) : fieldLinear x = fieldEmbedding x := rfl

/-- The literal complex image of an actual fractional ideal. -/
def idealLattice (f : ℕ) (I : FractionalIdeal (order f)⁰ K) : Submodule ℤ ℂ :=
  ((I : Submodule (order f) K).restrictScalars ℤ).map fieldLinear

theorem mem_idealLattice (f : ℕ) (I : FractionalIdeal (order f)⁰ K) (z : ℂ) :
    z ∈ idealLattice f I ↔ ∃ x ∈ I, fieldEmbedding x = z := Iff.rfl

theorem coe_idealLattice (f : ℕ) (I : FractionalIdeal (order f)⁰ K) :
    (idealLattice f I : Set ℂ) = fieldEmbedding '' (I : Set K) := rfl

/-- The actual injective integer-linear map from the fractional ideal to the
complex plane. Its range is the associated lattice. -/
def idealEmbedding (f : ℕ) (I : FractionalIdeal (order f)⁰ K) : I →ₗ[ℤ] ℂ :=
  fieldLinear.comp
    ((I : Submodule (order f) K).restrictScalars ℤ).subtype

@[simp] theorem idealEmbedding_apply (f : ℕ) (I : FractionalIdeal (order f)⁰ K)
    (x : I) : idealEmbedding f I x = fieldEmbedding x.val := rfl

theorem idealEmbedding_injective (f : ℕ) (I : FractionalIdeal (order f)⁰ K) :
    Function.Injective (idealEmbedding f I) :=
  fieldEmbedding_injective.comp Subtype.val_injective

theorem idealEmbedding_range (f : ℕ) (I : FractionalIdeal (order f)⁰ K) :
    (idealEmbedding f I).range = idealLattice f I := by
  ext z
  simp only [LinearMap.mem_range, mem_idealLattice, idealEmbedding_apply]
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨x, hx⟩, h⟩

/-- The ideal and its embedded lattice are the same integer module. -/
def idealEquivLattice (f : ℕ) (I : FractionalIdeal (order f)⁰ K) :
    I ≃ₗ[ℤ] idealLattice f I :=
  Submodule.equivMapOfInjective fieldLinear
    fieldEmbedding_injective ((I : Submodule (order f) K).restrictScalars ℤ)

/-- Clearing a fractional denominator puts the entire complex image in the
inverse image of the discrete order lattice. -/
instance idealLattice_discrete (f : ℕ) [NeZero f]
    (I : FractionalIdeal (order f)⁰ K) : DiscreteTopology (idealLattice f I) := by
  let := order_isFractionRing (NeZero.ne f)
  obtain ⟨d, hd, hden⟩ := I.isFractional
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hdc : orderEmbedding f d ≠ 0 :=
    (map_ne_zero_iff _ (orderEmbedding_injective f)).mpr hd0
  let : DiscreteTopology (orderLattice f : Set ℂ) := orderLattice_discrete f
  have hpre : DiscreteTopology
      ((fun z : ℂ => orderEmbedding f d * z) ⁻¹' (orderLattice f : Set ℂ)) :=
    DiscreteTopology.preimage_of_continuous_injective _
      (continuous_const.mul continuous_id) (mul_right_injective₀ hdc)
  refine DiscreteTopology.of_subset hpre ?_
  rintro z ⟨x, hx, rfl⟩
  obtain ⟨r, hr⟩ := hden x hx
  refine ⟨r, ?_⟩
  change orderEmbedding f r = orderEmbedding f d * fieldEmbedding x
  have h := congrArg fieldEmbedding hr
  simpa only [Algebra.smul_def, map_mul, fieldEmbedding_order] using h

/-- A nonzero fractional ideal has full real span in the complex plane. -/
theorem idealLattice_span_top (f : ℕ) [NeZero f]
    (I : FractionalIdeal (order f)⁰ K) (hI : I ≠ 0) :
    Submodule.span ℝ (idealLattice f I : Set ℂ) = ⊤ := by
  let := order_isFractionRing (NeZero.ne f)
  obtain ⟨b, hb, hbI⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hI
  have hbc : orderEmbedding f b ≠ 0 :=
    (map_ne_zero_iff _ (orderEmbedding_injective f)).mpr hb
  let e : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ (orderEmbedding f b)
  have he : Function.Surjective e := by
    intro z
    refine ⟨(orderEmbedding f b)⁻¹ * z, ?_⟩
    change orderEmbedding f b * ((orderEmbedding f b)⁻¹ * z) = z
    rw [← mul_assoc, mul_inv_cancel₀ hbc, one_mul]
  have hmap : (Submodule.span ℝ (orderLattice f : Set ℂ)).map e ≤
      Submodule.span ℝ (idealLattice f I : Set ℂ) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨algebraMap (order f) K r * algebraMap (order f) K b, ?_, ?_⟩
    · change algebraMap (order f) K r * algebraMap (order f) K b ∈
        (I : Submodule (order f) K)
      simpa only [Algebra.smul_def] using (I : Submodule (order f) K).smul_mem r hbI
    · change fieldEmbedding (algebraMap (order f) K r * algebraMap (order f) K b) =
        orderEmbedding f b * orderEmbedding f r
      rw [map_mul, fieldEmbedding_order, fieldEmbedding_order, mul_comm]
  rw [IsZLattice.span_top, Submodule.map_top, LinearMap.range_eq_top.mpr he] at hmap
  exact top_unique hmap

theorem idealLattice_full (f : ℕ) [NeZero f]
    (I : FractionalIdeal (order f)⁰ K) (hI : I ≠ 0) :
    IsZLattice ℝ (idealLattice f I) :=
  ⟨idealLattice_span_top f I hI⟩

instance unitIdealLattice_full (f : ℕ) [NeZero f]
    (U : (FractionalIdeal (order f)⁰ K)ˣ) :
    IsZLattice ℝ (idealLattice f U.val) := by
  let := order_isFractionRing (NeZero.ne f)
  exact idealLattice_full f U.val U.ne_zero

/-- Any complex scalar preserving a nonzero ideal lattice is already in the
chosen image of the quadratic fraction field. -/
theorem multiplier_mem_field (f : ℕ) [NeZero f]
    (I : FractionalIdeal (order f)⁰ K) (hI : I ≠ 0) (z : ℂ)
    (hz : ∀ w ∈ idealLattice f I, z * w ∈ idealLattice f I) :
    ∃ a : K, fieldEmbedding a = z := by
  let := order_isFractionRing (NeZero.ne f)
  obtain ⟨b, hb, hbI⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hI
  have hbc : orderEmbedding f b ≠ 0 :=
    (map_ne_zero_iff _ (orderEmbedding_injective f)).mpr hb
  obtain ⟨a, _, ha⟩ := hz (orderEmbedding f b)
    ⟨algebraMap (order f) K b, hbI, fieldEmbedding_order f b⟩
  refine ⟨a / algebraMap (order f) K b, ?_⟩
  rw [map_div₀, fieldEmbedding_order]
  exact (div_eq_iff hbc).mpr ha

/-- Precisely the actual order scalars preserve the complex lattice of an
invertible fractional ideal. This includes arbitrary complex multipliers,
not merely those assumed to lie in the quadratic field. -/
theorem multiplier_iff (f : ℕ) [NeZero f]
    (U : (FractionalIdeal (order f)⁰ K)ˣ) (z : ℂ) :
    (∀ w ∈ idealLattice f U.val, z * w ∈ idealLattice f U.val) ↔
      ∃ r : order f, orderEmbedding f r = z := by
  let := order_isFractionRing (NeZero.ne f)
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := multiplier_mem_field f U.val U.ne_zero z hz
    have hmul : ∀ y ∈ (FractionalIdeal.unitsMulEquivSubmodule U).val,
        a * y ∈ (FractionalIdeal.unitsMulEquivSubmodule U).val := by
      intro y hy
      obtain ⟨x, hx, heq⟩ := hz (fieldEmbedding y) ⟨y, hy, rfl⟩
      have hxy : x = a * y := fieldEmbedding_injective (by simpa [ha] using heq)
      change a * y ∈ U.val
      exact hxy ▸ hx
    obtain ⟨r, hr⟩ := (CMIdealAction.multiplier_iff
      (FractionalIdeal.unitsMulEquivSubmodule U) a).mp hmul
    refine ⟨r, ?_⟩
    rw [← fieldEmbedding_order, hr, ha]
  · rintro ⟨r, rfl⟩ w ⟨x, hx, rfl⟩
    refine ⟨algebraMap (order f) K r * x, ?_, ?_⟩
    · change algebraMap (order f) K r * x ∈ (U.val : Submodule (order f) K)
      simpa only [Algebra.smul_def] using
        (U.val : Submodule (order f) K).smul_mem r hx
    · change fieldEmbedding (algebraMap (order f) K r * x) =
        orderEmbedding f r * fieldEmbedding x
      rw [map_mul, fieldEmbedding_order]

/-- Equality of the actual complex multiplier subring with the embedded
nonmaximal order. -/
theorem multiplierRing_eq_range (f : ℕ) [NeZero f]
    (U : (FractionalIdeal (order f)⁰ K)ˣ) :
    CMIdealAction.multiplierRing (idealLattice f U.val) =
      (orderEmbedding f).toRingHom.range := by
  ext z
  exact multiplier_iff f U z

/-- Equality in the actual fractional-ideal class group is equivalent to
complex homothety of the associated literal full lattices. -/
theorem classGroup_eq_iff_homothetic (f : ℕ) [NeZero f]
    (U V : (FractionalIdeal (order f)⁰ K)ˣ) :
    ClassGroup.mk K U = ClassGroup.mk K V ↔
      ∃ z : ℂˣ, (z : ℂ) • (idealLattice f U.val : Set ℂ) =
        (idealLattice f V.val : Set ℂ) := by
  let := order_isFractionRing (NeZero.ne f)
  simp only [coe_idealLattice]
  exact CMIdealAction.classGroup_eq_iff_embedded_homothety fieldEmbedding U V

end

end Exp7.K71Lattice
