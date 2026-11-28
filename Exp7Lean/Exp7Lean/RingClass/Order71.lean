import Exp7Lean.ClassGroup.SeventyOne

/-!
# Actual nonmaximal orders in the field of discriminant -71

`order f` is the subring `Z + f*OK71`, realized inside the existing maximal
order rather than as an unrelated abstract ring. Its conductor in `OK71`
is exactly the principal ideal `(f)`. The quadratic presentation and its
discriminant are proved by an explicit coordinate map.

No Dedekind-domain instance is asserted for these nonmaximal orders.
Their ideal class groups can use Mathlib's general invertible-fractional-
ideal definition, with invertibility supplied explicitly.
-/

namespace Exp7.K71Order

open QuadraticAlgebra

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

/-- The actual order `Z + f*OK71`, as a subring of the maximal order. -/
def order (f : ℕ) : Subring (OK 71) where
  carrier := {z | (f : ℤ) ∣ z.im}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' hx hy := by
    simpa using dvd_add hx hy
  neg_mem' hx := by
    simpa using dvd_neg.mpr hx
  mul_mem' {x y} hx hy := by
    change (f : ℤ) ∣ x.re * y.im + x.im * y.re + 1 * x.im * y.im
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left hx _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx _) _)

@[simp] theorem mem_order_iff (f : ℕ) (z : OK 71) :
    z ∈ order f ↔ (f : ℤ) ∣ z.im := Iff.rfl

theorem mem_order_iff_exists (f : ℕ) (z : OK 71) :
    z ∈ order f ↔ ∃ x y : ℤ, z = (x : OK 71) + (f : OK 71) * (y : OK 71) * ω := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨z.re, y, ?_⟩
    ext <;> simp [hy]
  · rintro ⟨x, y, rfl⟩
    simp [mem_order_iff]

theorem intCast_mem_order (f : ℕ) (x : ℤ) : (x : OK 71) ∈ order f := by
  simp

theorem mul_mem_order (f : ℕ) (z : OK 71) : (f : OK 71) * z ∈ order f := by
  simp

@[simp] theorem order_one : order 1 = ⊤ := by
  ext z
  simp

/-- Larger conductors give smaller subrings, with an exact divisibility criterion. -/
theorem order_le_iff_dvd (f g : ℕ) : order f ≤ order g ↔ g ∣ f := by
  constructor
  · intro h
    have hm : (f : OK 71) * ω ∈ order f := mul_mem_order f ω
    have hd : (g : ℤ) ∣ (f : ℤ) := by simpa using h hm
    exact Int.natCast_dvd_natCast.mp hd
  · intro h z hz
    exact (Int.natCast_dvd_natCast.mpr h).trans hz

theorem order_pow_succ_le (n : ℕ) : order (5 ^ (n + 1)) ≤ order (5 ^ n) := by
  rw [order_le_iff_dvd]
  exact pow_dvd_pow 5 (by omega)

theorem order_ne_top {f : ℕ} (hf : 1 < f) : order f ≠ ⊤ := by
  intro h
  have hw : (ω : OK 71) ∈ order f := by rw [h]; trivial
  have hd : (f : ℤ) ∣ 1 := by simpa using hw
  have : f ∣ 1 := by exact_mod_cast hd
  have := Nat.le_of_dvd (by norm_num : 0 < 1) this
  omega

/-- The imaginary coordinate modulo the conductor, as an additive homomorphism. -/
def imMod (f : ℕ) : OK 71 →+ ZMod f where
  toFun z := z.im
  map_zero' := by simp
  map_add' x y := by simp

theorem imMod_surjective (f : ℕ) : Function.Surjective (imMod f) := by
  intro z
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨⟨0, k⟩, rfl⟩

theorem imMod_ker (f : ℕ) : (imMod f).ker = (order f).toAddSubgroup := by
  ext z
  simp [imMod, mem_order_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The additive quotient of the maximal order by the nonmaximal order. -/
noncomputable def additiveQuotientEquiv (f : ℕ) :
    OK 71 ⧸ (order f).toAddSubgroup ≃+ ZMod f :=
  (QuotientAddGroup.quotientAddEquivOfEq (imMod_ker f).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (imMod f) (imMod_surjective f))

theorem order_index (f : ℕ) : (order f).toAddSubgroup.index = f := by
  rw [AddSubgroup.index, Nat.card_congr (additiveQuotientEquiv f).toEquiv, Nat.card_zmod]

/-- The conductor: elements of the maximal order whose every multiple lies in `order f`. -/
def conductorIdeal (f : ℕ) : Ideal (OK 71) where
  carrier := {x | ∀ y : OK 71, x * y ∈ order f}
  zero_mem' := by intro y; simp
  add_mem' hx hy := by
    intro y
    simpa [add_mul] using (order f).add_mem (hx y) (hy y)
  smul_mem' a x hx := by
    intro y
    simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hx (a * y)

@[simp] theorem mem_conductorIdeal_iff (f : ℕ) (x : OK 71) :
    x ∈ conductorIdeal f ↔ ∀ y : OK 71, x * y ∈ order f := Iff.rfl

theorem conductorIdeal_subset_order (f : ℕ) :
    (conductorIdeal f : Set (OK 71)) ⊆ order f := by
  intro x hx
  simpa using hx 1

/-- This is the largest maximal-order ideal contained in the nonmaximal order. -/
theorem ideal_le_conductorIdeal_iff (f : ℕ) (I : Ideal (OK 71)) :
    I ≤ conductorIdeal f ↔ (I : Set (OK 71)) ⊆ order f := by
  constructor
  · intro h x hx
    exact conductorIdeal_subset_order f (h hx)
  · intro h x hx y
    exact h (I.mul_mem_right y hx)

theorem mem_span_conductor_iff (f : ℕ) (x : OK 71) :
    x ∈ Ideal.span {(f : OK 71)} ↔ (f : ℤ) ∣ x.re ∧ (f : ℤ) ∣ x.im := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z, rfl⟩
    constructor <;> simp
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨⟨u, v⟩, ?_⟩
    ext <;> simp [hu, hv]

/-- The actual conductor in `OK71` is precisely `f*OK71`. -/
theorem conductorIdeal_eq_span (f : ℕ) :
    conductorIdeal f = Ideal.span {(f : OK 71)} := by
  ext x
  rw [mem_span_conductor_iff]
  constructor
  · intro hx
    have hi : (f : ℤ) ∣ x.im := by simpa using hx 1
    have hs : (f : ℤ) ∣ x.re + x.im := by simpa using hx ω
    exact ⟨by simpa using dvd_sub hs hi, hi⟩
  · rintro ⟨hr, hi⟩ y
    change (f : ℤ) ∣ x.re * y.im + x.im * y.re + 1 * x.im * y.im
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_left hi _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hi _) _)

/-- The same conductor viewed as an ideal of the smaller order. -/
def conductorInOrder (f : ℕ) : Ideal (order f) :=
  Ideal.comap (order f).subtype (conductorIdeal f)

/-- Modulo the conductor, only the integer real coordinate remains in the smaller order. -/
def realMod (f : ℕ) : order f →+* ZMod f where
  toFun z := z.val.re
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    have hx : (x.val.im : ZMod f) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr x.property
    simp only [Subring.coe_mul, re_mul, Int.cast_add, Int.cast_mul]
    simp [hx]

theorem realMod_surjective (f : ℕ) : Function.Surjective (realMod f) := by
  intro z
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  refine ⟨⟨(k : OK 71), intCast_mem_order f k⟩, ?_⟩
  simp [realMod]

theorem realMod_ker (f : ℕ) : RingHom.ker (realMod f) = conductorInOrder f := by
  ext x
  have hx : (f : ℤ) ∣ x.val.im := x.property
  simp [realMod, conductorInOrder, conductorIdeal_eq_span, mem_span_conductor_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd, hx]

/-- The actual conductor quotient of the nonmaximal order is the integer residue ring. -/
noncomputable def conductorQuotientEquiv (f : ℕ) :
    (order f) ⧸ conductorInOrder f ≃+* ZMod f :=
  (Ideal.quotEquivOfEq (realMod_ker f).symm).trans
    ((realMod f).quotientKerEquivOfSurjective (realMod_surjective f))

theorem conductorQuotient_card (f : ℕ) :
    Nat.card ((order f) ⧸ conductorInOrder f) = f := by
  rw [Nat.card_congr (conductorQuotientEquiv f).toEquiv, Nat.card_zmod]

instance orderDomain (f : ℕ) : IsDomain (order f) := inferInstance

/-- The canonical faithful algebra structure induced by the actual subring inclusion. -/
instance orderAlgebra (f : ℕ) : Algebra (order f) (OK 71) :=
  (order f).subtype.toAlgebra

instance orderFaithfulSMul (f : ℕ) : FaithfulSMul (order f) (OK 71) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective

@[simp] theorem algebraMap_order_apply (f : ℕ) (x : order f) :
    algebraMap (order f) (OK 71) x = x.val := rfl

/-- The maximal order is finite as a module over every displayed order. -/
instance orderFinite (f : ℕ) : Module.Finite (order f) (OK 71) :=
  Module.Finite.of_restrictScalars_finite ℤ (order f) (OK 71)

/-- The usual quadratic presentation of the order, with generator `f*omega`. -/
abbrev model (f : ℕ) := QuadraticAlgebra ℤ (-18 * (f : ℤ) ^ 2) (f : ℤ)

/-- The coordinate map realizing the quadratic presentation inside the maximal order. -/
def modelMap (f : ℕ) : model f →+* OK 71 where
  toFun z := ⟨z.re, (f : ℤ) * z.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [mul_add]
  map_mul' x y := by
    apply QuadraticAlgebra.ext
    · change x.re * y.re + (-18 * (f : ℤ) ^ 2) * x.im * y.im =
        x.re * y.re + aOf 71 * ((f : ℤ) * x.im) * ((f : ℤ) * y.im)
      norm_num [aOf]
      ring
    · change (f : ℤ) * (x.re * y.im + x.im * y.re + (f : ℤ) * x.im * y.im) =
        x.re * ((f : ℤ) * y.im) + ((f : ℤ) * x.im) * y.re +
          1 * ((f : ℤ) * x.im) * ((f : ℤ) * y.im)
      ring

@[simp] theorem modelMap_re (f : ℕ) (z : model f) : (modelMap f z).re = z.re := rfl

@[simp] theorem modelMap_im (f : ℕ) (z : model f) :
    (modelMap f z).im = (f : ℤ) * z.im := rfl

theorem modelMap_injective {f : ℕ} (hf : f ≠ 0) : Function.Injective (modelMap f) := by
  intro x y h
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  change x.re = y.re at hr
  change (f : ℤ) * x.im = (f : ℤ) * y.im at hi
  apply QuadraticAlgebra.ext hr
  exact mul_left_cancel₀ (by exact_mod_cast hf : (f : ℤ) ≠ 0) hi

theorem modelMap_range (f : ℕ) : (modelMap f).range = order f := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact dvd_mul_right _ _
  · rintro ⟨y, hy⟩
    refine ⟨⟨z.re, y⟩, ?_⟩
    ext <;> simp [hy]

/-- The presentation as an isomorphism onto the actual subring. -/
noncomputable def modelEquiv {f : ℕ} (hf : f ≠ 0) : model f ≃+* order f :=
  (RingEquiv.ofBijective (modelMap f).rangeRestrict
    ⟨fun _ _ h => modelMap_injective hf (congrArg Subtype.val h),
      (modelMap f).rangeRestrict_surjective⟩).trans
    (RingEquiv.subringCongr (modelMap_range f))

/-- The discriminant of the displayed integral quadratic basis. -/
theorem model_discriminant (f : ℕ) :
    QuadraticAlgebra.discr (-18 * (f : ℤ) ^ 2) (f : ℤ) = -71 * (f : ℤ) ^ 2 := by
  simp only [QuadraticAlgebra.discr]
  ring

/-- All these orders embed in the same fraction field of the maximal order.
This names the canonical localization algebra, preserving its scalar action. -/
noncomputable abbrev fractionAlgebra (f : ℕ) :
    Algebra (order f) (FractionRing (OK 71)) := inferInstance

@[simp] theorem algebraMap_fraction_apply (f : ℕ) (x : order f) :
    algebraMap (order f) (FractionRing (OK 71)) x =
      algebraMap (OK 71) (FractionRing (OK 71)) x.val := rfl

instance orderFractionScalarTower (f : ℕ) :
    IsScalarTower (order f) (OK 71) (FractionRing (OK 71)) := inferInstance

instance fractionFaithfulSMul (f : ℕ) :
    FaithfulSMul (order f) (FractionRing (OK 71)) := by
  apply (faithfulSMul_iff_algebraMap_injective (order f) (FractionRing (OK 71))).mpr
  intro x y h
  apply Subtype.ext
  exact (IsFractionRing.injective (OK 71) (FractionRing (OK 71))) h

/-- Multiplying numerator and denominator by the conductor puts them in the order. -/
theorem order_isFractionRing {f : ℕ} (hf : f ≠ 0) :
    IsFractionRing (order f) (FractionRing (OK 71)) := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x, y, _, hxy⟩ := IsFractionRing.div_surjective (OK 71) z
  refine ⟨⟨(f : OK 71) * x, mul_mem_order f x⟩,
    ⟨(f : OK 71) * y, mul_mem_order f y⟩, ?_⟩
  change z = algebraMap (OK 71) (FractionRing (OK 71)) ((f : OK 71) * x) /
    algebraMap (OK 71) (FractionRing (OK 71)) ((f : OK 71) * y)
  have hf' : algebraMap (OK 71) (FractionRing (OK 71)) (f : OK 71) ≠ 0 := by
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by exact_mod_cast hf)
  rw [map_mul, map_mul, mul_div_mul_left _ _ hf']
  exact hxy.symm

end Exp7.K71Order
