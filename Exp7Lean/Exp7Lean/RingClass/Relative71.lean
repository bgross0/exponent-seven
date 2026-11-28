import Exp7Lean.RingClass.Order71

/-!
# The relative Picard kernel for the actual orders of discriminant -71

The maximal order has only the units `1` and `-1`. Both already belong to
every conductor order. Consequently the existing relative Picard exact
sequence identifies its kernel with actual invertible submodules of the
maximal order, without a further quotient by global units.

Every such invertible submodule contains the actual conductor. These
statements prepare the finite conductor-quotient calculation; no finite
kernel cardinality or CM identification is assumed here.
-/

namespace Exp7.K71Relative

open QuadraticAlgebra K71Order

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

/-- All units of the actual maximal order are the two rational units. -/
theorem isUnit_iff_eq_one_or_neg_one (z : OK 71) :
    IsUnit z ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro hz
    have hu : IsUnit (QuadraticAlgebra.norm z) :=
      QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hz
    have hfour : 4 * QuadraticAlgebra.norm z =
        (2 * z.re + z.im) ^ 2 + 71 * z.im ^ 2 := by
      simp only [QuadraticAlgebra.norm_def]
      norm_num [aOf]
      ring
    have hnonneg : 0 ≤ QuadraticAlgebra.norm z := by
      nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
    have hn : QuadraticAlgebra.norm z = 1 := by
      rcases Int.isUnit_iff.mp hu with h | h
      · exact h
      · omega
    have hb : 71 * z.im ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (2 * z.re + z.im)]
    have hbsq : z.im ^ 2 = 0 := by
      have := sq_nonneg z.im
      omega
    have hi : z.im = 0 := sq_eq_zero_iff.mp hbsq
    have hrprod : (z.re - 1) * (z.re + 1) = 0 := by
      simp [QuadraticAlgebra.norm_def, hi] at hn
      nlinarith
    rcases mul_eq_zero.mp hrprod with h | h
    · left
      have hr : z.re = 1 := by linarith
      ext <;> simp [hr, hi]
    · right
      have hr : z.re = -1 := by linarith
      ext <;> simp [hr, hi]
  · rintro (rfl | rfl) <;> simp

/-- The ambient units contribute only the identity principal submodule. -/
theorem principal_submodule_eq_one (f : ℕ) (u : (OK 71)ˣ) :
    Units.map (Submodule.spanSingleton (order f)).toMonoidHom u = 1 := by
  apply Units.ext
  change Submodule.span (order f) {(u : OK 71)} = 1
  rcases (isUnit_iff_eq_one_or_neg_one (u : OK 71)).mp u.isUnit with h | h
  · simp [h, ← Submodule.one_eq_span]
  · have hn : IsUnit (-1 : order f) := by simp
    simpa [h] using
      (Submodule.span_singleton_algebraMap_of_isUnit (A := OK 71) hn)

theorem principal_submodule_range (f : ℕ) :
    (Units.map (Submodule.spanSingleton (order f) (A := OK 71)).toMonoidHom).range = ⊥ := by
  rw [MonoidHom.range_eq_bot_iff]
  apply MonoidHom.ext
  intro u
  exact principal_submodule_eq_one f u

/-- The actual invertible-submodule map into the order's Picard group is injective. -/
theorem unitsToPic_injective (f : ℕ) :
    Function.Injective (Submodule.unitsToPic (order f) (OK 71)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [Submodule.ker_unitsToPic, principal_submodule_range]

/-- A concrete identification of the actual relative Picard kernel. -/
noncomputable def kernelEquiv (f : ℕ) :
    (Submodule (order f) (OK 71))ˣ ≃* CommRing.relPic (order f) (OK 71) :=
  (MonoidHom.ofInjective (unitsToPic_injective f)).trans
    (MulEquiv.subgroupCongr (Submodule.range_unitsToPic (order f) (OK 71)))

@[simp] theorem mem_one_iff (f : ℕ) (x : OK 71) :
    x ∈ (1 : Submodule (order f) (OK 71)) ↔ x ∈ order f := by
  rw [Submodule.mem_one]
  constructor
  · rintro ⟨r, rfl⟩
    exact r.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The conductor as a submodule over the actual nonmaximal order. -/
def conductorSubmodule (f : ℕ) : Submodule (order f) (OK 71) :=
  (conductorIdeal f).restrictScalars (order f)

/-- Every actual invertible submodule of the maximal order contains the conductor. -/
theorem conductor_le_unitSubmodule (f : ℕ)
    (I : (Submodule (order f) (OK 71))ˣ) :
    conductorSubmodule f ≤ (I : Submodule (order f) (OK 71)) := by
  intro x hx
  have hspan : Submodule.span (order f) {x} *
      (↑(I⁻¹ : (Submodule (order f) (OK 71))ˣ) : Submodule (order f) (OK 71)) ≤ 1 := by
    rw [Submodule.mul_le]
    intro a ha b hb
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [mem_one_iff]
    have hxb : x * b ∈ order f := hx b
    simpa [Algebra.smul_def, mul_assoc] using (order f).mul_mem r.property hxb
  have hmul := mul_le_mul_left hspan (I : Submodule (order f) (OK 71))
  have hle : Submodule.span (order f) {x} ≤ (I : Submodule (order f) (OK 71)) := by
    simpa [mul_assoc] using hmul
  exact hle (Submodule.mem_span_singleton_self x)

end Exp7.K71Relative
