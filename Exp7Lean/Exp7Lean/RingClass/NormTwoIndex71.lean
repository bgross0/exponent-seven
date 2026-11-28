import Exp7Lean.RingClass.ClassMap71

/-!
# The actual norm-two ideal in every conductor order

The ideal `(2,f*omega)` of the actual subring `order f` has residue ring
`ZMod 2`. Its quotient cardinality and additive index are therefore two.
These assertions hold for every `f`; invertibility and coprimality with
the conjugate ideal use an odd conductor, as in `ClassMap71`.

`Submodule.cardQuot` expresses the quotient-cardinality norm without the
Dedekind-domain hypothesis required by Mathlib's bundled `Ideal.absNorm`.
No Dedekind-domain instance is introduced for a nonmaximal order.
-/

namespace Exp7.K71NormTwo

open QuadraticAlgebra K71Order K71ClassMap

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Reduction of the real coordinate, selecting the root zero above two. -/
def residueTwo (f : ℕ) : order f →+* ZMod 2 where
  toFun z := z.val.re
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    simp only [Subring.coe_mul, re_mul, Int.cast_add, Int.cast_mul]
    rw [show (aOf 71 : ZMod 2) = 0 by decide, zero_mul, zero_mul, add_zero]

@[simp] theorem residueTwo_apply (f : ℕ) (z : order f) :
    residueTwo f z = (z.val.re : ZMod 2) := rfl

@[simp] theorem residueTwo_beta (f : ℕ) : residueTwo f (beta f) = 0 := by
  simp [residueTwo, beta]

theorem residueTwo_surjective (f : ℕ) : Function.Surjective (residueTwo f) := by
  intro z
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨(a : order f), map_intCast _ _⟩

/-- The named ideal is the actual kernel of the norm-two residue map. -/
theorem residueTwo_ker (f : ℕ) : RingHom.ker (residueTwo f) = idealTwo f := by
  apply le_antisymm
  · intro z hz
    have hr : (2 : ℤ) ∣ z.val.re :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    obtain ⟨a, ha⟩ := hr
    obtain ⟨b, hb⟩ := z.property
    have he : z = (a : order f) * 2 + (b : order f) * beta f := by
      apply Subtype.ext
      change z.val = (a : OK 71) * 2 + (b : OK 71) * ((f : OK 71) * ω)
      ext <;> simp [ha, hb, mul_comm]
    rw [he]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rw [idealTwo, Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · change (2 : ZMod 2) = 0
      decide
    · exact residueTwo_beta f

/-- The residue field of the actual ideal, with no invertibility assumption. -/
noncomputable def quotientEquivZModTwo (f : ℕ) :
    (order f) ⧸ idealTwo f ≃+* ZMod 2 :=
  (Ideal.quotEquivOfEq (residueTwo_ker f).symm).trans
    ((residueTwo f).quotientKerEquivOfSurjective (residueTwo_surjective f))

@[simp] theorem quotientEquivZModTwo_apply_mk (f : ℕ) (z : order f) :
    quotientEquivZModTwo f (Ideal.Quotient.mk (idealTwo f) z) = residueTwo f z := by
  simp [quotientEquivZModTwo]

/-- The ideal's actual quotient contains exactly two elements. -/
theorem idealTwo_quotient_card (f : ℕ) : Nat.card ((order f) ⧸ idealTwo f) = 2 := by
  rw [Nat.card_congr (quotientEquivZModTwo f).toEquiv, Nat.card_zmod]

/-- The quotient-cardinality norm in the actual, possibly nonmaximal, order. -/
theorem idealTwo_cardQuot (f : ℕ) : (idealTwo f).cardQuot = 2 := by
  rw [Submodule.cardQuot_apply, idealTwo_quotient_card]

/-- Equivalently, the ideal has additive index two. -/
theorem idealTwo_index (f : ℕ) : (idealTwo f).toAddSubgroup.index = 2 :=
  idealTwo_cardQuot f

theorem idealTwo_isMaximal (f : ℕ) : (idealTwo f).IsMaximal := by
  rw [← residueTwo_ker]
  exact RingHom.ker_isMaximal_of_surjective _ (residueTwo_surjective f)

theorem idealTwo_isPrime (f : ℕ) : (idealTwo f).IsPrime := by
  rw [← residueTwo_ker]
  exact RingHom.ker_isPrime _

/-- The conjugate ideals above two are coprime at every odd conductor. -/
theorem idealTwo_coprime_bar {f : ℕ} (hf : Odd f) :
    IsCoprime (idealTwo f) (idealTwoBar f) := by
  obtain ⟨k, hk⟩ := hf
  have hk' : (f : order f) = 2 * (k : order f) + 1 := by exact_mod_cast hk
  apply Ideal.isCoprime_iff_exists.mpr
  refine ⟨beta f - (k : order f) * 2, ?_, (f : order f) - beta f, ?_, ?_⟩
  · exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · exact Ideal.subset_span (by simp)
  · rw [hk']
    ring

end Exp7.K71NormTwo
