import Exp7Lean.RingClass.ClassMap71

/-!
# Compatibility of the chosen ideal classes across actual orders

Extension along each odd-conductor inclusion sends the ideal `(2,f*omega)`
to the same selected ideal at the lower conductor. Consequently the
corresponding actual class-group elements are compatible at every level.
-/

namespace Exp7.K71Transitions

open QuadraticAlgebra K71Order K71ClassMap
open scoped nonZeroDivisors

/-- The chosen norm-two ideals are compatible under every odd-conductor inclusion. -/
theorem idealTwo_map_inclusion {f g : ℕ} (h : f ∣ g) (hg : Odd g) :
    (idealTwo g).map (Subring.inclusion ((order_le_iff_dvd g f).mpr h)) = idealTwo f := by
  obtain ⟨k, hk⟩ := h
  have hkOdd : Odd k := (Nat.odd_mul.mp (hk ▸ hg)).2
  obtain ⟨j, hj⟩ := hkOdd
  have hj' : (k : order f) = 2 * (j : order f) + 1 := by exact_mod_cast hj
  have hbeta : Subring.inclusion ((order_le_iff_dvd g f).mpr ⟨k, hk⟩) (beta g) =
      (k : order f) * beta f := by
    apply Subtype.ext
    change (g : OK 71) * ω = (k : OK 71) * ((f : OK 71) * ω)
    rw [hk, Nat.cast_mul]
    ring
  unfold idealTwo
  rw [Ideal.map_span, Set.image_pair]
  simp only [map_ofNat, hbeta]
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
    · have key : beta f =
          (k : order f) * beta f - ((j : order f) * beta f) * 2 := by
        linear_combination -(beta f) * hj'
      have hmem : (k : order f) * beta f - ((j : order f) * beta f) * 2 ∈
          Ideal.span {(2 : order f), (k : order f) * beta f} :=
        Ideal.sub_mem _ (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      rwa [← key] at hmem

set_option backward.isDefEq.respectTransparency false in
/-- Transition maps send the actual selected ideal class to the selected class. -/
theorem transition_twoClass {f g : ℕ} (h : f ∣ g) (hf : Odd f) (hg : Odd g) :
    transition h (twoClass g hg) = twoClass f hf := by
  unfold transition twoClass
  rw [← ClassGroup.Quot_mk_eq_mk, ← ClassGroup.Quot_mk_eq_mk]
  erw [ClassGroup.map_quotientMk]
  congr 1
  apply Units.ext
  simp only [Units.coe_map, coe_twoIdealUnit]
  change (idealTwo g : FractionalIdeal (order g)⁰ (FractionRing (order g))).extended
      (FractionRing (order f))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
        (Subring.inclusion ((order_le_iff_dvd g f).mpr h))
        (Subring.inclusion_injective _)) = _
  rw [FractionalIdeal.extended_coeIdeal_eq_map, idealTwo_map_inclusion h hg]

/-- The selected class at conductor `5^n`, with its oddness proof fixed. -/
noncomputable def levelClass (n : ℕ) : ClassGroup (order (5 ^ n)) :=
  twoClass (5 ^ n) ((by decide : Odd 5).pow (n := n))

/-- The actual extension map between two levels of the five-power tower. -/
noncomputable def levelTransition (m n : ℕ) (h : m ≤ n) :
    ClassGroup (order (5 ^ n)) →* ClassGroup (order (5 ^ m)) :=
  transition (pow_dvd_pow 5 h)

@[simp] theorem levelTransition_class (m n : ℕ) (h : m ≤ n) :
    levelTransition m n h (levelClass n) = levelClass m :=
  transition_twoClass _ _ _

/-- Every finite-level chosen class extends to the proved norm-two generator. -/
@[simp] theorem extend_levelClass (n : ℕ) :
    extend (5 ^ n) (levelClass n) = K71.twoClass :=
  extend_twoClass _ _

end Exp7.K71Transitions
