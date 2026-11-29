import Exp7Lean.CM.Parametrization
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod
import Mathlib.Tactic

/-!
# The actual invariants of an index-two overlattice

Source-composed implementation targeting:
* exponent-seven 59323c28b1c1a2f04654dcc8bd2c349154914a72
* TauCeti 9c71c7c294aaa1e38f3bc7488efb6a291e62d0cd
* Lean 4.37.0-rc1 / Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8

Verification status is recorded in the source-bound CI receipt.

This supplies the two actual target-invariant identities from the existing
two-coset lattice description. It does not assume them as additional inputs.
The complementary half-period is constructed from the two period generators.
-/

noncomputable section

namespace PeriodPair

/-- There is a nonzero point of order two different from any prescribed
point modulo the lattice. -/
theorem exists_halfPeriod_separated (L : PeriodPair) (u : ℂ) :
    ∃ v : ℂ, v ∉ L.lattice ∧ 2 * v ∈ L.lattice ∧ u - v ∉ L.lattice := by
  by_cases h : u - L.ω₁ / 2 ∈ L.lattice
  · refine ⟨L.ω₂ / 2, L.ω₂_div_two_notMem_lattice, ?_, ?_⟩
    · convert L.ω₂_mem_lattice using 1 <;> ring
    · intro h'
      have hd : L.ω₁ / 2 - L.ω₂ / 2 ∈ L.lattice := by
        convert L.lattice.sub_mem h' h using 1 <;> ring
      have hn :=
        (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := -1 / 2)).not.mpr
          (by norm_num)
      apply hn
      convert hd using 1 <;> norm_num <;> ring
  · refine ⟨L.ω₁ / 2, L.ω₁_div_two_notMem_lattice, ?_, h⟩
    convert L.ω₁_mem_lattice using 1 <;> ring

/-- The invariants of an actual index-two overlattice, with a complementary
half-period used only inside the proof. -/
theorem invariants_of_two_cosets {L M : PeriodPair} {u : ℂ}
    (hu : u ∉ L.lattice)
    (hM : ∀ z : ℂ, z ∈ M.lattice ↔ z ∈ L.lattice ∨ z + u ∈ L.lattice) :
    M.g₂ = 60 * L.weierstrassP u ^ 2 - 4 * L.g₂ ∧
      M.g₃ = 88 * L.weierstrassP u ^ 3 - 8 * L.weierstrassP u * L.g₂ := by
  obtain ⟨v, hv, h2v, huv⟩ := L.exists_halfPeriod_separated u
  have h2u := two_mul_mem_lattice_of_mem_iff hu hM
  have hvu : v - u ∉ L.lattice := sub_mem_comm_iff.not.mp huv
  have hvu' : v + u ∉ L.lattice := L.add_notMem_lattice_of_sub_notMem h2u hvu
  have h2vu : 2 * (v + u) ∈ L.lattice := by
    simpa [mul_add] using L.lattice.add_mem h2v h2u
  have huvu : u - (v + u) ∉ L.lattice := by simpa using hv
  have hvvu : v - (v + u) ∉ L.lattice := by simpa using hu
  have hvM : v ∉ M.lattice := by
    rw [hM, not_or]
    exact ⟨hv, hvu'⟩
  have h2vM : 2 * v ∈ M.lattice := (hM _).mpr (Or.inl h2v)
  have hsum := L.weierstrassP_add_add_eq_zero
    hu hv hvu' h2u h2v h2vu huv huvu hvvu
  have hthird : L.weierstrassP (v + u) =
      -L.weierstrassP u - L.weierstrassP v := by
    linear_combination hsum
  have hvalue : M.weierstrassP v = -2 * L.weierstrassP u := by
    rw [weierstrassP_eq_add_sub_of_mem_iff hu hM]
    linear_combination hsum
  have hsource := L.g₂_eq_four_mul_weierstrassP_sq_add hu hv h2u h2v huv
  have hsecond := M.deriv_derivWeierstrassP hvM
  rw [deriv_derivWeierstrassP_eq_add_of_mem_iff hu hM hvM,
    L.deriv_derivWeierstrassP hv, L.deriv_derivWeierstrassP hvu',
    hthird, hvalue] at hsecond
  have hg₂ : M.g₂ = 60 * L.weierstrassP u ^ 2 - 4 * L.g₂ := by
    linear_combination 2 * hsecond + 6 * hsource
  refine ⟨hg₂, ?_⟩
  have hcubic := M.weierstrassP_cubic_eq_zero hvM h2vM
  rw [hvalue, hg₂] at hcubic
  linear_combination -hcubic

theorem g₂_of_two_cosets {L M : PeriodPair} {u : ℂ}
    (hu : u ∉ L.lattice)
    (hM : ∀ z : ℂ, z ∈ M.lattice ↔ z ∈ L.lattice ∨ z + u ∈ L.lattice) :
    M.g₂ = 60 * L.weierstrassP u ^ 2 - 4 * L.g₂ :=
  (invariants_of_two_cosets hu hM).1

theorem g₃_of_two_cosets {L M : PeriodPair} {u : ℂ}
    (hu : u ∉ L.lattice)
    (hM : ∀ z : ℂ, z ∈ M.lattice ↔ z ∈ L.lattice ∨ z + u ∈ L.lattice) :
    M.g₃ = 88 * L.weierstrassP u ^ 3 - 8 * L.weierstrassP u * L.g₂ :=
  (invariants_of_two_cosets hu hM).2

end PeriodPair

namespace Exp7.CM.PeriodCurve

/-- The explicit short Weierstrass equation of the norm-two quotient. -/
def twoQuotientCurve (a e : ℂ) : WeierstrassCurve ℂ :=
  ⟨0, 0, 0, -4 * a - 15 * e ^ 2, -22 * e ^ 3 - 8 * a * e⟩

/-- Recognition of the prescribed target period curve by its actual lattice
invariants. The only geometric hypothesis is the two-coset description. -/
theorem curve_eq_twoQuotientCurve {L M : PeriodPair} {u : ℂ}
    (hu : u ∉ L.lattice)
    (hM : ∀ z : ℂ, z ∈ M.lattice ↔ z ∈ L.lattice ∨ z + u ∈ L.lattice) :
    curve M = twoQuotientCurve (-L.g₂ / 4) (L.weierstrassP u) := by
  obtain ⟨hg₂, hg₃⟩ := PeriodPair.invariants_of_two_cosets hu hM
  apply WeierstrassCurve.ext <;>
    simp only [curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆,
      twoQuotientCurve, hg₂, hg₃] <;> ring

end Exp7.CM.PeriodCurve
