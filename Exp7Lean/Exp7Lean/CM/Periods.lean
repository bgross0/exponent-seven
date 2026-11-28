import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# Period pairs of literal full complex lattices

Choosing an integer basis of a discrete full lattice gives a period pair
whose period lattice is exactly the original submodule. This construction
does not replace the lattice by a homothetic or abstractly equivalent one.
-/

noncomputable section

namespace Exp7.CM

namespace LatticePeriods

variable (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- An integer basis of the actual lattice, with exactly two elements. -/
def integerBasis : Module.Basis (Fin 2) ℤ Λ :=
  Module.finBasisOfFinrankEq ℤ Λ (by simpa using ZLattice.rank ℝ Λ)

/-- The same basis, interpreted as a real basis of the complex plane. -/
def realBasis : Module.Basis (Fin 2) ℝ ℂ :=
  (integerBasis Λ).ofZLatticeBasis ℝ

/-- A period pair spanning the given literal lattice. -/
def periods : PeriodPair where
  ω₁ := realBasis Λ 0
  ω₂ := realBasis Λ 1
  indep := by
    have h : ![realBasis Λ 0, realBasis Λ 1] = realBasis Λ := by
      ext i
      fin_cases i <;> rfl
    rw [h]
    exact (realBasis Λ).linearIndependent

/-- The selected period pair has the original lattice as its exact period lattice. -/
@[simp] theorem periods_lattice : (periods Λ).lattice = Λ := by
  change Submodule.span ℤ {realBasis Λ 0, realBasis Λ 1} = Λ
  have h : {realBasis Λ 0, realBasis Λ 1} = Set.range (realBasis Λ) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
  rw [h]
  exact (integerBasis Λ).ofZLatticeBasis_span ℝ

end LatticePeriods

end Exp7.CM
