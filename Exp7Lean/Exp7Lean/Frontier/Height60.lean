import Exp7Lean.Frontier.RowBudgets
import Exp7Lean.Frontier.PrimeTotals.Million0
import Exp7Lean.Frontier.PrimeTotals.Million1
import Exp7Lean.Frontier.PrimeTotals.Million2
import Exp7Lean.Frontier.PrimeTotals.Million3
import Exp7Lean.Frontier.PrimeTotals.Million4
import Exp7Lean.Frontier.PrimeTotals.Million5
import Exp7Lean.Frontier.PrimeTotals.Million6
import Exp7Lean.Frontier.PrimeTotals.Million7
import Exp7Lean.Frontier.PrimeTotals.Row100000
import Exp7Lean.Frontier.PrimeTotals.Row19000
import Exp7Lean.Frontier.PrimeTotals.Row30000
import Exp7Lean.Fundamental

/-! # The exponent-seven obstruction at height 60, without GRH -/

namespace Exp7.Frontier

attribute [local irreducible] primeChunk inertSum requiredPrimeSum

theorem primeTotal1000000 : primeChunk 1000000 0 1000000 = 24225567124784300890047 :=
  primeChunk_join
    (primeChunk_join
      (primeChunk_join primeTotal1000000Part0 primeTotal1000000Part1)
      (primeChunk_join primeTotal1000000Part2 primeTotal1000000Part3))
    (primeChunk_join
      (primeChunk_join primeTotal1000000Part4 primeTotal1000000Part5)
      (primeChunk_join primeTotal1000000Part6 primeTotal1000000Part7))

/-- Certified lower bounds on the real inert sums for the four actual test functions. -/
theorem inertSum_four_rows :
    76 ≤ inertSum (rowTest row19000.X) row19000.X ∧
    381 / 4 ≤ inertSum (rowTest row30000.X) row30000.X ∧
    150 ≤ inertSum (rowTest row100000.X) row100000.X ∧
    420 ≤ inertSum (rowTest row1000000.X) row1000000.X := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_trans _ (inertSum_ge_of_primeChunk (X := 19000) (n := 304)
      (by decide) (by decide) (by decide +kernel) (by rw [primeTotal19000]; decide +kernel))
    norm_num
  · apply le_trans _ (inertSum_ge_of_primeChunk (X := 30000) (n := 381)
      (by decide) (by decide) (by decide +kernel) (by rw [primeTotal30000]; decide +kernel))
    norm_num
  · apply le_trans _ (inertSum_ge_of_primeChunk (X := 100000) (n := 600)
      (by decide) (by decide) (by decide +kernel) (by rw [primeTotal100000]; decide +kernel))
    norm_num
  · apply le_trans _ (inertSum_ge_of_primeChunk (X := 1000000) (n := 1680)
      (by decide) (by decide) (by decide +kernel) (by rw [primeTotal1000000]; decide +kernel))
    norm_num

/-- Across all four conductor rows, exponent seven forces a zero to the right
of 0.51 and at height at most 60. -/
theorem exp7_forces_height60_zero {q : ℕ} [Fact q.Prime] (hE : IsExp7 q)
    (hlo : 39 * 10 ^ 29 ≤ q) (hhi : q ≤ 10 ^ 162) :
    ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ (chi q).LFunction ρ = 0 ∧
      51 / 100 < ρ.re ∧ |ρ.im| ≤ 60 := by
  obtain ⟨r, hr, hl, hu⟩ := zeroRows_cover hlo hhi
  apply zeroRow_height60_of_prime_sum q hr hE hl hu
  change requiredPrimeSum r.X _ < inertSum (rowTest r.X) r.X
  obtain ⟨b₁, b₂, b₃, b₄⟩ := requiredPrimeSum_bounds
  obtain ⟨p₁, p₂, p₃, p₄⟩ := inertSum_four_rows
  simp only [zeroRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact lt_of_lt_of_le b₁ p₁
  · exact lt_of_lt_of_le b₂ p₂
  · exact lt_of_lt_of_le b₃ p₃
  · exact lt_of_lt_of_le b₄ p₄

/-- The same unconditional implication for the class group of any imaginary
quadratic order of fundamental discriminant in the indicated range. -/
theorem fundamental_exp7_forces_height60_zero (a b : ℤ)
    (hfund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr a b))
    [IsDomain (QuadraticAlgebra ℤ a b)]
    (hlo : 39 * 10 ^ 29 ≤ -QuadraticAlgebra.discr a b)
    (hhi : -QuadraticAlgebra.discr a b ≤ 10 ^ 162)
    (hE : Monoid.exponent (ClassGroup (QuadraticAlgebra ℤ a b)) = 7) :
    ∃ (q : ℕ) (hq : q.Prime),
      letI : Fact q.Prime := ⟨hq⟩
      QuadraticAlgebra.discr a b = -(q : ℤ) ∧ q % 4 = 3 ∧
        ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ (chi q).LFunction ρ = 0 ∧
          51 / 100 < ρ.re ∧ |ρ.im| ≤ 60 := by
  have hneg : QuadraticAlgebra.discr a b < 0 := by linarith only [hlo]
  obtain ⟨q, hq, h4, hd⟩ := prime_discr_of_exponent_seven' a b hfund hneg hE
  have : Fact q.Prime := ⟨hq⟩
  rw [hd, neg_neg] at hlo hhi
  refine ⟨q, hq, hd, h4, exp7_forces_height60_zero ((isExp7_iff_exponent hq h4 hd).mpr hE)
    (by exact_mod_cast hlo) (by exact_mod_cast hhi)⟩

end Exp7.Frontier
