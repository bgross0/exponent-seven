import Exp7Lean.Arithmetic.FirstRow.Coverage
import Exp7Lean.Fundamental

/-! First-row exclusions for the class group of any negative fundamental quadratic order. -/

namespace Exp7.ForcedNormFactors

open QuadraticAlgebra

/-- Either a split prime below 19267 or a fourth-power factor at a short odd
shift excludes exponent seven for the class group of the given order. -/
theorem fundamental_first_row_exclusion (a b : ℤ) [IsDomain (QuadraticAlgebra ℤ a b)]
    (hfund : Int.IsFundamentalDiscr (discr a b)) (hneg : discr a b < 0)
    (hlo : 39 * 10 ^ 29 ≤ (discr a b).natAbs) (hhi : (discr a b).natAbs ≤ 10 ^ 32)
    (witness :
      (∃ l : ℕ, l.Prime ∧ l < 19267 ∧ Splits (discr a b).natAbs l) ∨
      (∃ s p : ℕ, Odd s ∧ s ≤ 10 ^ 7 ∧ p.Prime ∧ p ^ 4 ∣ ((discr a b).natAbs + s ^ 2) / 4)) :
    Monoid.exponent (ClassGroup (QuadraticAlgebra ℤ a b)) ≠ 7 := by
  intro he
  obtain ⟨q, hq, h4, hd⟩ := prime_discr_of_exponent_seven' a b hfund hneg he
  have hE := (isExp7_iff_exponent hq h4 hd).mpr he
  have hsize : (discr a b).natAbs = q := by simp [hd]
  rw [hsize] at hlo hhi witness
  rcases witness with ⟨l, hl, hlt, hs⟩ | ⟨s, p, hs, hmax, hp, hdvd⟩
  · exact first_row_no_split_below_19267 hE hlo hl hlt hs
  · exact first_row_no_fourth_power hE hlo hhi hs hmax hp hdvd

end Exp7.ForcedNormFactors
