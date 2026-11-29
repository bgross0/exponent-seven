import Exp7Lean.Arithmetic.CubicNorm
import Exp7Lean.Fundamental

/-! Binary cube certificates for quadratic orders of negative fundamental discriminant. -/

namespace Exp7.ForcedNormFactors

open QuadraticAlgebra

/-- A binary cube certificate whose translated norm has no solution with
nonzero second coordinate excludes exponent seven for the actual class group. -/
theorem fundamental_cube_exclusion (a b : ℤ) [IsDomain (QuadraticAlgebra ℤ a b)]
    (hf : Int.IsFundamentalDiscr (discr a b)) (hn : discr a b < 0)
    {s v p u : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ≠ (discr a b).natAbs)
    (hpv : ¬ p ∣ v) (hu : 0 < u)
    (hm : (discr a b).natAbs * v ^ 2 + s ^ 2 = 4 * (p ^ 3 * u))
    (hcheck : possibleNorm (discr a b).natAbs (4 * p * u ^ 2) = false) :
    Monoid.exponent (ClassGroup (QuadraticAlgebra ℤ a b)) ≠ 7 := by
  intro he
  obtain ⟨q, hq, h4, hd⟩ := prime_discr_of_exponent_seven' a b hf hn he
  have hsize : (discr a b).natAbs = q := by simp [hd]
  rw [hsize] at hpq hm hcheck
  exact not_isExp7_of_cube_check hp hp2 hpq hpv hu hm hcheck ((isExp7_iff_exponent hq h4 hd).mpr he)

end Exp7.ForcedNormFactors
