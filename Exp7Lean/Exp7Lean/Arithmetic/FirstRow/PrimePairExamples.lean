import Exp7Lean.Arithmetic.FirstRow.PrimePairProgressions
import Mathlib.Tactic.Primality

/-! A prime fundamental discriminant from each progression passes all auxiliary tests through 97. -/

namespace Exp7.PrimePairs.Examples

def conductor : Fin 5 → ℕ
  | 0 => 3906064438687645378119305890723
  | 1 => 7801038961150073902263940900123
  | 2 => 15600603705032481031103677109803
  | 3 => 31203971182503693568090703607163
  | 4 => 62403119806543531851249200787163

private def index : Fin 5 → ℕ
  | 0 => 379578
  | 1 => 53395
  | 2 => 25388
  | 3 => 136521
  | 4 => 87837

private theorem is_prime (i : Fin 5) : (conductor i).Prime := by
  fin_cases i <;> simp only [conductor]
  · primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 3, 47, 59, 62987, 1246747, 332174674764319] },
      .lucas { root := 2, primeFactors := [2, 7, 11, 409] },
      .lucas { root := 2, primeFactors := [2, 3, 17, 719] },
      .lucas { root := 3, primeFactors := [2, 3, 23, 15601, 154289011] },
      .lucas { root := 23, primeFactors := [2, 3, 5, 13] },
      .lucas { root := 2, primeFactors := [2, 3, 5, 5142967] },
      .lucas { root := 6, primeFactors := [2, 3, 857161] },
      .lucas { root := 13, primeFactors := [2, 3, 5, 2381] },
      .lucas { root := 3, primeFactors := [2, 5, 7, 17] }])
  · primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 3, 331, 1061, 46901, 8770678804914098173] },
      .lucas { root := 2, primeFactors := [2, 5, 53] },
      .lucas { root := 11, primeFactors := [2, 5, 7, 67] },
      .lucas { root := 2, primeFactors := [2, 3, 43, 16997439544407167] },
      .lucas { root := 5, primeFactors := [2, 13, 653747674784891] },
      .lucas { root := 6, primeFactors := [2, 5, 7, 15727, 593835601] },
      .lucas { root := 3, primeFactors := [2, 3, 2621] },
      .lucas { root := 2, primeFactors := [2, 5, 131] },
      .lucas { root := 13, primeFactors := [2, 3, 5, 47, 10529] },
      .lucas { root := 3, primeFactors := [2, 7, 47] }])
  · primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 3, 109, 173, 130579, 39109336746109986607] },
      .lucas { root := 3, primeFactors := [2, 3, 7, 3109] },
      .lucas { root := 6, primeFactors := [2, 3, 7, 37] },
      .lucas { root := 3, primeFactors := [2, 3, 31, 1289, 2477, 37309, 1765123] },
      .lucas { root := 6, primeFactors := [2, 7, 23] },
      .lucas { root := 2, primeFactors := [2, 619] },
      .lucas { root := 7, primeFactors := [2, 3, 3109] },
      .lucas { root := 2, primeFactors := [2, 3, 37, 7951] },
      .lucas { root := 6, primeFactors := [2, 3, 5, 53] }])
  · primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 3, 13487, 28319, 252709967, 53881909204577] },
      .lucas { root := 5, primeFactors := [2, 11, 613] },
      .lucas { root := 7, primeFactors := [2, 14159] },
      .lucas { root := 13, primeFactors := [2, 7079] },
      .lucas { root := 7, primeFactors := [2, 3539] },
      .lucas { root := 2, primeFactors := [2, 29, 61] },
      .lucas { root := 5, primeFactors := [2, 1669, 75707] },
      .lucas { root := 2, primeFactors := [2, 3, 139] },
      .lucas { root := 2, primeFactors := [2, 37853] },
      .lucas { root := 2, primeFactors := [2, 9463] },
      .lucas { root := 3, primeFactors := [2, 3, 19, 83] },
      .lucas { root := 3, primeFactors := [2, 557, 6217, 486247] },
      .lucas { root := 5, primeFactors := [2, 3, 7, 37] },
      .lucas { root := 3, primeFactors := [2, 3, 81041] },
      .lucas { root := 6, primeFactors := [2, 5, 1013] }])
  · primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 3, 79, 697211, 188826842219354210508083] },
      .lucas { root := 6, primeFactors := [2, 5, 113, 617] },
      .lucas { root := 2, primeFactors := [2, 29, 3917, 301657, 2755299146441] },
      .lucas { root := 2, primeFactors := [2, 11, 89] },
      .lucas { root := 10, primeFactors := [2, 3, 12569] },
      .lucas { root := 3, primeFactors := [2, 1571] },
      .lucas { root := 2, primeFactors := [2, 5, 157] },
      .lucas { root := 3, primeFactors := [2, 5, 68882478661] },
      .lucas { root := 2, primeFactors := [2, 3, 5, 382680437] },
      .lucas { root := 2, primeFactors := [2, 95670109] },
      .lucas { root := 2, primeFactors := [2, 3, 103, 25801] },
      .lucas { root := 7, primeFactors := [2, 3, 5, 43] }])

/-- These are prime conductors of negative fundamental discriminants. All auxiliary
symbols through 97 are inert. The two larger primes give the exclusion. -/
theorem five_discriminants (i : Fin 5) :
    (conductor i).Prime ∧ Int.IsFundamentalDiscr (-(conductor i : ℤ)) ∧
    (∀ l ∈ auxiliary, jacobiSym (-(conductor i : ℤ)) l = -1) ∧ ¬ IsExp7 (conductor i) := by
  have prime := is_prime i
  have size : index i < (Progressions.row i).count := by fin_cases i <;> decide
  have hq : conductor i = Progressions.term i (index i) := by fin_cases i <;> decide
  refine ⟨prime, Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨?_, ?_⟩), ?_,
    hq ▸ Progressions.excluded i _ size⟩
  · fin_cases i <;> decide
  · apply Int.squarefree_natAbs.mp
    simpa using prime.squarefree
  · fin_cases i <;> norm_num [auxiliary, List.forall_mem_cons, conductor]

end Exp7.PrimePairs.Examples
