import Exp7Lean.Arithmetic.ForcedNormFactors
import Mathlib.Tactic.Primality

/-! Exact examples of both first-row exclusions with the four pilot primes inert. -/

namespace Exp7.ForcedNormFactors.Examples

/-- The four primes tested in the paired-norm pilot. -/
def fourInert (q : ℕ) : Prop :=
  ¬ Splits q 30593 ∧ ¬ Splits q 30631 ∧ ¬ Splits q 30637 ∧ ¬ Splits q 30643

/-- Prime conductor used for the shift 1 example. -/
abbrev one : ℕ := 3900074952819176675064797819467

private theorem one_prime : one.Prime := by
  unfold one
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 7, 11, 23, 229, 1602756916099826278899329] },
    .lucas { root := 3, primeFactors := [2, 13, 269, 3778727, 72890879183] },
    .lucas { root := 7, primeFactors := [2, 7, 17, 15877] },
    .lucas { root := 5, primeFactors := [2, 3, 7] },
    .lucas { root := 5, primeFactors := [2, 11, 13597, 243673] },
    .lucas { root := 5, primeFactors := [2, 3, 11, 103] },
    .lucas { root := 7, primeFactors := [2, 3, 11, 13, 71] }])

/-- The exclusion uses the prime 30649. The smaller split prime 19
also independently excludes this example by the norm bound. -/
theorem one_excluded :
    one.Prime ∧ 39 * 10 ^ 29 ≤ one ∧ one ≤ 10 ^ 32 ∧ one % 8 = 3 ∧
    fourInert one ∧ Splits one 30649 ∧ Splits one 19 ∧
    (30649 : ℕ) ^ 4 ∣ (one + 1) / 4 ∧ ¬ IsExp7 one := by
  have hd : (30649 : ℕ) ^ 4 ∣ (one + 1) / 4 := by decide + kernel
  refine ⟨one_prime, by decide, by decide, by decide, ?_, ?_, ?_, hd, ?_⟩
  · norm_num [fourInert, one, Splits]
  · norm_num [one, Splits]
  · norm_num [one, Splits]
  · exact first_row_exclusion (by decide) (by decide) (by norm_num : Nat.Prime 30649)
      (by decide) (Or.inl hd)

/-- Prime conductor used for the shift 3 example. -/
abbrev three : ℕ := 3900261278956217451889819429147

private theorem three_prime : three.Prime := by
  unfold three
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 7, 11, 43, 149, 619, 5750399, 12426499, 29789251] },
    .lucas { root := 7, primeFactors := [2, 2875199] },
    .lucas { root := 13, primeFactors := [2, 1151, 1249] },
    .lucas { root := 17, primeFactors := [2, 5, 23] },
    .lucas { root := 7, primeFactors := [2, 3, 13] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 73, 193] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 39719] },
    .lucas { root := 7, primeFactors := [2, 7, 2837] },
    .lucas { root := 2, primeFactors := [2, 709] }])

/-- The exclusion uses the prime 30649. The smaller split prime 29
also independently excludes this example by the norm bound. -/
theorem three_excluded :
    three.Prime ∧ 39 * 10 ^ 29 ≤ three ∧ three ≤ 10 ^ 32 ∧ three % 8 = 3 ∧
    fourInert three ∧ Splits three 30649 ∧ Splits three 29 ∧
    (30649 : ℕ) ^ 4 ∣ (three + 9) / 4 ∧ ¬ IsExp7 three := by
  have hd : (30649 : ℕ) ^ 4 ∣ (three + 9) / 4 := by decide + kernel
  refine ⟨three_prime, by decide, by decide, by decide, ?_, ?_, ?_, hd, ?_⟩
  · norm_num [fourInert, three, Splits]
  · norm_num [three, Splits]
  · norm_num [three, Splits]
  · exact first_row_exclusion (by decide) (by decide) (by norm_num : Nat.Prime 30649)
      (by decide) (Or.inr hd)

/-- This prime passes the two initial fourth-power tests. Two other odd shifts exclude it. -/
abbrev shifted : ℕ := 4328097483370027748812525877707

private theorem shifted_prime : Nat.Prime 4328097483370027748812525877707 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 7, 11, 47, 73, 2239, 2887, 140803097280840287] },
    .lucas { root := 3, primeFactors := [2, 3, 373] },
    .lucas { root := 5, primeFactors := [2, 3, 13, 37] },
    .lucas { root := 5, primeFactors := [2, 70401548640420143] },
    .lucas { root := 5, primeFactors := [2, 106013, 332042054467] },
    .lucas { root := 2, primeFactors := [2, 17, 1559] },
    .lucas { root := 19, primeFactors := [2, 19, 41] },
    .lucas { root := 2, primeFactors := [2, 3, 997, 4903, 11321] },
    .lucas { root := 3, primeFactors := [2, 3, 19, 43] },
    .lucas { root := 3, primeFactors := [2, 5, 283] }])

private theorem prime_67 : Nat.Prime 67 := by
  norm_num

private theorem prime_3162419303 : Nat.Prime 3162419303 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 7, 139, 599, 2713] },
    .lucas { root := 5, primeFactors := [2, 3, 113] }])

private theorem prime_5106728718718960327 : Nat.Prime 5106728718718960327 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 7, 121588779017118103] },
    .lucas { root := 3, primeFactors := [2, 3, 17, 21599, 55189909399] },
    .lucas { root := 7, primeFactors := [2, 10799] },
    .lucas { root := 19, primeFactors := [2, 5399] },
    .lucas { root := 7, primeFactors := [2, 2699] },
    .lucas { root := 2, primeFactors := [2, 19, 71] },
    .lucas { root := 11, primeFactors := [2, 3, 13, 31, 137, 166603] },
    .lucas { root := 2, primeFactors := [2, 3, 27767] },
    .lucas { root := 5, primeFactors := [2, 13883] },
    .lucas { root := 2, primeFactors := [2, 11, 631] }])

private theorem prime_36451 : Nat.Prime 36451 := by
  norm_num

private theorem prime_29684353538791993009879879 : Nat.Prime 29684353538791993009879879 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 11, 17, 47, 103, 5465119413902563739] },
    .lucas { root := 2, primeFactors := [2, 2732559706951281869] },
    .lucas { root := 2, primeFactors := [2, 23, 105962251, 280304879] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 141283] },
    .lucas { root := 2, primeFactors := [2, 3, 47, 167] },
    .lucas { root := 7, primeFactors := [2, 7, 409, 48953] },
    .lucas { root := 3, primeFactors := [2, 29, 211] }])

/-- Both initial norm values are squarefree, the four pilot primes are inert,
and the shifts 5 and 6160204592197 give distinct fourth-power witnesses. -/
theorem shifted_excluded :
    shifted.Prime ∧ 39 * 10 ^ 29 ≤ shifted ∧ shifted ≤ 10 ^ 32 ∧ shifted % 8 = 3 ∧
    fourInert shifted ∧ Squarefree ((shifted + 1) / 4) ∧ Squarefree ((shifted + 9) / 4) ∧
    (30649 : ℕ) ^ 4 ∣ (shifted + 5 ^ 2) / 4 ∧ (42299 : ℕ) ^ 4 ∣ (shifted + 6160204592197 ^ 2) / 4 ∧
    Splits shifted 19 ∧ ¬ IsExp7 shifted := by
  have ha : (30649 : ℕ) ^ 4 ∣ (shifted + 5 ^ 2) / 4 := by decide + kernel
  have hb : (42299 : ℕ) ^ 4 ∣ (shifted + 6160204592197 ^ 2) / 4 := by decide + kernel
  refine ⟨shifted_prime, by decide, by decide, by decide, ?_, ?_, ?_, ha, hb, ?_, ?_⟩
  · norm_num [fourInert, shifted, Splits]
  · rw [show (shifted + 1) / 4 = (67 * 3162419303) * 5106728718718960327 by decide]
    exact (Nat.squarefree_mul (by decide)).mpr
      ⟨(Nat.squarefree_mul (by decide)).mpr ⟨prime_67.prime.squarefree,
        prime_3162419303.prime.squarefree⟩, prime_5106728718718960327.prime.squarefree⟩
  · rw [show (shifted + 9) / 4 = 36451 * 29684353538791993009879879 by decide]
    exact (Nat.squarefree_mul (by decide)).mpr
      ⟨prime_36451.prime.squarefree, prime_29684353538791993009879879.prime.squarefree⟩
  · norm_num [shifted, Splits]
  · intro hE
    have heq := unique_fourth_power_shift hE (by decide) (by decide : Odd 5) (by decide)
      (by decide : Odd 6160204592197) (by decide) (by norm_num : Nat.Prime 30649)
      (by norm_num : Nat.Prime 42299) ha hb
    exact (by decide : (5 : ℕ) ≠ 6160204592197) heq

end Exp7.ForcedNormFactors.Examples
