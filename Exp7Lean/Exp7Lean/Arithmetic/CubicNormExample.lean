import Exp7Lean.Arithmetic.CubicNorm
import Mathlib.Tactic.Primality

/-! A first-row binary cube with a nonsquare residual in its only possible slice. -/

namespace Exp7.ForcedNormFactors.CubeExample

abbrev q : ℕ := 9646335860225806973905426398787
abbrev p : ℕ := 2500009
abbrev u : ℕ := 1389057361999

private theorem q_prime : q.Prime := by
  unfold q
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 7, 229674663338709689854891104733] },
    .lucas { root := 2, primeFactors := [2, 3, 29, 37, 137, 15902917, 8187187960486433] },
    .lucas { root := 5, primeFactors := [2, 3, 41, 32323] },
    .lucas { root := 2, primeFactors := [2, 3, 5387] },
    .lucas { root := 2, primeFactors := [2, 2693] },
    .lucas { root := 2, primeFactors := [2, 673] },
    .lucas { root := 3, primeFactors := [2, 255849623765201] },
    .lucas { root := 3, primeFactors := [2, 5, 639624059413] },
    .lucas { root := 6, primeFactors := [2, 3, 13, 315396479] },
    .lucas { root := 13, primeFactors := [2, 17, 9276367] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 140551] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 937] }])

private theorem p_prime : p.Prime := by
  unfold p
  primality (cert := .witnesses [
    .lucas { root := 11, primeFactors := [2, 3, 7, 23, 647] }])

private theorem u_prime : u.Prime := by
  unfold u
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 133499, 1734167] },
    .lucas { root := 2, primeFactors := [2, 66749] },
    .lucas { root := 3, primeFactors := [2, 11, 37, 41] },
    .lucas { root := 5, primeFactors := [2, 7, 97, 1277] },
    .lucas { root := 2, primeFactors := [2, 11, 29] }])

/-- At this prime, no positive unit-coordinate shift through ten million even
has cube divisibility. The binary witness uses the second input three. -/
theorem no_ordinary_cube {s : ℕ} (hs : 0 < s) (hmax : s ≤ 10 ^ 7) :
    ¬ p ^ 3 ∣ q + s ^ 2 := by
  intro hd
  have hq : p ^ 3 ∣ 9 * q + 1 := ⟨4 * u, by decide⟩
  have hdiv := Nat.dvd_sub (dvd_mul_of_dvd_right hd 9) hq
  have hslo := Nat.pow_le_pow_left (show 1 ≤ s by omega) 2
  have hshi := Nat.pow_le_pow_left hmax 2
  have hpos : 0 < 9 * (q + s ^ 2) - (9 * q + 1) := by omega
  have hle := Nat.le_of_dvd hpos hdiv
  norm_num [p, q] at hle
  omega

/-- The binary norm has exact prime factorization `p³u`. Its translated norm
lies between `q` and `4q`, and the sole possible residual is nonsquare. -/
theorem excluded :
    q.Prime ∧ p.Prime ∧ u.Prime ∧ p ≠ u ∧ 39 * 10 ^ 29 ≤ q ∧ q ≤ 10 ^ 32 ∧
    q % 8 = 3 ∧ 9 * q + 1 = 4 * (p ^ 3 * u) ∧ q ≤ 4 * p * u ^ 2 ∧
    4 * p * u ^ 2 < 4 * q ∧ Splits q 71 ∧ ¬ IsExp7 q := by
  refine ⟨q_prime, p_prime, u_prime, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by norm_num [q, Splits], ?_⟩
  intro hE
  have h := residual_square_of_cube_factor (s := 1) (v := 3) (u := u)
    hE p_prime (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [p, u, q] at h

/-- Using the first prime above one million gives a second, independent
binary witness for the same conductor. The new equation has 676 positive
second coordinates to check. The original equation has 643951. -/
theorem excluded_by_million_prime :
    let r := 1000003
    let cofactor := 1050037971101923
    q * 17 ^ 2 + 37581892212644079 ^ 2 = 4 * (r ^ 3 * cofactor) ∧
    (4 * r ^ 7 / q).sqrt = 643951 ∧ (4 * r * cofactor ^ 2 / q).sqrt = 676 ∧
    possibleNorm q (4 * r * cofactor ^ 2) = false ∧ ¬ IsExp7 q := by
  dsimp only
  have hp : Nat.Prime 1000003 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 3, 166667] },
      .lucas { root := 2, primeFactors := [2, 167, 499] }])
  have hcheck : possibleNorm q (4 * 1000003 * 1050037971101923 ^ 2) = false := by decide +kernel
  exact ⟨by decide, by decide +kernel, by decide +kernel, hcheck,
    not_isExp7_of_cube_check (s := 37581892212644079) (v := 17) hp (by decide)
      (by decide) (by decide) (by decide) (by decide) hcheck⟩

end Exp7.ForcedNormFactors.CubeExample
