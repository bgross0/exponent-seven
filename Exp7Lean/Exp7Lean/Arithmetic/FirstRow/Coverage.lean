import Exp7Lean.Arithmetic.ForcedNormFactors
import Exp7Lean.Arithmetic.FirstRow.ShiftBlocks
import Exp7Lean.Arithmetic.FirstRow.P19249
import Exp7Lean.Arithmetic.FirstRow.P19259

/-! GRH-independent coverage of the exceptional shifted powers and the first
two possible split primes above the single-prime norm threshold. -/

namespace Exp7.ForcedNormFactors

private theorem neg_symbol {q l : ℕ} (hq : q.Prime) (hl : l.Prime) (h3 : 3 ≤ l)
    (hlt : l < q) (hn : ¬ Splits q l) : jacobiSym (-(q : ℤ)) l = -1 := by
  have hc : (-(q : ℤ)).gcd l = 1 := by
    rw [Int.neg_gcd, Int.gcd_natCast_natCast]
    exact (Nat.coprime_primes hq hl).mpr (ne_of_gt hlt)
  exact (jacobiSym.eq_one_or_neg_one hc).resolve_left
    (fun hj ↦ hn ((splits_odd_iff q (by omega)).mpr hj))

/-- Every prime conductor in the exceptional seventh-power family for an odd
shift through ten million has a split prime at most 139. -/
theorem first_row_exception_has_small_split {q s p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hlo : 39 * 10 ^ 29 ≤ q) (hhi : q ≤ 10 ^ 32) (hs : Odd s) (hmax : s ≤ 10 ^ 7)
    (he : q + s ^ 2 = 4 * p ^ 7) :
    ∃ l : ℕ, l.Prime ∧ 3 ≤ l ∧ l ≤ 139 ∧ Splits q l := by
  obtain ⟨k, rfl⟩ := hs
  have hk : k < ShiftSieve.width := by dsimp [ShiftSieve.width]; omega
  have hsq := Nat.pow_le_pow_left hmax 2
  have pl : 19238 ≤ p := by
    by_contra! hn
    have := Nat.pow_le_pow_left (show p ≤ 19237 by omega) 7
    omega
  have ph : p < 30579 := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 7
    omega
  by_contra! hn
  apply ShiftSieve.first_row_covered p q k pl ph hp hk (by omega)
  intro l hl hl3 hlmax
  exact neg_symbol hq hl hl3 (by omega) (hn l hl hl3 hlmax)

/-- Any short odd shifted norm with a prime fourth-power divisor excludes
exponent seven throughout the first row. One such shift suffices. -/
theorem first_row_no_fourth_power {q : ℕ} (hE : IsExp7 q)
    (hlo : 39 * 10 ^ 29 ≤ q) (hhi : q ≤ 10 ^ 32) {s p : ℕ}
    (hs : Odd s) (hmax : s ≤ 10 ^ 7) (hp : p.Prime) : ¬ p ^ 4 ∣ (q + s ^ 2) / 4 := by
  intro hd
  obtain ⟨_, he⟩ := shift_seventh hE hlo hs (by omega) hp hd
  obtain ⟨l, hl, _, h139, hspl⟩ := first_row_exception_has_small_split hE.1 hp hlo hhi hs hmax he
  exact hE.no_split_le (X := 139) (by omega) hl h139 hspl

/-- Assemble cached shard proofs from the per-prime generator's numbered declarations. -/
local macro "use_shards " stem:ident n:num : term => do
  let mut proof ← `(Sieve.YCert.shardsUpTo_zero _ _ _ _)
  for i in [:n.getNat] do
    let h := Lean.mkIdent (stem.getId.appendAfter (toString i))
    proof ← `(Sieve.YCert.ShardsUpTo.succ $proof $h)
  pure proof

open Exp7.Sieve.P19249 in
private theorem full49 : Sieve.YOk (4 * 19249 ^ 7) (39 * 10 ^ 29) 252 1 :=
  c1.yOk rfl (fr := f1) (chunk := 9) (m := 288) (by decide +kernel)
    (use_shards Exp7.Sieve.P19249.c1_s 288)

open Exp7.Sieve.P19259 in
private theorem full59 : Sieve.YOk (4 * 19259 ^ 7) (39 * 10 ^ 29) 252 1 :=
  c1.yOk rfl (fr := f1) (chunk := 7) (m := 480) (by decide +kernel)
    (use_shards Exp7.Sieve.P19259.c1_s 480)

/-- The two boundary norm equations force a split prime at most 251 for every
prime conductor at or above the floor. The witness coordinates have no input upper bound. -/
theorem boundary_norm_has_small_split {p q x y : ℕ} (hp : p = 19249 ∨ p = 19259)
    (hq : q.Prime) (hlo : 39 * 10 ^ 29 ≤ q) (h8 : q % 8 = 3) (hy : 1 ≤ y)
    (he : 4 * p ^ 7 = x ^ 2 + q * y ^ 2) :
    ∃ l : ℕ, l.Prime ∧ 3 ≤ l ∧ l ≤ 251 ∧ Splits q l := by
  have small : 4 * p ^ 7 < 4 * q := by rcases hp with rfl | rfl <;> omega
  have hy1 : y = 1 := by
    by_contra hn
    have h2 : 2 ≤ y := by omega
    have := Nat.mul_le_mul_left q (Nat.pow_le_pow_left h2 2)
    omega
  subst y
  by_contra! hn
  have sol : Sieve.Sol (4 * p ^ 7) (39 * 10 ^ 29) 252 1 x := by
    refine ⟨q, he, hlo, h8, ?_⟩
    intro l hl hl3 hlmax
    exact neg_symbol hq hl hl3 (by omega) (hn l hl hl3 (by omega))
  rcases hp with rfl | rfl
  · exact full49 x sol
  · exact full59 x sol

/-- Above the first-row floor every prime below 19267 is inert under the
exponent-seven hypothesis. The two boundary primes use full norm sieves. -/
theorem first_row_no_split_below_19267 {q p : ℕ} (hE : IsExp7 q)
    (hlo : 39 * 10 ^ 29 ≤ q) (hp : p.Prime) (hlt : p < 19267) : ¬ Splits q p := by
  by_cases hsmall : p ≤ 19237
  · exact hE.no_split_le (X := 19237) (by omega) hp hsmall
  have hbound : p = 19249 ∨ p = 19259 := by
    interval_cases p <;> first | decide | norm_num at hp
  intro hs
  obtain ⟨x, y, w⟩ := hE.exists_normWitness hp (by omega) hs
  obtain ⟨l, hl, _, hl251, hsplit⟩ :=
    boundary_norm_has_small_split hbound hE.1 hlo (hE.mod_eight_of_large (by omega))
      w.y_pos w.equation
  exact hE.no_split_le (X := 251) (by omega) hl hl251 hsplit

end Exp7.ForcedNormFactors
