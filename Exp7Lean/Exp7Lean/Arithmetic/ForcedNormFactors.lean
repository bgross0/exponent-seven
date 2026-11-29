import Exp7Lean.Arithmetic.NormBounds

/-! Split primes and fourth-power obstructions from the norms `(q + s²) / 4`. -/

namespace Exp7.ForcedNormFactors

/-- An odd prime divisor of the norm splits when the conductor is prime and
the norm is strictly smaller than the conductor. -/
theorem splits_of_norm_factor {q s m p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hp2 : p ≠ 2) (hm : q + s ^ 2 = 4 * m) (hmq : m < q) (hmpos : 0 < m)
    (hd : p ∣ m) : Splits q p ∧ ¬ p ∣ s := by
  have hpq : p ≠ q := ne_of_lt (lt_of_le_of_lt (Nat.le_of_dvd hmpos hd) hmq)
  have hdq : p ∣ q + s ^ 2 := hm ▸ dvd_mul_of_dvd_right hd 4
  have hps : ¬ p ∣ s := by
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp
      ((Nat.dvd_add_left (dvd_pow h (by decide : 2 ≠ 0))).mp hdq))
  refine ⟨(splits_odd_iff q hp2).mpr ?_, hps⟩
  have hc : -(q : ℤ) ≡ (s : ℤ) ^ 2 [ZMOD (p : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add, add_comm]
    exact_mod_cast hdq
  rw [jacobiSym.mod_left' hc]
  apply jacobiSym.sq_one'
  rw [Int.gcd_natCast_natCast]
  exact (hp.coprime_iff_not_dvd.mpr hps).symm

/-- In a primitive norm witness, fourth-power divisibility forces `x = s*y`.
The two linear factors cannot both contain `p`, and each has magnitude below `p⁴`. -/
private theorem collapse {q p x y s m : ℕ} (w : NormWitness q p x y)
    (hp : p.Prime) (hp8 : 8 < p) (hs : 0 < s) (hsq : s ^ 2 ≤ q)
    (hm : q + s ^ 2 = 4 * m) (hd : p ^ 4 ∣ m) (hps : ¬ p ∣ s) :
    x = s * y := by
  have he : 4 * (p : ℤ) ^ 7 = (x : ℤ) ^ 2 + (q : ℤ) * (y : ℤ) ^ 2 := by exact_mod_cast w.equation
  have hm' : (q : ℤ) + (s : ℤ) ^ 2 = 4 * (m : ℤ) := by exact_mod_cast hm
  have hsq' : (s : ℤ) ^ 2 ≤ (q : ℤ) := by exact_mod_cast hsq
  have h8 : (8 : ℤ) < p := by exact_mod_cast hp8
  have hsy : 0 < (s : ℤ) * y := by have := w.y_pos; positivity
  have hlarge := mul_lt_mul_of_pos_right h8 (show 0 < (p : ℤ) ^ 7 by positivity)
  have hbound : (x : ℤ) + s * y < (p : ℤ) ^ 4 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    nlinarith [sq_nonneg ((x : ℤ) - s * y), mul_le_mul_of_nonneg_right hsq' (sq_nonneg (y : ℤ))]
  have identity : ((x : ℤ) - s * y) * (x + s * y) = 4 * (p : ℤ) ^ 7 - 4 * (m : ℤ) * y ^ 2 := by
    linear_combination -he - (y : ℤ) ^ 2 * hm'
  have hd' : (p : ℤ) ^ 4 ∣ (m : ℤ) := by exact_mod_cast hd
  have hprod : (p : ℤ) ^ 4 ∣ ((x : ℤ) - s * y) * (x + s * y) := by
    rw [identity]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide : 4 ≤ 7)) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd' _) _)
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have hminus : (p : ℤ) ^ 4 ∣ (x : ℤ) - s * y := by
    by_cases hmns : (p : ℤ) ∣ (x : ℤ) - s * y
    · apply hpZ.pow_dvd_of_dvd_mul_right 4 _ hprod
      intro hplus
      have htwice := dvd_sub hplus hmns
      have hr : ((x : ℤ) + s * y) - (x - s * y) = 2 * ((s : ℤ) * y) := by ring
      rw [hr] at htwice
      have hn : p ∣ 2 * (s * y) := by exact_mod_cast htwice
      rcases hp.dvd_mul.mp hn with htwo | hsy'
      · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
        omega
      · exact (hp.dvd_mul.mp hsy').elim hps (w.primitive (by omega))
    · have hplus := hpZ.pow_dvd_of_dvd_mul_left 4 hmns hprod
      exact False.elim ((not_le.mpr hbound) (Int.le_of_dvd (by positivity) hplus))
  have hx0 := Int.natCast_nonneg x
  have hzero := Int.eq_zero_of_abs_lt_dvd hminus (abs_lt.mpr (by constructor <;> linarith))
  exact_mod_cast (sub_eq_zero.mp hzero)

/-- If an odd-prime fourth power divides the norm, the only exponent-seven
possibility for `p > 8` is the pure seventh power. -/
theorem eq_seventh_of_fourth_dvd {q s m p : ℕ} (hE : IsExp7 q) (hp : p.Prime)
    (hp8 : 8 < p) (hs : 0 < s) (hsq : s ^ 2 ≤ q) (hm : q + s ^ 2 = 4 * m)
    (hd : p ^ 4 ∣ m) : m = p ^ 7 := by
  have hpos : 0 < m := by nlinarith [hE.1.pos]
  have hmq : m < q := by omega
  have hpm := dvd_trans (dvd_pow_self p (by decide : 4 ≠ 0)) hd
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hsplit, hps⟩ := splits_of_norm_factor hE.1 hp hp2 hm hmq hpos hpm
  have hpq : p ≠ q := ne_of_lt (lt_of_le_of_lt (Nat.le_of_dvd hpos hpm) hmq)
  obtain ⟨x, y, w⟩ := hE.exists_normWitness hp hpq hsplit
  have hx := collapse w hp hp8 hs hsq hm hd hps
  have he := w.equation
  rw [hx] at he
  have hy : m * y ^ 2 = p ^ 7 := by nlinarith [congrArg (fun n : ℕ ↦ n * y ^ 2) hm]
  have hydiv : y ∣ p ^ 7 := hy ▸ dvd_mul_of_dvd_right (dvd_pow_self y (by decide : 2 ≠ 0)) m
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hydiv
  have hj0 : j = 0 := by
    by_contra hj0
    exact w.primitive hp2 (hj ▸ dvd_pow_self p hj0)
  simpa [hj, hj0] using hy

/-- The two norm values have distinct odd split prime divisors for prime conductors
congruent to three modulo eight. -/
theorem two_forced_split_primes {q : ℕ} (hq : q.Prime) (h9 : 9 < q)
    (h8 : q % 8 = 3) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ p ∣ (q + 1) / 4 ∧ r ∣ (q + 9) / 4 ∧
      Splits q p ∧ Splits q r := by
  let a := (q + 1) / 4
  let b := (q + 9) / 4
  have ha : q + 1 ^ 2 = 4 * a := by dsimp [a]; omega
  have hb : q + 3 ^ 2 = 4 * b := by dsimp [b]; omega
  have hgap : b = a + 2 := by dsimp [a, b]; omega
  have ha2 : ¬ 2 ∣ a := by dsimp [a]; omega
  have hb2 : ¬ 2 ∣ b := by dsimp [b]; omega
  have hp := Nat.minFac_prime (n := a) (by omega)
  have hr := Nat.minFac_prime (n := b) (by omega)
  have hpa := Nat.minFac_dvd a
  have hrb := Nat.minFac_dvd b
  have hp2 : a.minFac ≠ 2 := fun h ↦ ha2 (h ▸ hpa)
  have hr2 : b.minFac ≠ 2 := fun h ↦ hb2 (h ▸ hrb)
  have hne : a.minFac ≠ b.minFac := by
    intro h
    have hd : a.minFac ∣ a + 2 := hgap ▸ h ▸ hrb
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((Nat.dvd_add_right hpa).mp hd))
  exact ⟨_, _, hp, hr, hne, hpa, hrb,
    (splits_of_norm_factor hq hp hp2 ha (by omega) (by omega) hpa).1,
    (splits_of_norm_factor hq hr hr2 hb (by omega) (by omega) hrb).1⟩

/-- Above the small-prime norm threshold, a fourth-power factor in either of
the two odd norms forces that norm to be a seventh power of the same prime. -/
theorem pair_fourth_dvd {q p : ℕ} (hE : IsExp7 q) (hq : 4 * 8 ^ 7 < q) (hp : p.Prime) :
    (p ^ 4 ∣ (q + 1) / 4 → (q + 1) / 4 = p ^ 7) ∧
    (p ^ 4 ∣ (q + 9) / 4 → (q + 9) / 4 = p ^ 7) := by
  have h8 := hE.mod_eight_of_large (by omega)
  have side (s m : ℕ) (hs : 0 < s) (hsq : s ^ 2 ≤ q) (hm : q + s ^ 2 = 4 * m)
      (hodd : ¬ 2 ∣ m) (hd : p ^ 4 ∣ m) : m = p ^ 7 := by
    have hpm := dvd_trans (dvd_pow_self p (by decide : 4 ≠ 0)) hd
    have hp2 : p ≠ 2 := fun h ↦ hodd (h ▸ hpm)
    have hpos : 0 < m := by omega
    have hmq : m < q := by omega
    have hspl := (splits_of_norm_factor hE.1 hp hp2 hm hmq hpos hpm).1
    have hpq : p ≠ q := ne_of_lt (lt_of_le_of_lt (Nat.le_of_dvd hpos hpm) hmq)
    have hp8 : 8 < p := by
      by_contra! hsmall
      have := hE.le_of_split hp hpq hspl
      have := Nat.pow_le_pow_left hsmall 7
      omega
    exact eq_seventh_of_fourth_dvd hE hp hp8 hs hsq hm hd
  exact ⟨side 1 _ (by decide) (by omega) (by omega) (by omega),
    side 3 _ (by decide) (by omega) (by omega) (by omega)⟩

private theorem seventh_gap {a b : ℕ} (hlt : a < b) : a ^ 7 + a ^ 6 ≤ b ^ 7 := calc
  a ^ 7 + a ^ 6 = a ^ 6 * (a + 1) := by ring
  _ ≤ (a + 1) ^ 6 * (a + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 6)
  _ = (a + 1) ^ 7 := by ring
  _ ≤ b ^ 7 := Nat.pow_le_pow_left (by omega) 7

/-- The two norm values differ by two, so they cannot both be seventh powers
of primes. At least one therefore has no prime fourth-power divisor. -/
theorem one_norm_fourth_free {q : ℕ} (hE : IsExp7 q) (hq : 4 * 8 ^ 7 < q) :
    (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ (q + 1) / 4) ∨
    (∀ r : ℕ, r.Prime → ¬ r ^ 4 ∣ (q + 9) / 4) := by
  by_contra! h
  obtain ⟨⟨p, hp, hd⟩,⟨r, hr, he⟩⟩ := h
  have h₁ := (pair_fourth_dvd hE hq hp).1 hd
  have h₂ := (pair_fourth_dvd hE hq hr).2 he
  have hgap : p ^ 7 + 2 = r ^ 7 := by omega
  have hlt : p < r := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 7
    omega
  have := seventh_gap hlt
  have := Nat.pow_le_pow_left hp.two_le 6
  omega


/-- A short square root of `-q` modulo `4*p⁴` rules out exponent seven
as soon as its norm is strictly below `p⁷`. -/
theorem not_isExp7_of_short_root {q s p : ℕ} (hp : p.Prime) (hp8 : 8 < p)
    (hs : 0 < s) (hsq : s ^ 2 ≤ q) (hd : 4 * p ^ 4 ∣ q + s ^ 2) (hlt : q + s ^ 2 < 4 * p ^ 7) :
    ¬ IsExp7 q := by
  intro hE
  obtain ⟨k, hk⟩ := hd
  have hm : q + s ^ 2 = 4 * (p ^ 4 * k) := by rw [hk]; ring
  have := eq_seventh_of_fourth_dvd hE hp hp8 hs hsq hm (dvd_mul_right _ _)
  omega

/-- A single prime supplies an explicit first-row exclusion for every shift
through 10¹⁵ whose square satisfies the congruence. -/
theorem first_row_short_root_30649 {q s : ℕ} (hlo : 39 * 10 ^ 29 ≤ q) (hhi : q ≤ 10 ^ 32)
    (hs : 0 < s) (hsmax : s ≤ 10 ^ 15) (hd : 4 * 30649 ^ 4 ∣ q + s ^ 2) : ¬ IsExp7 q := by
  have := Nat.pow_le_pow_left hsmax 2
  exact not_isExp7_of_short_root (by norm_num : Nat.Prime 30649) (by decide) hs
    (by omega) hd (by omega)

/-- On the first conductor interval, every prime at least 30579 is already
too large for its seventh power to equal either of the first two norms. -/
theorem first_row_exclusion {q p : ℕ} (hlo : 39 * 10 ^ 29 ≤ q) (hhi : q ≤ 10 ^ 32)
    (hp : p.Prime) (hlarge : 30579 ≤ p)
    (hd : p ^ 4 ∣ (q + 1) / 4 ∨ p ^ 4 ∣ (q + 9) / 4) : ¬ IsExp7 q := by
  intro hE
  obtain ⟨ha, hb⟩ := pair_fourth_dvd hE (by omega) hp
  have hpow := Nat.pow_le_pow_left hlarge 7
  rcases hd with h | h
  · have := ha h
    omega
  · have := hb h
    omega

/-- For any odd shift in the window, the prime beneath a fourth-power factor
must exceed 19000 and determines the entire norm. -/
private theorem shift_seventh {q p s : ℕ} (hE : IsExp7 q) (hlo : 39 * 10 ^ 29 ≤ q)
    (hs : Odd s) (hmax : s ≤ 10 ^ 13) (hp : p.Prime) (hd : p ^ 4 ∣ (q + s ^ 2) / 4) :
    19000 < p ∧ q + s ^ 2 = 4 * p ^ 7 := by
  have h8 := hE.mod_eight_of_large (by omega)
  have hspos := hs.pos
  have hsqpos : 0 < s ^ 2 := by positivity
  have hres := Nat.eight_dvd_sq_sub_one_of_odd hs
  have hsq := Nat.pow_le_pow_left hmax 2
  let m := (q + s ^ 2) / 4
  have hm : q + s ^ 2 = 4 * m := by dsimp [m]; omega
  have hodd : ¬ 2 ∣ m := by omega
  have hpm : p ∣ m := dvd_trans (dvd_pow_self p (by decide : 4 ≠ 0)) hd
  have hp2 : p ≠ 2 := fun h ↦ hodd (h ▸ hpm)
  have hsplit := (splits_of_norm_factor hE.1 hp hp2 hm (by omega) (by omega) hpm).1
  have hp19 : 19000 < p := by
    by_contra! hsmall
    exact hE.no_split_le (X := 19000) (by omega) hp hsmall hsplit
  have heq := eq_seventh_of_fourth_dvd hE hp (by omega) hspos (by omega) hm hd
  exact ⟨hp19, heq ▸ hm⟩

/-- Among the five trillion positive odd shifts through 10¹³, at most one
can yield a norm divisible by a prime fourth power for an exponent-seven
conductor at or above the first-row floor. -/
theorem unique_fourth_power_shift {q s t p r : ℕ} (hE : IsExp7 q) (hlo : 39 * 10 ^ 29 ≤ q)
    (hs : Odd s) (hsmax : s ≤ 10 ^ 13) (ht : Odd t) (htmax : t ≤ 10 ^ 13)
    (hp : p.Prime) (hr : r.Prime) (hd : p ^ 4 ∣ (q + s ^ 2) / 4) (he : r ^ 4 ∣ (q + t ^ 2) / 4) :
    s = t := by
  obtain ⟨hp19, ha⟩ := shift_seventh hE hlo hs hsmax hp hd
  obtain ⟨hr19, hb⟩ := shift_seventh hE hlo ht htmax hr he
  have gap (a b : ℕ) (hle : a < b) (ha19 : 19000 < a) :
      4 * a ^ 7 + (10 ^ 13) ^ 2 < 4 * b ^ 7 := by
    have := seventh_gap hle
    have := Nat.pow_le_pow_left (show 19000 ≤ a by omega) 6
    omega
  have hs2 := Nat.pow_le_pow_left hsmax 2
  have ht2 := Nat.pow_le_pow_left htmax 2
  rcases lt_trichotomy p r with h | h | h
  · have := gap p r h hp19
    omega
  · subst r
    have hst : s ^ 2 = t ^ 2 := by omega
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hst
  · have := gap r p h hr19
    omega

end Exp7.ForcedNormFactors
