import Exp7Lean.Arithmetic.NormBounds

/-! A prime cube in a shifted norm produces a second integral norm
representation, with right-hand side determined by the complementary factor. -/

namespace Exp7.ForcedNormFactors

/-- Orient the two factors so that the full prime power divides one of them.
The norm identity then gives the same divisibility for the other coordinate
of the quadratic product. -/
private theorem oriented_product {p : ℕ} (hp : p.Prime) {a b x y q : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (hx : ¬ (p : ℤ) ∣ x) (h2 : ¬ (p : ℤ) ∣ 2)
    (ha : (p : ℤ) ^ 6 ∣ a ^ 2 + q * b ^ 2)
    (hw : (p : ℤ) ^ 6 ∣ x ^ 2 + q * y ^ 2) :
    ∃ t : ℤ, (t = b ∨ t = -b) ∧
      (p : ℤ) ^ 6 ∣ a * y + t * x ∧ (p : ℤ) ^ 6 ∣ a * x - q * t * y := by
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have hprod : (p : ℤ) ^ 6 ∣ (a * y - b * x) * (a * y + b * x) := by
    convert dvd_sub (dvd_mul_of_dvd_left ha (y ^ 2)) (dvd_mul_of_dvd_left hw (b ^ 2)) using 1
    ring
  have hsign : ∃ t : ℤ, (t = b ∨ t = -b) ∧ (p : ℤ) ^ 6 ∣ a * y + t * x := by
    by_cases hm : (p : ℤ) ∣ a * y - b * x
    · have hplus : ¬ (p : ℤ) ∣ a * y + b * x := by
        intro h
        have hd := dvd_sub h hm
        have hid : a * y + b * x - (a * y - b * x) = 2 * (b * x) := by ring
        rw [hid] at hd
        exact (hpZ.dvd_mul.mp hd).elim h2 (fun hbx ↦ (hpZ.dvd_mul.mp hbx).elim hb hx)
      refine ⟨-b, Or.inr rfl, ?_⟩
      simpa [sub_eq_add_neg] using hpZ.pow_dvd_of_dvd_mul_right 6 hplus hprod
    · exact ⟨b, Or.inl rfl, hpZ.pow_dvd_of_dvd_mul_left 6 hm hprod⟩
  obtain ⟨t, ht, hd⟩ := hsign
  have htnd : ¬ (p : ℤ) ∣ t := by rcases ht with rfl | rfl <;> simpa using hb
  have hat : (p : ℤ) ^ 6 ∣ a ^ 2 + q * t ^ 2 := by rcases ht with rfl | rfl <;> simpa using ha
  refine ⟨t, ht, hd, hpZ.pow_dvd_of_dvd_mul_left 6 htnd ?_⟩
  convert dvd_sub (dvd_mul_of_dvd_right hd a) (dvd_mul_of_dvd_left hat y) using 1
  ring

/-- Recover the factor two in both integral coordinates of the product. -/
private theorem even_coordinates {p q a t x y c d : ℤ}
    (hp : Odd p) (hq : Odd q) (hn : 2 ∣ a ^ 2 + q * t ^ 2)
    (hw : 4 * p ^ 7 = x ^ 2 + q * y ^ 2)
    (hc : a * x - q * t * y = p ^ 6 * c) (hd : a * y + t * x = p ^ 6 * d) : 2 ∣ c ∧ 2 ∣ d := by
  have ho (z : ℤ) (h : Odd z) : (z : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := h
    rw [hk]
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide]
    ring
  have w := congrArg (fun n : ℤ ↦ (n : ZMod 2)) hw
  have v := congrArg (fun n : ℤ ↦ (n : ZMod 2)) hc
  have u := congrArg (fun n : ℤ ↦ (n : ZMod 2)) hd
  push_cast at w v u
  rw [ho p hp, ho q hq] at w
  rw [ho p hp, ho q hq] at v
  rw [ho p hp] at u
  have n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn
  push_cast at n
  rw [ho q hq] at n
  have hz (a t x y c d : ZMod 2) (n : a ^ 2 + 1 * t ^ 2 = 0) (w : 4 * 1 ^ 7 = x ^ 2 + 1 * y ^ 2)
      (v : a * x - 1 * t * y = 1 ^ 6 * c) (u : a * y + t * x = 1 ^ 6 * d) : c = 0 ∧ d = 0 := by
    have par (i j : ZMod 2) (h : i ^ 2 + 1 * j ^ 2 = 0) : i = j := by decide +revert
    have eat := par a t n
    have exy := par x y (by simpa [show (4 : ZMod 2) = 0 by decide] using w.symm)
    subst t y
    simp only [one_mul, one_pow, sub_self] at v u
    exact ⟨v.symm, by rw [← u, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]⟩
  obtain ⟨hc0, hd0⟩ := hz _ _ _ _ _ _ n w v u
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd0⟩

/-- If an odd unramified prime cube divides a binary norm with second input
coprime to the prime, the cofactor supplies another integral representation.
There is no size bound on either input. -/
theorem norm_of_cube_factor {q s v p u : ℕ} (hE : IsExp7 q) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpq : p ≠ q) (hpv : ¬ p ∣ v) (hu : 0 < u)
    (hm : q * v ^ 2 + s ^ 2 = 4 * (p ^ 3 * u)) :
    ∃ X Y : ℤ, Y ≠ 0 ∧ X ^ 2 + (q : ℤ) * Y ^ 2 = 4 * (p : ℤ) * u ^ 2 := by
  have hpm := dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 3 ≠ 0)) u
  have hsum : p ∣ q * v ^ 2 + s ^ 2 := hm ▸ dvd_mul_of_dvd_right hpm 4
  have hpndq := fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hE.1).mp h)
  have hps : ¬ p ∣ s := by
    intro h
    have hd := (Nat.dvd_add_left (dvd_pow h (by decide : 2 ≠ 0))).mp hsum
    exact (hp.dvd_mul.mp hd).elim hpndq (fun hv ↦ hpv (hp.dvd_of_dvd_pow hv))
  have hsquare (n : ℕ) (hn : ¬ p ∣ n) : jacobiSym ((n : ℤ) ^ 2) p = 1 := by
    apply jacobiSym.sq_one'
    rw [Int.gcd_natCast_natCast]
    exact (hp.coprime_iff_not_dvd.mpr hn).symm
  have hsp : Splits q p := by
    apply (splits_odd_iff q hp2).mpr
    have hcong : -(q : ℤ) * (v : ℤ) ^ 2 ≡ (s : ℤ) ^ 2 [ZMOD (p : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      rw [neg_mul, sub_neg_eq_add, add_comm]
      exact_mod_cast hsum
    have h := jacobiSym.mod_left' hcong
    rwa [jacobiSym.mul_left, hsquare v hpv, hsquare s hps, mul_one] at h
  obtain ⟨x, y, w⟩ := hE.exists_normWitness hp hpq hsp
  have he : 4 * (p : ℤ) ^ 7 = (x : ℤ) ^ 2 + (q : ℤ) * y ^ 2 := by exact_mod_cast w.equation
  have hm' : (q : ℤ) * (v : ℤ) ^ 2 + (s : ℤ) ^ 2 = 4 * ((p : ℤ) ^ 3 * u) := by exact_mod_cast hm
  let a := (s : ℤ) ^ 2 - 2 * ((p : ℤ) ^ 3 * u)
  have hn : a ^ 2 + (q : ℤ) * ((s : ℤ) * v) ^ 2 = 4 * (p : ℤ) ^ 6 * u ^ 2 := by
    dsimp [a]
    linear_combination (s : ℤ) ^ 2 * hm'
  have hp6 : (p : ℤ) ^ 6 ∣ a ^ 2 + (q : ℤ) * ((s : ℤ) * v) ^ 2 := by
    rw [hn]; exact ⟨4 * (u : ℤ) ^ 2, by ring⟩
  have hw6 : (p : ℤ) ^ 6 ∣ (x : ℤ) ^ 2 + (q : ℤ) * y ^ 2 := by
    rw [← he]; exact ⟨4 * (p : ℤ), by ring⟩
  have h2 : ¬ p ∣ 2 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  obtain ⟨t, ht, ⟨d, hd⟩, ⟨c, hc⟩⟩ := oriented_product hp
    (by exact_mod_cast (fun h ↦ (hp.dvd_mul.mp h).elim hps hpv : ¬ p ∣ s * v))
    (by exact_mod_cast w.not_dvd_x hp hp2 hE.1 hpq) (by exact_mod_cast h2) hp6 hw6
  have hq4 := hE.2.1
  have hqo : Odd q := ⟨q / 2, by omega⟩
  have hn' : a ^ 2 + (q : ℤ) * t ^ 2 = 4 * (p : ℤ) ^ 6 * u ^ 2 := by
    rcases ht with rfl | rfl <;> simpa using hn
  have heven : 2 ∣ a ^ 2 + (q : ℤ) * t ^ 2 := ⟨2 * (p : ℤ) ^ 6 * u ^ 2, by rw [hn']; ring⟩
  obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ := even_coordinates
    (by exact_mod_cast hp.odd_of_ne_two hp2) (by exact_mod_cast hqo) heven he hc hd
  have hid : (a * x - q * t * y) ^ 2 + (q : ℤ) * (a * y + t * x) ^ 2 =
      (a ^ 2 + q * t ^ 2) * ((x : ℤ) ^ 2 + q * y ^ 2) := by ring
  rw [hc, hd, hX, hY, hn', ← he] at hid
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hnorm : X ^ 2 + (q : ℤ) * Y ^ 2 = 4 * (p : ℤ) * u ^ 2 := by
    apply mul_left_cancel₀ (show (4 * (p : ℤ) ^ 12) ≠ 0 by positivity)
    linear_combination hid
  refine ⟨X, Y, ?_, hnorm⟩
  intro h0
  rw [h0] at hnorm
  have hu0 := hu.ne'
  have hXsq : (X : ℚ) ^ 2 = 4 * (p : ℚ) * u ^ 2 := by
    exact_mod_cast (show X ^ 2 = 4 * (p : ℤ) * u ^ 2 by simpa using hnorm)
  apply (Nat.prime_iff_prime_int.mp hp).not_isSquare
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(X : ℚ) / (2 * u), ?_⟩
  push_cast
  field_simp
  nlinarith only [hXsq]

/-- Bounding the second coordinate gives an integer-only exclusion test. -/
theorem conductor_le_of_cube_factor {q s v p u : ℕ} (hE : IsExp7 q) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpq : p ≠ q) (hpv : ¬ p ∣ v) (hu : 0 < u)
    (hm : q * v ^ 2 + s ^ 2 = 4 * (p ^ 3 * u)) : q ≤ 4 * p * u ^ 2 := by
  obtain ⟨X, Y, hY, h⟩ := norm_of_cube_factor hE hp hp2 hpq hpv hu hm
  have hy1 : (1 : ℤ) ≤ Y ^ 2 := by have := sq_pos_of_ne_zero hY; omega
  exact_mod_cast (show (q : ℤ) ≤ 4 * (p : ℤ) * u ^ 2 by
    nlinarith only [h, sq_nonneg X, mul_le_mul_of_nonneg_left hy1 (Int.natCast_nonneg q)])

/-- When the new norm is below `4q`, the only possible nonzero second
coordinates are `±1`. The residual must be an integer square. -/
theorem residual_square_of_cube_factor {q s v p u : ℕ} (hE : IsExp7 q) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpq : p ≠ q) (hpv : ¬ p ∣ v) (hu : 0 < u)
    (hm : q * v ^ 2 + s ^ 2 = 4 * (p ^ 3 * u)) (hsmall : 4 * p * u ^ 2 < 4 * q) :
    IsSquare (4 * (p : ℤ) * u ^ 2 - q) := by
  obtain ⟨X, Y, hY, he⟩ := norm_of_cube_factor hE hp hp2 hpq hpv hu hm
  have hlt : 4 * (p : ℤ) * u ^ 2 < 4 * q := by exact_mod_cast hsmall
  have hy : Y ^ 2 < 4 := by
    by_contra! hh
    nlinarith only [sq_nonneg X, he, hlt, mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg q)]
  have hy1 : Y ^ 2 = 1 := by
    have h₁ : -2 < Y := by nlinarith [sq_nonneg (Y + 2)]
    have h₂ : Y < 2 := by nlinarith [sq_nonneg (Y - 2)]
    rcases (show Y = -1 ∨ Y = 1 by omega) with h | h <;> rw [h] <;> norm_num
  exact ⟨X, by rw [hy1] at he; nlinarith only [he]⟩

/-- Test every possible nonzero second coordinate of a norm of size `H`.
The upper limit includes equality when `H / q` is a square. -/
def possibleNorm (q H : ℕ) : Bool :=
  (List.range (H / q).sqrt).any fun k ↦
    let residual := H - q * (k + 1) ^ 2
    decide (residual.sqrt ^ 2 = residual)

/-- Exact specification of the finite square test for a positive conductor. -/
theorem possibleNorm_eq_true {q H : ℕ} (hq : 0 < q) :
    possibleNorm q H = true ↔ ∃ X Y : ℤ, Y ≠ 0 ∧ X ^ 2 + (q : ℤ) * Y ^ 2 = H := by
  simp only [possibleNorm, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, h⟩
    have hb := (Nat.le_div_iff_mul_le hq).mp (Nat.le_sqrt'.mp (Nat.succ_le_of_lt hk))
    rw [mul_comm, Nat.succ_eq_add_one] at hb
    have hn : (H - q * (k + 1) ^ 2).sqrt ^ 2 + q * (k + 1) ^ 2 = H := by omega
    refine ⟨↑(H - q * (k + 1) ^ 2).sqrt, ↑(k + 1 : ℕ), by positivity, ?_⟩
    exact_mod_cast hn
  · rintro ⟨X, Y, hY, he⟩
    have hn : X.natAbs ^ 2 + q * Y.natAbs ^ 2 = H := by
      have hqy := mul_nonneg (Int.natCast_nonneg q) (sq_nonneg Y)
      simpa [Int.natAbs_add_of_nonneg (sq_nonneg X) hqy,
        Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs he
    have hpos : 0 < Y.natAbs := Int.natAbs_pos.mpr hY
    have hb := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hq).mpr
      (show Y.natAbs ^ 2 * q ≤ H by rw [mul_comm]; omega))
    refine ⟨Y.natAbs - 1, by omega, ?_⟩
    rw [show Y.natAbs - 1 + 1 = Y.natAbs by omega,
      show H - q * Y.natAbs ^ 2 = X.natAbs ^ 2 by omega]
    simp

/-- A failed finite square test discharges the entire binary cube obstruction. -/
theorem not_isExp7_of_cube_check {q s v p u : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpq : p ≠ q) (hpv : ¬ p ∣ v) (hu : 0 < u) (hm : q * v ^ 2 + s ^ 2 = 4 * (p ^ 3 * u))
    (hcheck : possibleNorm q (4 * p * u ^ 2) = false) : ¬ IsExp7 q := by
  intro hE
  obtain ⟨X, Y, hY, he⟩ := norm_of_cube_factor hE hp hp2 hpq hpv hu hm
  have h := (possibleNorm_eq_true (H := 4 * p * u ^ 2) hE.1.pos).mpr
    ⟨X, Y, hY, by simpa using he⟩
  simp [hcheck] at h

/-- A cube at a short odd shift imposes an exact fifth-power bound. -/
theorem fifth_power_bound_of_shift_cube {q s p : ℕ} (hE : IsExp7 q) (hp : p.Prime)
    (hp2 : p ≠ 2) (hs : Odd s) (hsq : s ^ 2 ≤ q) (hd : p ^ 3 ∣ (q + s ^ 2) / 4) :
    4 * q * p ^ 5 ≤ (q + s ^ 2) ^ 2 := by
  have h4 := hE.2.1
  have hspos := hs.pos
  have hs2pos : 0 < s ^ 2 := by positivity
  have hsmod := Nat.eight_dvd_sq_sub_one_of_odd hs
  obtain ⟨u, hu⟩ := hd
  have hm : q + s ^ 2 = 4 * (p ^ 3 * u) := by omega
  have hpos : 0 < p ^ 3 * u := by have := hE.1.pos; omega
  have hp_le := Nat.le_of_dvd hpos (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 3 ≠ 0)) u)
  have hpq : p ≠ q := by omega
  have hu0 : 0 < u := Nat.pos_of_mul_pos_left hpos
  have h := conductor_le_of_cube_factor (s := s) (v := 1) hE hp hp2 hpq
    hp.not_dvd_one hu0 (by simpa using hm)
  calc
    4 * q * p ^ 5 ≤ 4 * (4 * p * u ^ 2) * p ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = (q + s ^ 2) ^ 2 := by rw [hm]; ring

/-- On the full first row, a prime of at least 1903654 cannot occur even
cubically at an odd shift through ten million. -/
theorem first_row_no_large_cube {q s p : ℕ} (hE : IsExp7 q)
    (hlo : 39 * 10 ^ 29 ≤ q) (hhi : q ≤ 10 ^ 32) (hs : Odd s) (hmax : s ≤ 10 ^ 7)
    (hp : p.Prime) (hlarge : 1903654 ≤ p) : ¬ p ^ 3 ∣ (q + s ^ 2) / 4 := by
  intro hd
  have hsq := Nat.pow_le_pow_left hmax 2
  have h := fifth_power_bound_of_shift_cube hE hp (by omega) hs (by omega) hd
  have hnear : 10 ^ 12 * (q + s ^ 2) ≤ (10 ^ 12 + 1) * q := by omega
  have hb := Nat.pow_le_pow_left hnear 2
  have hp5 := Nat.pow_le_pow_left hlarge 5
  have hc : (10 ^ 12 + 1) ^ 2 * q < 4 * (10 ^ 12) ^ 2 * p ^ 5 := by omega
  have hqpos := hE.1.pos
  nlinarith only [hb, Nat.mul_lt_mul_of_pos_left hc hqpos, Nat.mul_le_mul_left ((10 ^ 12) ^ 2) h]

end Exp7.ForcedNormFactors
