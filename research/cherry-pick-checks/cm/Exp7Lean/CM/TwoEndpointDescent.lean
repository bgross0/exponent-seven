import Exp7Lean.CM.ShortTwoIsogeny

/-!
# Two endpoint invariants recover the marked two-isogeny parameter

Candidate, pending the scoped Lean compiler and axiom audit. No CM
algebraicity or reciprocity theorem is assumed implicitly.
-/

noncomputable section

namespace Exp7.CM.ShortTwoIsogeny

variable {F : Type*} [Field F]

def shortJ (a b : F) : F := 6912 * a ^ 3 / (4 * a ^ 3 + 27 * b ^ 2)

def twoParameter (a e : F) : F :=
  -256 * (a + 3 * e ^ 2) / (4 * a + 3 * e ^ 2)

/-- Both endpoint j formulas for the actual short Velu coefficients. -/
theorem twoParameter_j_pair [CharZero F] (a e : F)
    (hB : a + 3 * e ^ 2 ≠ 0) (hC : 4 * a + 3 * e ^ 2 ≠ 0) :
    (twoParameter a e + 256) ^ 3 =
        shortJ a (-e ^ 3 - a * e) * twoParameter a e ^ 2 ∧
    (twoParameter a e + 16) ^ 3 =
        shortJ (-4 * a - 15 * e ^ 2) (-22 * e ^ 3 - 8 * a * e) *
          twoParameter a e := by
  have hs : 4 * a ^ 3 + 27 * (-e ^ 3 - a * e) ^ 2 =
      (a + 3 * e ^ 2) ^ 2 * (4 * a + 3 * e ^ 2) := by ring
  have ht : 4 * (-4 * a - 15 * e ^ 2) ^ 3 +
      27 * (-22 * e ^ 3 - 8 * a * e) ^ 2 =
      -16 * (a + 3 * e ^ 2) * (4 * a + 3 * e ^ 2) ^ 2 := by ring
  have shift256 : twoParameter a e + 256 =
      768 * a / (4 * a + 3 * e ^ 2) := by
    apply (eq_div_iff hC).2
    unfold twoParameter
    rw [add_mul, div_mul_cancel₀ _ hC]
    ring
  have shift16 : twoParameter a e + 16 =
      48 * (-4 * a - 15 * e ^ 2) / (4 * a + 3 * e ^ 2) := by
    apply (eq_div_iff hC).2
    unfold twoParameter
    rw [add_mul, div_mul_cancel₀ _ hC]
    ring
  -- Abstract the denominator factors before invoking field_simp.
  have source (A B C : F) (hB : B ≠ 0) (hC : C ≠ 0) :
      (768 * A / C) ^ 3 =
        (6912 * A ^ 3 / (B ^ 2 * C)) * (-256 * B / C) ^ 2 := by
    field_simp [hB, hC] <;> ring
  have dest (A B C : F) (hB : B ≠ 0) (hC : C ≠ 0) :
      (48 * A / C) ^ 3 =
        (6912 * A ^ 3 / (-16 * B * C ^ 2)) * (-256 * B / C) := by
    field_simp [hB, hC] <;> ring
  constructor
  · rw [shift256]
    unfold shortJ twoParameter
    rw [hs]
    exact source a _ _ hB hC
  · rw [shift16]
    unfold shortJ twoParameter
    rw [ht]
    exact dest (-4 * a - 15 * e ^ 2) _ _ hB hC

def pairDen (j k : F) : F :=
  (720 - j) ^ 2 * (768 - k) - (720 - j) * 16773120 -
    (48 * (720 - j) - (195840 + k)) * (195840 + k)

def pairNum (j k : F) : F :=
  4096 * (720 - j) ^ 2 -
    (48 * (720 - j) - (195840 + k)) * 16773120

/-- The first subresultant of the two endpoint cubics, with explicit
coefficients. It is linear in the marked modular parameter. -/
theorem twoParameter_linear (j k t : F)
    (hj : (t + 256) ^ 3 = j * t ^ 2)
    (hk : (t + 16) ^ 3 = k * t) :
    pairDen j k * t + pairNum j k = 0 := by
  calc
    _ = (720 - j) ^ 2 * ((t + 16) ^ 3 - k * t) -
        ((720 - j) * t + 48 * (720 - j) - (195840 + k)) *
          (((t + 256) ^ 3 - j * t ^ 2) -
            ((t + 16) ^ 3 - k * t)) := by
      unfold pairDen pairNum
      ring
    _ = 0 := by rw [hj, hk]; ring

theorem twoParameter_recover (j k t : F)
    (hj : (t + 256) ^ 3 = j * t ^ 2)
    (hk : (t + 16) ^ 3 = k * t)
    (hd : pairDen j k ≠ 0) :
    t = -pairNum j k / pairDen j k := by
  apply (eq_div_iff hd).2
  have h := twoParameter_linear j k t hj hk
  linear_combination h

/-- Recovery takes place in the field of the two endpoints themselves. -/
theorem twoParameter_descends {K : Type*} [Field K]
    (i : F →+* K) (j k : F) (t : K)
    (hj : (t + 256) ^ 3 = i j * t ^ 2)
    (hk : (t + 16) ^ 3 = i k * t)
    (hd : pairDen (i j) (i k) ≠ 0) :
    ∃ u : F, i u = t := by
  refine ⟨-pairNum j k / pairDen j k, ?_⟩
  rw [twoParameter_recover (i j) (i k) t hj hk hd]
  simp [pairDen, pairNum, map_ofNat]

/-- The exceptional locus of the rational inverse is explicit. -/
theorem twoParameter_den_factor [CharZero F] (j k t : F)
    (ht : t ≠ 0)
    (hj : (t + 256) ^ 3 = j * t ^ 2)
    (hk : (t + 16) ^ 3 = k * t) :
    pairDen j k * t ^ 5 =
      -16777216 * (t ^ 2 + 47 * t + 4096) *
        (t ^ 4 + 49 * t ^ 3 + 192561 * t ^ 2 + 200704 * t + 16777216) := by
  have hj' : j = (t + 256) ^ 3 / t ^ 2 :=
    (eq_div_iff (pow_ne_zero _ ht)).2 hj.symm
  have hk' : k = (t + 16) ^ 3 / t := (eq_div_iff ht).2 hk.symm
  rw [hj', hk']
  unfold pairDen
  field_simp [ht] <;> ring

/-- Failure of the inverse forces the source j to satisfy a polynomial
of degree at most two. This excludes the degree-seven CM case once
the singular-modulus degree is established. -/
theorem twoParameter_exception [CharZero F] (j k t : F)
    (ht : t ≠ 0)
    (hj : (t + 256) ^ 3 = j * t ^ 2)
    (hk : (t + 16) ^ 3 = k * t)
    (hd : pairDen j k = 0) :
    j = -3375 ∨ j ^ 2 + 191025 * j - 121287375 = 0 := by
  have hf := twoParameter_den_factor j k t ht hj hk
  rw [hd, zero_mul, mul_assoc] at hf
  have hc : (-16777216 : F) ≠ 0 := by norm_num
  have hp := (mul_eq_zero.mp hf.symm).resolve_left hc
  rcases mul_eq_zero.mp hp with h2 | h4
  · left
    have h : (j + 3375) * t ^ 2 =
        (t + 4096) * (t ^ 2 + 47 * t + 4096) := by
      linear_combination -hj
    rw [h2, mul_zero] at h
    have hz := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ ht)
    linear_combination hz
  · right
    have hj' : j = (t + 256) ^ 3 / t ^ 2 :=
      (eq_div_iff (pow_ne_zero _ ht)).2 hj.symm
    have h : (j ^ 2 + 191025 * j - 121287375) * t ^ 4 =
        (t ^ 2 + 192512 * t + 16777216) *
          (t ^ 4 + 49 * t ^ 3 + 192561 * t ^ 2 + 200704 * t + 16777216) := by
      rw [hj']
      field_simp [ht] <;> ring
    rw [h4, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ ht)

/-- Recover the kernel-normalized short coefficient without choosing
a square or fourth root over the arithmetic base field. -/
theorem twoParameter_normalized_a (a e : F)
    (he : e ≠ 0) (hC : 4 * a + 3 * e ^ 2 ≠ 0)
    (hd : 4 * twoParameter a e + 256 ≠ 0) :
    a / e ^ 2 = -(3 * twoParameter a e + 768) /
      (4 * twoParameter a e + 256) := by
  have h : (4 * twoParameter a e + 256) * a =
      -(3 * twoParameter a e + 768) * e ^ 2 := by
    unfold twoParameter
    field_simp [hC] <;> ring
  apply (eq_div_iff hd).2
  field_simp [he] <;> linear_combination h

end Exp7.CM.ShortTwoIsogeny
