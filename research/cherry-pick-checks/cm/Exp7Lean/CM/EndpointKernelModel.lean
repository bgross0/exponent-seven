import Exp7Lean.CM.ShortTwoDescent
import Exp7Lean.CM.TwoEndpointDescent

/-!
# Marked kernel normalization over the endpoint field

The final result constructs an actual degree-two isogeny over the field
containing the two endpoint invariants, subject to explicit nonexception
hypotheses. It does not assume a fourth root or a square root in that field.
Compatibility with the analytic period map and global twists is separate.
Candidate until the scoped compiler and axiom audit accept this file.
-/

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti

namespace Exp7.CM.ShortTwoIsogeny

variable {F K : Type*} [Field F] [Field K]

def kernelModel (r : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, r, -1-r⟩

theorem kernelModel_discriminant (r : F) :
    (kernelModel r).Δ = -16 * (r + 3) ^ 2 * (4 * r + 3) := by
  simp [kernelModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

theorem kernelModel_elliptic [CharZero F] (r : F)
    (hB : r + 3 ≠ 0) (hC : 4 * r + 3 ≠ 0) :
    (kernelModel r).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  rw [kernelModel_discriminant]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hB)) hC

/-- The normalized model has a rational kernel point at (1,0).
The earlier actual Vélu construction applies over F itself. -/
theorem kernelModel_isogeny [CharZero F] (r : F)
    (hB : r + 3 ≠ 0) (hC : 4 * r + 3 ≠ 0) :
    ∃ φ : TauCeti.Isogeny (kernelModel r).toAffine (target r 1).toAffine,
      φ.degree = 2 := by
  classical
  let W := (kernelModel r).toAffine
  letI : W.IsElliptic := kernelModel_elliptic r hB hC
  have h₁ : W.a₁ = 0 := rfl
  have h₂ : W.a₂ = 0 := rfl
  have h₃ : W.a₃ = 0 := rfl
  have he : (1 : F) ^ 3 + W.a₄ * 1 + W.a₆ = 0 := by
    change (1 : F) ^ 3 + r * 1 + (-1-r) = 0
    ring
  obtain ⟨φ, hdeg, _, _⟩ := exists_isogeny_of_rational_root W h₁ h₂ h₃ 1 he
  exact ⟨φ, hdeg⟩

theorem twoParameter_nonzero [CharZero K] (a e : K)
    (hB : a + 3 * e ^ 2 ≠ 0) (hC : 4 * a + 3 * e ^ 2 ≠ 0) :
    twoParameter a e ≠ 0 := by
  unfold twoParameter
  exact div_ne_zero (mul_ne_zero (by norm_num) hB) hC

theorem twoParameter_normalization_den [CharZero K] (a e : K)
    (he : e ≠ 0) (hC : 4 * a + 3 * e ^ 2 ≠ 0) :
    4 * twoParameter a e + 256 ≠ 0 := by
  have h : (4 * twoParameter a e + 256) * (4 * a + 3 * e ^ 2) =
      -2304 * e ^ 2 := by
    unfold twoParameter
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hC]
    ring
  intro hz
  rw [hz, zero_mul] at h
  exact (mul_ne_zero (by norm_num : (-2304 : K) ≠ 0) (pow_ne_zero _ he)) h.symm

/-- The exceptional source values, not an unexplained denominator
assumption, are the only additional restrictions on recovery. -/
theorem endpoint_kernel_coefficient [CharZero K]
    (i : F →+* K) (j k : F) (a e : K)
    (he : e ≠ 0) (hB : a + 3 * e ^ 2 ≠ 0)
    (hC : 4 * a + 3 * e ^ 2 ≠ 0)
    (hj : shortJ a (-e ^ 3 - a * e) = i j)
    (hk : shortJ (-4 * a - 15 * e ^ 2) (-22 * e ^ 3 - 8 * a * e) = i k)
    (h1 : i j ≠ -3375)
    (h2 : (i j) ^ 2 + 191025 * i j - 121287375 ≠ 0) :
    ∃ r : F, i r = a / e ^ 2 ∧ r + 3 ≠ 0 ∧ 4 * r + 3 ≠ 0 := by
  obtain ⟨hj', hk'⟩ := twoParameter_j_pair a e hB hC
  rw [hj] at hj'
  rw [hk] at hk'
  have hD : pairDen (i j) (i k) ≠ 0 := by
    intro hz
    rcases twoParameter_exception (i j) (i k) (twoParameter a e)
      (twoParameter_nonzero a e hB hC) hj' hk' hz with h | h
    · exact h1 h
    · exact h2 h
  obtain ⟨u, hu⟩ := twoParameter_descends i j k (twoParameter a e) hj' hk' hD
  let r : F := -(3 * u + 768) / (4 * u + 256)
  have hr : i r = a / e ^ 2 := by
    calc
      i r = -(3 * twoParameter a e + 768) / (4 * twoParameter a e + 256) := by
        simp [r, map_ofNat, hu]
      _ = a / e ^ 2 := (twoParameter_normalized_a a e he hC
        (twoParameter_normalization_den a e he hC)).symm
  have hs : i r * e ^ 2 = a := (eq_div_iff (pow_ne_zero _ he)).mp hr
  refine ⟨r, hr, ?_, ?_⟩
  · intro hz
    have hz' : i r + 3 = 0 := by
      simpa [map_ofNat] using congrArg i hz
    apply hB
    linear_combination e ^ 2 * hz' - hs
  · intro hz
    have hz' : 4 * i r + 3 = 0 := by
      simpa [map_ofNat] using congrArg i hz
    apply hC
    linear_combination e ^ 2 * hz' - 4 * hs

/-- The actual degree-two isogeny exists over the endpoint field.
The source and target coefficients are obtained from the original
coefficients by kernel normalization, not by adjoining roots to F. -/
theorem exists_endpoint_field_isogeny [CharZero F] [CharZero K]
    (i : F →+* K) (j k : F) (a e : K)
    (he : e ≠ 0) (hB : a + 3 * e ^ 2 ≠ 0)
    (hC : 4 * a + 3 * e ^ 2 ≠ 0)
    (hj : shortJ a (-e ^ 3 - a * e) = i j)
    (hk : shortJ (-4 * a - 15 * e ^ 2) (-22 * e ^ 3 - 8 * a * e) = i k)
    (h1 : i j ≠ -3375)
    (h2 : (i j) ^ 2 + 191025 * i j - 121287375 ≠ 0) :
    ∃ r : F, i r * e ^ 2 = a ∧
      i (-1-r) * e ^ 3 = -e ^ 3 - a * e ∧
      i (-4*r-15) * e ^ 2 = -4*a-15*e ^ 2 ∧
      i (-22-8*r) * e ^ 3 = -22*e ^ 3-8*a*e ∧
      ∃ φ : TauCeti.Isogeny (kernelModel r).toAffine (target r 1).toAffine,
        φ.degree = 2 := by
  obtain ⟨r, hr, hBr, hCr⟩ :=
    endpoint_kernel_coefficient i j k a e he hB hC hj hk h1 h2
  have hs : i r * e ^ 2 = a := (eq_div_iff (pow_ne_zero _ he)).mp hr
  refine ⟨r, hs, ?_, ?_, ?_, kernelModel_isogeny r hBr hCr⟩
  · simp only [map_sub, map_neg, map_one]
    linear_combination -e * hs
  · simp only [map_sub, map_neg, map_mul, map_ofNat]
    linear_combination -4 * hs
  · simp only [map_sub, map_neg, map_mul, map_ofNat]
    linear_combination -8 * e * hs

end Exp7.CM.ShortTwoIsogeny
