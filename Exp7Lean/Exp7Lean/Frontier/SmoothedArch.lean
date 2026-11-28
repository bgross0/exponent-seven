import Exp7Lean.Analytic.JBound
import Exp7Lean.Frontier.SmoothedCubic
import Exp7Lean.Frontier.SmoothedSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # The archimedean budget for the height-60 rows

The seven spatial polynomials bound the deficit of the correlation by `3u/N`.
The archimedean weight times `u` is dominated by an affine function times an
exponential with integral `14/9` on the positive half-line.
-/

namespace Exp7.Frontier

open MeasureTheory Real Set

/-- Nonnegative Bernstein coefficients certify the lower affine bound on a closed cell. -/
private lemma cell_deficit {l r t v : ℝ} (hl : l ≤ t) (hr : t ≤ r)
    (b₀ b₁ b₂ b₃ : ℝ) (hlen : l < r)
    (h₀ : 0 ≤ b₀) (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂) (h₃ : 0 ≤ b₃)
    (hid : (v - 1 + 150 / 49 * t) * (r - l) ^ 3 =
      b₀ * (r - t) ^ 3 + 3 * b₁ * (r - t) ^ 2 * (t - l) +
        3 * b₂ * (r - t) * (t - l) ^ 2 + b₃ * (t - l) ^ 3) :
    1 - v ≤ 150 / 49 * t := by
  have hx : 0 ≤ r - t := sub_nonneg.mpr hr
  have hy : 0 ≤ t - l := sub_nonneg.mpr hl
  have hpos : 0 < (r - l) ^ 3 := pow_pos (sub_pos.mpr hlen) _
  have hprod : 0 ≤ (v - 1 + 150 / 49 * t) * (r - l) ^ 3 := by rw [hid]; positivity
  linarith [nonneg_of_mul_nonneg_left hprod hpos]

theorem rowTruncatedCubic_deficit_le {t : ℝ} (ht : 0 ≤ t) :
    1 - rowTruncatedCubic t ≤ 150 / 49 * t := by
  by_cases hend : t ≤ 1
  · obtain ⟨⟨l, r, v⟩, hp, hl, hr⟩ := rowCubicPieces_cover ht hend
    rw [rowTruncatedCubic_eq_piece hp hl hr]
    simp only [rowCubicPieces, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h
    · apply cell_deficit hl hr 0 (1 / 98) (1 / 98) (1 / 98) <;> norm_num
      ring
    · apply cell_deficit hl hr (1 / 98) (1 / 98) (1 / 98) (1 / 98) <;> norm_num
      ring
    · apply cell_deficit hl hr (1 / 98) (1 / 98) (1 / 98) (5 / 294) <;> norm_num
      ring
    · apply cell_deficit hl hr (5 / 294) (1 / 42) (11 / 294) (5 / 98) <;> norm_num
      ring
    · apply cell_deficit hl hr (5 / 98) (205 / 294) (395 / 294) (195 / 98) <;> norm_num
      ring
    · apply cell_deficit hl hr (195 / 98) (589 / 294) (593 / 294) (1193 / 588) <;> norm_num
      ring
    · apply cell_deficit hl hr (1193 / 588) (100 / 49) (201 / 98) (101 / 49) <;> norm_num
      ring
  · rw [rowTruncatedCubic_zero_of_one_le (le_of_not_ge hend)]
    linarith

/-- The half-line deficit for the exact parameters of every row. -/
theorem smoothCorrelation_row_deficit {X : ℕ} (hX : 1 < X) {u : ℝ} (hu : 0 ≤ u) :
    1 - (smoothCorrelation (99 * log X / 200) (log X / 200) u).re ≤
      (3 / (49 * log X / 50)) * u := by
  have hL : 0 < log (X : ℝ) := log_pos (by exact_mod_cast hX)
  rw [smoothCorrelation_row_eq_truncatedCubic hX]
  convert rowTruncatedCubic_deficit_le (div_nonneg hu hL.le) using 1
  ring

/-- The elementary exponential majorant avoids exchanging a sum with an improper integral. -/
theorem aKer_mul_le_arch_majorant {u : ℝ} (hu : 0 < u) :
    aKer u * u ≤ exp (-(3 / 2 * u)) + 2 * (u * exp (-(3 / 2 * u))) := by
  have hden := one_sub_exp_neg_two_mul_pos hu
  have hinv : (1 + 2 * u) * exp (-2 * u) ≤ 1 := by
    rw [show -2 * u = -(2 * u) by ring, exp_neg, ← div_eq_mul_inv]
    apply (div_le_one (exp_pos _)).2
    linarith [add_one_le_exp (2 * u)]
  have hb : 2 * u / (1 - exp (-2 * u)) ≤ 1 + 2 * u := by
    apply (div_le_iff₀ hden).2
    linarith
  calc
    aKer u * u = exp (-(3 / 2 * u)) * (2 * u / (1 - exp (-2 * u))) := by
      unfold aKer
      rw [neg_mul]
      ring
    _ ≤ exp (-(3 / 2 * u)) * (1 + 2 * u) := mul_le_mul_of_nonneg_left hb (exp_pos _).le
    _ = _ := by ring

private noncomputable def archMajorant (u : ℝ) : ℝ :=
  exp (-(3 / 2 * u)) + 2 * (u * exp (-(3 / 2 * u)))

private lemma integral_archMajorant :
    (∫ u in Ioi (0 : ℝ), archMajorant u) = 14 / 9 := by
  have h₀ : (∫ u : ℝ in Ioi 0, exp (-(3 / 2 * u))) = 2 / 3 := by
    have eq := integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := 3 / 2)
      (by norm_num) (by norm_num)
    norm_num at eq
    exact eq
  have h₁ : (∫ u : ℝ in Ioi 0, u * exp (-(3 / 2 * u))) = 4 / 9 := by
    have eq := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 3 / 2)
      (by norm_num) (by norm_num)
    norm_num at eq
    exact eq
  have hi₀ : IntegrableOn (fun u : ℝ ↦ exp (-(3 / 2 * u))) (Ioi 0) :=
    .of_integral_ne_zero (by rw [h₀]; norm_num)
  have hi₁ : IntegrableOn (fun u : ℝ ↦ u * exp (-(3 / 2 * u))) (Ioi 0) :=
    .of_integral_ne_zero (by rw [h₁]; norm_num)
  simp only [archMajorant, integral_add hi₀ (hi₁.const_mul 2), integral_const_mul, h₀, h₁]
  norm_num

/-- The row integrand is absolutely integrable and satisfies the integer verifier's budget. -/
theorem smoothCorrelation_row_arch_estimate {X : ℕ} (hX : 1 < X) :
    IntegrableOn (fun u ↦ aKer u * (1 -
      (smoothCorrelation (99 * log X / 200) (log X / 200) u).re)) (Ioi (0 : ℝ)) ∧
    Jterm (fun u ↦ (smoothCorrelation (99 * log X / 200) (log X / 200) u).re) ≤
      14 / (3 * (2 * (99 * log X / 200) - 2 * (log X / 200))) := by
  let N := 49 * log (X : ℝ) / 50
  let f := fun u ↦ (smoothCorrelation (99 * log X / 200) (log X / 200) u).re
  have hL : 0 < log (X : ℝ) := log_pos (by exact_mod_cast hX)
  have hN : 0 < N := by dsimp [N]; positivity
  have hscale : 0 ≤ 3 / N := by positivity
  have major (u : ℝ) (hu : 0 < u) :
      aKer u * (1 - f u) ≤ 3 / N * archMajorant u := by
    calc
      _ ≤ aKer u * (3 / N * u) :=
        mul_le_mul_of_nonneg_left (smoothCorrelation_row_deficit hX hu.le) (aKer_pos hu).le
      _ = 3 / N * (aKer u * u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (aKer_mul_le_arch_majorant hu) hscale
  have hnonneg (u : ℝ) (hu : 0 < u) : 0 ≤ aKer u * (1 - f u) := by
    apply mul_nonneg (aKer_pos hu).le
    exact sub_nonneg.mpr (abs_le.mp (smoothCorrelation_abs_le_one
      (show 0 < log (X : ℝ) / 200 by positivity) (by linarith) u)).2
  have hi : IntegrableOn archMajorant (Ioi (0 : ℝ)) :=
    .of_integral_ne_zero (by rw [integral_archMajorant]; norm_num)
  have hf : Continuous f :=
    Complex.continuous_re.comp (continuous_smoothCorrelation (by positivity) _)
  have hmeas : Measurable (fun u ↦ aKer u * (1 - f u)) :=
    measurable_aKer.mul (measurable_const.sub hf.measurable)
  have hiF : IntegrableOn (fun u ↦ aKer u * (1 - f u)) (Ioi (0 : ℝ)) := by
    apply (hi.const_mul (3 / N)).mono' hmeas.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg u hu)]
    exact major u hu
  refine ⟨hiF, ?_⟩
  have hbound : (∫ u in Ioi 0, aKer u * (1 - f u)) ≤
      ∫ u in Ioi 0, 3 / N * archMajorant u :=
    setIntegral_mono_on hiF (hi.const_mul _) measurableSet_Ioi major
  rw [integral_const_mul, integral_archMajorant] at hbound
  calc
    Jterm f ≤ 3 / N * (14 / 9) := hbound
    _ = _ := by dsimp [N]; ring

/-- The sum of the two low-zero loss coefficients in the integer verifier's
height-60 profile, before multiplication by the zero mass. -/
noncomputable def haarLowLoss (a b d : ℝ) : ℝ :=
  4 * (cosh (a * d) - 1) ^ 2 * sinh (b * d) ^ 2 / ((2 * a - 2 * b) * b ^ 2 * d ^ 4) +
    16 * sinh (d * (a - b)) ^ 2 / (2 * a - 2 * b)

open Exp7.EF

/-- Height-60 row assembly with the actual spatial kernel, its proven archimedean
bound, and the computed quartic high-zero factor. The undamped formula, low-zero
estimate and strict numerical margin are the three remaining certificate inputs. -/
theorem row_height60_zero_obstruction {q X : ℕ} [Fact q.Prime] (hE : IsExp7 q)
    (hX : 1 < X) (hcut : 4 * X ^ 7 < q) :
    let a := 99 * log (X : ℝ) / 200
    let b := log (X : ℝ) / 200
    let A := haarLowLoss a b (1 / 100)
    let f := fun u ↦ (smoothCorrelation a b u).re
    let H := fun ρ : ℂ ↦ (smoothH a b ((ρ - 1 / 2) / Complex.I)).re
    (∑' ρ : ℂ, (mult q ρ : ℝ) * H ρ) =
        log ((q : ℝ) / π) + psi34 + Jterm f - primeSum q f X →
    (∀ ρ : ℂ, mult q ρ ≠ 0 → |ρ.im| ≤ 60 → |ρ.re - 1 / 2| ≤ 1 / 100 →
        -A / (1 + ρ.im ^ 2) ≤ H ρ) →
    log ((q : ℝ) / π) + psi34 + 14 / (3 * (2 * a - 2 * b)) - inertSum f X <
        -(A * (2 * logDerivativeMass q 2) +
          (smoothTailConstant a b (1 / 2) * (7321 / 12960000)) *
            (logDerivativeMass q 61 / 60)) →
    ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ (chi q).LFunction ρ = 0 ∧
        51 / 100 < ρ.re ∧ |ρ.im| ≤ 60 := by
  intro a b A f H hEF hlow hmargin
  have hL : 0 < log (X : ℝ) := log_pos (by exact_mod_cast hX)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : b < a := by dsimp [a, b]; linarith
  have hN : 0 < 2 * a - 2 * b := by linarith
  have hA : 0 ≤ A := by unfold A haarLowLoss; positivity
  have hz := smoothH_zero_obstruction_of_inert_certificate q hE hcut
    (d := 1 / 100) (T := 60) ha hb hab (by norm_num) hA hEF
    (smoothCorrelation_row_arch_estimate hX).2 hlow (by convert hmargin using 1; norm_num)
  convert hz using 1
  norm_num

end Exp7.Frontier
