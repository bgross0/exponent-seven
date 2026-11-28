import Exp7Lean.Frontier.CosineLaplace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Positive - width Poisson pairing in spatial coordinates -/

namespace Exp7.Frontier

open MeasureTheory Set Filter Real Exp7.EF

private lemma laplace_cos {w : ℝ} (hw : 0 < w) (s : ℝ) :
    (∫ u in Ioi (0 : ℝ), exp (-w * u) * cos (s * u)) = poissonKer w s := by
  let z : ℂ := ⟨-w, s⟩
  have hz : z.re < 0 := by dsimp [z]; linarith
  have eq := congrArg Complex.re (integral_exp_mul_complex_Ioi hz 0)
  rw [← RCLike.re_to_complex] at eq
  rw [← integral_re (integrableOn_exp_mul_complex_Ioi hz 0)] at eq
  simpa [z, Complex.exp_re, Complex.div_re, Complex.normSq_apply, poissonKer, pow_two] using eq

private lemma sine_pair {h : ℝ → ℝ} (he : ∀ t, h (-t) = h t) (u : ℝ) :
    (∫ t : ℝ, h t * sin (t * u)) = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ ↦ h t * sin (t * u)) volume
  simp only [he, neg_mul, sin_neg, mul_neg, integral_neg] at h
  linarith

private lemma shifted_cos_pair {f h : ℝ → ℝ} {L : ℝ} (hf : WeilAdmissible f L h)
    (he : ∀ t, h (-t) = h t) (v u : ℝ) :
    (∫ t : ℝ, h t * cos ((t - v) * u)) = 2 * π * f u * cos (v * u) := by
  have hi : Integrable (fun t : ℝ ↦ h t * cos (t * u)) :=
    hf.integrable.mul_bdd (c := 1) (by fun_prop) (.of_forall fun t ↦ by
      simpa using abs_cos_le_one (t * u))
  have hj : Integrable (fun t : ℝ ↦ h t * sin (t * u)) :=
    hf.integrable.mul_bdd (c := 1) (by fun_prop) (.of_forall fun t ↦ by
      simpa using abs_sin_le_one (t * u))
  simp_rw [sub_mul, cos_sub, mul_add, ← mul_assoc]
  rw [integral_add (hi.mul_const _) (hj.mul_const _), integral_mul_const,
    integral_mul_const, sine_pair he, zero_mul, add_zero, hf.inv]
  field_simp
  simp only [mul_comm]

/-- At positive width the Poisson pairing is exactly a compact spatial integral. -/
theorem poisson_pair_eq_cosine_integral {f h : ℝ → ℝ} {L w : ℝ} (hL : 0 ≤ L)
    (hf : WeilAdmissible f L h) (he : ∀ t, h (-t) = h t) (hw : 0 < w) (v : ℝ) :
    (1 / π * ∫ t : ℝ, h t * poissonKer w (t - v)) =
      2 * ∫ u in (0 : ℝ)..L, f u * exp (-w * u) * cos (v * u) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F := fun t u : ℝ ↦ h t * exp (-w * u) * cos ((t - v) * u)
  have hg : Integrable (fun u : ℝ ↦ exp (-w * u)) ν :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 0
  have hi : Integrable (Function.uncurry F) (volume.prod ν) := by
    apply (hf.integrable.mul_prod hg).mul_bdd (c := 1)
      (show AEStronglyMeasurable (fun p : ℝ × ℝ ↦ cos ((p.1 - v) * p.2)) _ by fun_prop)
    exact .of_forall fun p ↦ by simpa using abs_cos_le_one ((p.1 - v) * p.2)
  have hinner (t : ℝ) : (∫ u, F t u ∂ν) = h t * poissonKer w (t - v) := by
    simp only [F, ν, mul_assoc, integral_const_mul, laplace_cos hw]
  have houter (u : ℝ) : (∫ t, F t u) = (2 * π) * (f u * exp (-w * u) * cos (v * u)) := by
    simp only [F, mul_right_comm (h _) (exp _), integral_mul_const, shifted_cos_pair hf he]
    ring
  have eq := integral_integral_swap hi
  change (∫ t, ∫ u, F t u ∂ν) = ∫ u, (∫ t, F t u) ∂ν at eq
  simp_rw [hinner, houter, integral_const_mul] at eq
  have cut : (∫ u in Ioi (0 : ℝ), f u * exp (-w * u) * cos (v * u)) =
      ∫ u in (0 : ℝ)..L, f u * exp (-w * u) * cos (v * u) := by
    rw [intervalIntegral.integral_of_le hL]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self
    intro x hx
    rw [hf.supp x (by
      by_contra! h
      exact hx.2 ⟨hx.1, h.le⟩), zero_mul, zero_mul]
  change _ = (2 * π) * (∫ u in Ioi (0 : ℝ), _) at eq
  rw [eq, cut]
  field_simp
  simp only [mul_comm]

/-- Real damping agrees with the real spatial integral. -/
theorem cosineLaplace_ofReal (f : ℝ → ℝ) (L t w : ℝ) :
    cosineLaplace f L t (w : ℂ) =
      ((2 * ∫ u in (0 : ℝ)..L, f u * exp (-w * u) * cos (t * u) : ℝ) : ℂ) := by
  rw [cosineLaplace, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  push_cast
  rfl

end Exp7.Frontier
