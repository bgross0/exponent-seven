import Exp7Lean.Frontier.SmoothedCubic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The compact cosine–Laplace transform for damping off the critical line

On a bounded set of damping parameters, two integrations by parts give an
inverse - square height bound. The endpoint at zero contributes a first derivative
term, which is necessary even when the undamped test is even.
-/

namespace Exp7.Frontier

open MeasureTheory Set Filter Complex
open scoped Topology ContDiff

noncomputable def cosineLaplace (f : ℝ → ℝ) (L t : ℝ) (w : ℂ) : ℂ :=
  2 * ∫ u in (0 : ℝ)..L, (f u : ℂ) * Complex.exp (-w * u) * (Real.cos (t * u) : ℝ)

private lemma compact_bound {L R : ℝ} {F : ℂ × ℝ → ℂ} (hc : Continuous F) :
    ∃ M : ℝ, ∀ w : ℂ, ‖w‖ ≤ R → ∀ u ∈ uIcc 0 L, ‖F (w, u)‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) R).prod
    (isCompact_uIcc (a := 0) (b := L))).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨M, fun w hw u hu ↦ hM (w, u) ⟨by simpa using hw, hu⟩⟩

theorem differentiable_cosineLaplace {f : ℝ → ℝ} (hf : Continuous f) (L t : ℝ) :
    Differentiable ℂ (cosineLaplace f L t) := by
  intro z
  let F := fun (w : ℂ) (u : ℝ) ↦ (f u : ℂ) * Complex.exp (-w * u) * (Real.cos (t * u) : ℝ)
  let D := fun (w : ℂ) (u : ℝ) ↦ F w u * -(u : ℂ)
  have hF (w : ℂ) : Continuous (F w) := by dsimp [F]; fun_prop
  have hD : Continuous (fun p : ℂ × ℝ ↦ D p.1 p.2) := by dsimp [D, F]; fun_prop
  obtain ⟨M, hM⟩ := compact_bound (L := L) (R := ‖z‖ + 1) hD
  have hd (u : ℝ) (w : ℂ) : HasDerivAt (fun v ↦ F v u) (D w u) w := by
    dsimp [F, D]
    convert ((((hasDerivAt_id w).neg.mul_const (u : ℂ)).cexp.const_mul (f u : ℂ)).mul_const
      (Real.cos (t * u) : ℂ)) using 1 <;> first | rfl | (simp; ring)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := volume) (a := 0) (b := L)
    (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1))
    (.of_forall fun w ↦ (hF w).aestronglyMeasurable) ((hF z).intervalIntegrable _ _)
    ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (.of_forall fun u hu w hw ↦ hM w (by
      have := norm_sub_norm_le w z
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith) u (uIoc_subset_uIcc hu))
    (intervalIntegrable_const (c := M)) (.of_forall fun u _ w _ ↦ hd u w)
  exact h.2.differentiableAt.const_mul _

private lemma rampPow_deriv (n : ℕ) (hn : 0 < n) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ max y 0 ^ (n + 1)) ((n + 1 : ℕ) * max x 0 ^ n) x := by
  have hp (y : ℝ) : HasDerivAt (fun v : ℝ ↦ v ^ (n + 1)) ((n + 1 : ℕ) * y ^ n) y := by
    simpa using (hasDerivAt_pow (n + 1) y)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [max_eq_right hx.le, zero_pow hn.ne', mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_right hy.le]
  · simp only [max_self, zero_pow hn.ne', mul_zero]
    have hl : HasDerivWithinAt (fun y : ℝ ↦ max y 0 ^ (n + 1)) 0 (Iic 0) 0 := by
      apply (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr
      · intro y hy; simp [max_eq_right (show y ≤ 0 from hy)]
      · simp
    have hr : HasDerivWithinAt (fun y : ℝ ↦ max y 0 ^ (n + 1)) 0 (Ici 0) 0 := by
      have hp0 : HasDerivAt (fun v : ℝ ↦ v ^ (n + 1)) 0 0 := by simpa [hn.ne'] using hp 0
      apply hp0.hasDerivWithinAt.congr
      · intro y hy; rw [max_eq_left hy]
      · simp
    simpa using hl.union hr
  · rw [max_eq_left hx.le]
    apply (hp x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [max_eq_left hy.le]

private lemma contDiff_rampCube : ContDiff ℝ 2 (fun y : ℝ ↦ max y 0 ^ 3) := by
  have hd (n : ℕ) (hn : 0 < n) : deriv (fun y : ℝ ↦ max y 0 ^ (n + 1)) =
      fun x ↦ ((n + 1 : ℕ) : ℝ) * max x 0 ^ n := funext fun x ↦ (rampPow_deriv n hn x).deriv
  have h₂ : ContDiff ℝ 1 (fun y : ℝ ↦ max y 0 ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (rampPow_deriv 1 (by decide) x).differentiableAt, ?_⟩
    rw [hd 1 (by decide)]
    fun_prop
  rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (rampPow_deriv 2 (by decide) x).differentiableAt, ?_, ?_⟩
  · norm_num
  · rw [hd 2 (by decide)]
    exact contDiff_const.mul h₂

theorem contDiff_rowCorrelation {X : ℕ} (hX : 1 < X) :
    ContDiff ℝ 2 (fun u ↦ (smoothCorrelation (99 * Real.log X / 200)
      (Real.log X / 200) u).re) := by
  simp_rw [smoothCorrelation_row_eq_truncatedCubic hX]
  have h (c : ℝ) : ContDiff ℝ 2 (fun u : ℝ ↦ max (u / Real.log X - c) 0 ^ 3) :=
    contDiff_rampCube.comp (by fun_prop : ContDiff ℝ 2 (fun u : ℝ ↦ u / Real.log X - c))
  unfold rowTruncatedCubic rowCubeDifference
  fun_prop (disch := assumption)

private lemma cosine_parts {L t : ℝ} {g g₁ g₂ : ℝ → ℂ}
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (hc : Continuous g₂) (hend : g L = 0) :
    (t : ℂ) ^ 2 * (∫ x in 0..L, g x * (Real.cos (t * x) : ℝ)) =
      g₁ L * (Real.cos (t * L) : ℝ) - g₁ 0 -
        ∫ x in 0..L, g₂ x * (Real.cos (t * x) : ℝ) := by
  let s := fun x : ℝ ↦ (Real.sin (t * x) : ℂ)
  let c := fun x : ℝ ↦ (Real.cos (t * x) : ℂ)
  have hs (x : ℝ) : HasDerivAt s ((t : ℂ) * c x) x := by
    convert ((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul t)).ofReal_comp using 1 <;>
      first | rfl | simp [c, mul_comm]
  have hcos (x : ℝ) : HasDerivAt c (-(t : ℂ) * s x) x := by
    convert ((Real.hasDerivAt_cos _).comp x ((hasDerivAt_id x).const_mul t)).ofReal_comp using 1 <;>
      first | rfl | simp [s, mul_comm]
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (hg x).continuousAt
  have cg₁ : Continuous g₁ := continuous_iff_continuousAt.mpr fun x ↦ (hg₁ x).continuousAt
  have cs : Continuous s := by dsimp [s]; fun_prop
  have cc : Continuous c := by dsimp [c]; fun_prop
  have step := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := L) cg.continuousOn cs.continuousOn (fun x _ ↦ hg x) (fun x _ ↦ hs x)
    (cg₁.intervalIntegrable _ _) ((continuous_const.mul cc).intervalIntegrable _ _)
  have step₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := L) cg₁.continuousOn cc.continuousOn (fun x _ ↦ hg₁ x) (fun x _ ↦ hcos x)
    (hc.intervalIntegrable _ _) ((continuous_const.mul cs).intervalIntegrable _ _)
  simp_rw [mul_left_comm (g _) (t : ℂ), intervalIntegral.integral_const_mul] at step
  simp_rw [mul_left_comm (g₁ _) (-(t : ℂ)), intervalIntegral.integral_const_mul] at step₂
  simp only [hend, zero_mul, show s 0 = 0 by simp [s], mul_zero, sub_zero] at step
  simp only [show c 0 = 1 by simp [c], mul_one] at step₂
  change (t : ℂ) ^ 2 * (∫ x in 0..L, g x * c x) = g₁ L * c L - g₁ 0 - _
  linear_combination (t : ℂ) * step + step₂

set_option maxHeartbeats 800000 in
-- Elaborating both parameter - dependent spatial derivatives and the two integral estimates.
/-- The bound is uniform on each closed ball of complex damping parameters. -/
theorem cosineLaplace_weight_bound {f : ℝ → ℝ} {L : ℝ} (hf : ContDiff ℝ 2 f)
    (hend : f L = 0) (R : ℝ) :
    ∃ K : ℝ, ∀ w : ℂ, ‖w‖ ≤ R → ∀ t : ℝ, ‖cosineLaplace f L t w‖ ≤ K / (1 + t ^ 2) := by
  let E := fun (w : ℂ) (u : ℝ) ↦ Complex.exp (-w * u)
  let g := fun (w : ℂ) (u : ℝ) ↦ (f u : ℂ) * E w u
  let g₁ := fun (w : ℂ) (u : ℝ) ↦ (((deriv f u : ℝ) : ℂ) - w * f u) * E w u
  let g₂ := fun (w : ℂ) (u : ℝ) ↦
    (((deriv (deriv f) u : ℝ) : ℂ) - 2 * w * deriv f u + w ^ 2 * f u) * E w u
  have h₁ : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have c₁ := h₁.continuous
  have c₂ := (contDiff_one_iff_deriv.mp h₁).2
  have c₀ := hf.continuous
  have cg : Continuous (fun p : ℂ × ℝ ↦ g p.1 p.2) := by dsimp [g, E]; fun_prop
  have cg₁ : Continuous (fun p : ℂ × ℝ ↦ g₁ p.1 p.2) := by dsimp [g₁, E]; fun_prop
  have cg₂ : Continuous (fun p : ℂ × ℝ ↦ g₂ p.1 p.2) := by dsimp [g₂, E]; fun_prop
  obtain ⟨M, hM⟩ := compact_bound (L := L) (R := R) cg
  obtain ⟨P, hP⟩ := compact_bound (L := L) (R := R) cg₁
  obtain ⟨B, hB⟩ := compact_bound (L := L) (R := R) cg₂
  refine ⟨2 * (M * |L| + 2 * P + B * |L|), fun w hw t ↦ ?_⟩
  have de (u : ℝ) : HasDerivAt (E w) (E w u * -w) u := by
    convert (((hasDerivAt_id (u : ℂ)).const_mul (-w)).cexp).comp_ofReal using 1 <;> simp [E]
  have df (u : ℝ) := ((hf.differentiable (by decide)) u).hasDerivAt.ofReal_comp
  have df₁ (u : ℝ) := ((h₁.differentiable (by decide)) u).hasDerivAt.ofReal_comp
  have dg (u : ℝ) : HasDerivAt (g w) (g₁ w u) u := by
    convert (df u).mul (de u) using 1
    dsimp [g₁]; ring
  have dg₁ (u : ℝ) : HasDerivAt (g₁ w) (g₂ w u) u := by
    convert ((df₁ u).sub ((df u).const_mul w)).mul (de u) using 1
    dsimp [g₂]; ring
  let I₀ := ∫ x in 0..L, g w x * (Real.cos (t * x) : ℝ)
  have cosBound (u : ℝ) : ‖(Real.cos (t * u) : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (t * u)
  have bound {v : ℝ → ℂ} {m : ℝ} (hm : ∀ x ∈ uIcc 0 L, ‖v x‖ ≤ m) :
      ‖∫ x in 0..L, v x * (Real.cos (t * x) : ℝ)‖ ≤ m * |L| := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := L) (f := fun x ↦ v x * (Real.cos (t * x) : ℝ))
      (fun x hx ↦ (norm_mul_le ..).trans ((mul_le_of_le_one_right
        (norm_nonneg _) (cosBound x)).trans (hm x (uIoc_subset_uIcc hx))))
  have small : ‖I₀‖ ≤ M * |L| := bound (hM w hw)
  have large : ‖(t : ℂ) ^ 2 * I₀‖ ≤ 2 * P + B * |L| := by
    have eq := cosine_parts (L := L) (t := t) dg dg₁
      (show Continuous (g₂ w) by dsimp [g₂, E]; fun_prop) (by simp [g, hend])
    have hend' : ‖g₁ w L * (Real.cos (t * L) : ℝ)‖ ≤ P :=
      (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (cosBound L)).trans
        (hP w hw _ right_mem_uIcc))
    rw [show (t : ℂ) ^ 2 * I₀ = _ from eq]
    exact (norm_sub_le ..).trans (by
      linarith [norm_sub_le (g₁ w L * (Real.cos (t * L) : ℝ)) (g₁ w 0),
        hP w hw _ left_mem_uIcc, bound (hB w hw)])
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at large
  change ‖(2 : ℂ) * I₀‖ ≤ _
  rw [norm_mul, Complex.norm_ofNat, le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)]
  nlinarith

end Exp7.Frontier
