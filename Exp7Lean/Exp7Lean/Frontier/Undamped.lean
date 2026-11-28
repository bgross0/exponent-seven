import Exp7Lean.Frontier.PoissonLaplace
import Exp7Lean.Frontier.SmoothedLow
import Exp7Lean.Analytic.EF.Continuation

/-! # Undamped explicit formula for the smoothed exponent - seven rows

Continue a compact spatial integral in its damping parameter. At zero, reflection
pairs the two opposite horizontal displacements occurring at a fixed ordinate.
-/

namespace Exp7.Frontier

open MeasureTheory Set Filter Complex Exp7.EF
open scoped Topology

private noncomputable def zeroTerm (q : ℕ) [Fact q.Prime] (f : ℝ → ℝ) (L : ℝ)
    (ρ w : ℂ) : ℂ :=
  (mult q ρ : ℂ) * cosineLaplace f L ρ.im (w + ((1 / 2 - ρ.re : ℝ) : ℂ))

noncomputable def continuedZeroSide (q : ℕ) [Fact q.Prime] (f : ℝ → ℝ) (L : ℝ) (w : ℂ) : ℂ :=
  ∑' ρ : ℂ, zeroTerm q f L ρ w

variable (q : ℕ) [Fact q.Prime]

private lemma zeroTerm_majorant {f : ℝ → ℝ} {L : ℝ} (hq : q % 4 = 3)
    (hf : ContDiff ℝ 2 f) (hend : f L = 0) (R : ℝ) :
    ∃ g : ℂ → ℝ, Summable g ∧ ∀ ρ w : ℂ, ‖w‖ ≤ R → ‖zeroTerm q f L ρ w‖ ≤ g ρ := by
  obtain ⟨K, hK⟩ := cosineLaplace_weight_bound hf hend (R + 1)
  refine ⟨fun ρ ↦ K * ((mult q ρ : ℝ) / (1 + ρ.im ^ 2)), (summable_mult_div q hq).mul_left K,
    fun ρ w hw ↦ ?_⟩
  by_cases hm : mult q ρ = 0
  · simp [zeroTerm, hm]
  obtain ⟨hlo, hhi,_⟩ := mult_ne_zero_imp q hq hm
  have hs : ‖((1 / 2 - ρ.re : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [zeroTerm, norm_mul, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (hK _ ((norm_add_le ..).trans (add_le_add hw hs)) _)
    (Nat.cast_nonneg _)).trans_eq
  ring

theorem differentiable_continuedZeroSide {f : ℝ → ℝ} {L : ℝ} (hq : q % 4 = 3)
    (hf : ContDiff ℝ 2 f) (hend : f L = 0) : Differentiable ℂ (continuedZeroSide q f L) := by
  intro z
  let R := ‖z‖ + 1
  obtain ⟨g, hg, hbound⟩ := zeroTerm_majorant q hq hf hend R
  have hdiff (ρ : ℂ) : Differentiable ℂ (zeroTerm q f L ρ) := by
    exact ((differentiable_cosineLaplace hf.continuous L ρ.im).comp
      (differentiable_id.add_const _)).const_mul _
  apply (differentiableOn_tsum_of_summable_norm hg (fun ρ ↦ (hdiff ρ).differentiableOn)
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := R))
    (fun ρ w hw ↦ hbound ρ w (by simpa using (Metric.mem_ball.mp hw).le))).differentiableAt
  exact Metric.isOpen_ball.mem_nhds (by simp [R])

private lemma smoothSpectrum_even (a b t : ℝ) : smoothSpectrum a b (-t) = smoothSpectrum a b t := by
  simp only [smoothSpectrum, Complex.ofReal_neg, smoothH_product, smoothG_neg, neg_neg]
  ring_nf

private lemma continued_of_half_lt {f h : ℝ → ℝ} {L δ : ℝ} (hq : q % 4 = 3)
    (hf : WeilAdmissible f L h) (he : ∀ t, h (-t) = h t) (hL : 0 ≤ L) (hδ : 1 / 2 < δ) :
    continuedZeroSide q f L (δ : ℂ) = (offLineZeroSideR q h δ : ℂ) := by
  rw [continuedZeroSide, offLineZeroSideR, Complex.ofReal_tsum]
  apply tsum_congr
  intro ρ
  by_cases hm : mult q ρ = 0
  · simp [zeroTerm, hm]
  have hhi := (mult_ne_zero_imp q hq hm).2.1
  have hw : 0 < 1 / 2 + δ - ρ.re := by linarith
  rw [poisson_pair_eq_cosine_integral hL hf he hw, Complex.ofReal_mul, zeroTerm,
    show (δ : ℂ) + ((1 / 2 - ρ.re : ℝ) : ℂ) = ((1 / 2 + δ - ρ.re : ℝ) : ℂ) by push_cast; ring,
    cosineLaplace_ofReal, Complex.ofReal_natCast]

private lemma continued_eq_arith {f h : ℝ → ℝ} {X : ℕ} (hq : q % 4 = 3)
    (hf : WeilAdmissible f (Real.log X) h) (hs : ContDiff ℝ 2 f)
    (he : ∀ t, h (-t) = h t) (hL : 0 ≤ Real.log (X : ℝ)) :
    Set.EqOn (continuedZeroSide q f (Real.log X)) (arithSide q f X) rightHalfPlane := by
  have ho : IsOpen rightHalfPlane := isOpen_lt continuous_const Complex.continuous_re
  have hz := (differentiable_continuedZeroSide q hq hs (hf.supp _ le_rfl)).differentiableOn
    |>.analyticOnNhd ho
  have ha := (differentiableOn_arithSide q (X := X) hf).analyticOnNhd ho
  apply hz.eqOn_of_preconnected_of_frequently_eq ha (convex_halfSpace_re_gt 0).isPreconnected
    (show (1 : ℂ) ∈ rightHalfPlane by simp [rightHalfPlane])
  let u := fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hu : Tendsto u atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦ ?_⟩
    · have h₁ : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [u, Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 + 0 : ℝ)).comp h₁
    · have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      intro hn
      change ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) = 1 at hn
      exact (ne_of_gt (show (1 : ℝ) + 1 / ((n : ℝ) + 1) > 1 by linarith)) (by exact_mod_cast hn)
  apply hu.frequently (.of_forall fun n ↦ ?_)
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  dsimp only [u]
  rw [continued_of_half_lt q hq hf he hL (by linarith), arithSide_ofReal q (by linarith),
    offLineZeroSideR_eq_arithSideR_of_half_lt q hq hf (by linarith)]

private lemma continued_at_zero {f h : ℝ → ℝ} {X : ℕ} (hq : q % 4 = 3)
    (hf : WeilAdmissible f (Real.log X) h) (hs : ContDiff ℝ 2 f)
    (he : ∀ t, h (-t) = h t) (hL : 0 ≤ Real.log (X : ℝ)) :
    continuedZeroSide q f (Real.log X) 0 = (arithSideR q f X 0 : ℂ) := by
  have h₁ := (differentiable_continuedZeroSide q hq hs (hf.supp _ le_rfl)).continuous
    |>.comp Complex.continuous_ofReal
  have ht : Tendsto (fun δ : ℝ ↦ continuedZeroSide q f (Real.log X) (δ : ℂ))
      (𝓝[>] 0) (𝓝 (continuedZeroSide q f (Real.log X) 0)) :=
    by simpa [Function.comp_def] using (h₁.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply tendsto_nhds_unique ht
  apply ((Complex.continuous_ofReal.tendsto _).comp (tendsto_arithSideR q hf)).congr'
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  simp only [Function.comp_apply]
  rw [← arithSide_ofReal q hδ.le]
  exact (continued_eq_arith q hq hf hs he hL (show (δ : ℂ) ∈ rightHalfPlane from hδ)).symm


private lemma smoothH_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    let f := fun u ↦ (smoothCorrelation a b u).re
    let L := 2 * (a + b)
    cosineLaplace f L z.re (z.im : ℂ) + cosineLaplace f L z.re (-z.im : ℝ) =
      ((2 * (smoothH a b z).re : ℝ) : ℂ) := by
  intro f L
  let v := fun x : ℝ ↦ f x * Real.exp (-z.im * x) * Real.cos (z.re * x)
  have cf : Continuous f := Complex.continuous_re.comp (continuous_smoothCorrelation ha.le b)
  have cv : Continuous v := by dsimp [v]; fun_prop
  have htrans : (smoothH a b z).re = ∫ x : ℝ, v x := by
    rw [← complexTransform_smoothCorrelation ha hb, complexTransform]
    refine (integral_re (integrable_expTwist_smoothCorrelation a b z)).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    simp [v, f, expTwist, Complex.exp_re, Complex.mul_re, Complex.mul_im,
      smoothCorrelation_im, mul_assoc]
  have supp : (∫ x in -L..L, v x) = ∫ x : ℝ, v x := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    have hlt : |x| < L := by
      by_contra h
      exact hx (by simp [v, f, smoothCorrelation_zero_of_abs_ge ha.le (not_lt.mp h)])
    exact ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
  have hneg : (∫ x in (0 : ℝ)..L, v (-x)) = ∫ x in -L..0, v x := by simp
  rw [htrans, ← supp, ← intervalIntegral.integral_add_adjacent_intervals
    (cv.intervalIntegrable (-L) 0) (cv.intervalIntegrable 0 L), ← hneg,
    cosineLaplace_ofReal, cosineLaplace_ofReal, ← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  have hv (x : ℝ) : v (-x) = f x * Real.exp (-(-z.im) * x) * Real.cos (z.re * x) := by
    simp [v, f, smoothCorrelation_neg]
  simp_rw [hv]
  dsimp only [v]
  ring

set_option maxHeartbeats 1000000 in
-- The reflected series contains nested casts and two integrals for each zero.
private lemma zeroSide_eq_transform {a b : ℝ} (hq : q % 4 = 3)
    (ha : 0 < a) (hb : 0 < b) (hs : ContDiff ℝ 2 (fun u ↦ (smoothCorrelation a b u).re)) :
    continuedZeroSide q (fun u ↦ (smoothCorrelation a b u).re) (2 * (a + b)) 0 =
      ((∑' ρ : ℂ, (mult q ρ : ℝ) * (smoothH a b ((ρ - 1 / 2) / I)).re : ℝ) : ℂ) := by
  let f := fun u ↦ (smoothCorrelation a b u).re
  let L := 2 * (a + b)
  have hl : 0 ≤ L := by dsimp [L]; positivity
  have hend : f L = 0 := by
    have hsupport : 2 * (a + b) ≤ |L| := by rw [abs_of_nonneg hl]
    simp [f, smoothCorrelation_zero_of_abs_ge ha.le hsupport]
  let A := fun ρ ↦ zeroTerm q f L ρ 0
  let r := fun ρ : ℂ ↦ 1 - (starRingEnd ℂ) ρ
  have inv : Function.Involutive r := by intro ρ; simp [r]
  have hpair (ρ : ℂ) : A ρ + A (r ρ) =
      2 * (((mult q ρ : ℝ) * (smoothH a b ((ρ - 1 / 2) / I)).re : ℝ) : ℂ) := by
    have hp := zeroFrequency_parts ρ
    have eq := smoothH_pair ha hb ((ρ - 1 / 2) / I)
    dsimp only at eq
    rw [hp.1, hp.2] at eq
    have ht : (r ρ).im = ρ.im := by simp [r]
    have hb' : 1 / 2 - (r ρ).re = -(1 / 2 - ρ.re) := by simp [r]; ring
    have hm : mult q (r ρ) = mult q ρ := mult_reflection q hq ρ
    simp only [A, zeroTerm, zero_add, ht, hb', hm, ← mul_add]
    change (mult q ρ : ℂ) * (_ + _) = _
    rw [show cosineLaplace f L ρ.im (↑(1 / 2 - ρ.re) : ℂ) +
        cosineLaplace f L ρ.im (↑(-(1 / 2 - ρ.re)) : ℂ) = _ from eq]
    push_cast
    ring
  obtain ⟨g, hg, hM⟩ := zeroTerm_majorant q hq hs hend 0
  have hsum : Summable A := hg.of_norm_bounded (fun ρ ↦ hM ρ 0 (by simp))
  let e := inv.toPerm r
  have hperm : (∑' ρ, A (e ρ)) = ∑' ρ, A ρ := e.tsum_eq A
  have hsum' : Summable (fun ρ ↦ A (e ρ)) := e.summable_iff.mpr hsum
  have eq := hsum.tsum_add hsum'
  simp only [Function.Involutive.coe_toPerm, e] at eq hperm
  rw [hperm] at eq
  simp_rw [hpair] at eq
  rw [tsum_mul_left, ← Complex.ofReal_tsum] at eq
  change (∑' ρ, A ρ) = _
  linear_combination -(1 / 2 : ℂ) * eq

/-- The undamped explicit formula for the actual character zeros and the actual
row transform, with every zero counted with its completed L - function multiplicity. -/
theorem smoothed_row_undamped_formula (hq : q % 4 = 3) {X : ℕ} (hX : 1 < X) :
    let a := 99 * Real.log (X : ℝ) / 200
    let b := Real.log (X : ℝ) / 200
    let f := fun u ↦ (smoothCorrelation a b u).re
    (∑' ρ : ℂ, (mult q ρ : ℝ) * (smoothH a b ((ρ - 1 / 2) / I)).re) =
      Real.log ((q : ℝ) / Real.pi) + psi34 + Jterm f - primeSum q f X := by
  intro a b f
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hlen : Real.log (X : ℝ) = 2 * (a + b) := by dsimp [a, b]; ring
  have h := continued_at_zero q hq (weilAdmissible_smoothCorrelation_row hX)
    (contDiff_rowCorrelation hX) (smoothSpectrum_even a b) hL.le
  change continuedZeroSide q f (Real.log X) 0 = (arithSideR q f X 0 : ℂ) at h
  rw [hlen, zeroSide_eq_transform q hq ha hb (contDiff_rowCorrelation hX), arithSideR_zero] at h
  exact_mod_cast h

/-- For a listed row the only analytic inequality left to certify is its strict margin. -/
theorem zeroRow_height60_of_margin {q : ℕ} [Fact q.Prime] (hE : IsExp7 q)
    {r : ZeroRow} (hr : r ∈ zeroRows) (hq : r.Qmin ≤ q) :
    let a := 99 * Real.log (r.X : ℝ) / 200
    let b := Real.log (r.X : ℝ) / 200
    let A := haarLowLoss a b (1 / 100)
    let f := fun u ↦ (smoothCorrelation a b u).re
    Real.log ((q : ℝ) / Real.pi) + psi34 + 14 / (3 * (2 * a - 2 * b)) - inertSum f r.X <
        -(A * (2 * logDerivativeMass q 2) +
          (smoothTailConstant a b (1 / 2) * (7321 / 12960000)) *
            (logDerivativeMass q 61 / 60)) →
    ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ (chi q).LFunction ρ = 0 ∧
      51 / 100 < ρ.re ∧ |ρ.im| ≤ 60 :=
  zeroRow_height60_obstruction hE hr hq
    (smoothed_row_undamped_formula q hE.2.1 (zeroRows_cutoff r hr).1)

end Exp7.Frontier
