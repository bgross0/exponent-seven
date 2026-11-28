import Exp7Lean.Frontier.SmoothedArch
import Exp7Lean.Frontier.Rows
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-! # Low-zero loss for the smoothed Haar rows

The real part of G is a cosine integral with a weight of one sign. The
second mean value theorem on the two sides of its maximum gives the sharp
oscillatory bound, including cancellation of the common endpoint.
-/

namespace Exp7.Frontier

open MeasureTheory Set Real

private noncomputable def weight (a b e x : ℝ) : ℝ :=
  -smoothedHaarReal a b x * sinh (e * x)

private lemma continuous_weight (a b e : ℝ) : Continuous (weight a b e) :=
  (continuous_smoothedHaarReal a b).neg.mul
    (continuous_sinh.comp (continuous_const.mul continuous_id))

private lemma shape_nonpos {a b x : ℝ} (hb : 0 < b) (hab : 2 * b ≤ a)
    (hx : 0 ≤ x) (hxL : x ≤ a + b) : smoothedHaarReal a b x ≤ 0 := by
  by_cases h : x ≤ b
  · rw [smoothedHaarReal_central hab hx h]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
  by_cases k : x ≤ a - b
  · rw [smoothedHaarReal_plateau hb (by linarith) k]
    norm_num
  · rw [smoothedHaarReal_outer hb.le hab (by linarith) hxL]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private lemma weight_nonneg {a b e x : ℝ} (hb : 0 < b) (hab : 2 * b ≤ a)
    (he : 0 ≤ e) (hx : 0 ≤ x) (hxL : x ≤ a + b) : 0 ≤ weight a b e x :=
  mul_nonneg (neg_nonneg.mpr (shape_nonpos hb hab hx hxL)) (sinh_nonneg_iff.mpr (mul_nonneg he hx))

private lemma weight_rising {a b e : ℝ} (hb : 0 < b) (hab : 2 * b ≤ a) (he : 0 ≤ e) :
    MonotoneOn (weight a b e) (Icc 0 (a - b)) := by
  intro x hx y hy hxy
  have shape (v : ℝ) (hv : v ∈ Icc 0 (a - b)) :
      -smoothedHaarReal a b v = min (v / b) 1 := by
    by_cases h : v ≤ b
    · rw [smoothedHaarReal_central hab hv.1 h, min_eq_left ((div_le_one hb).mpr h)]
      ring
    · rw [smoothedHaarReal_plateau hb (by linarith) hv.2,
        min_eq_right ((one_le_div hb).mpr (by linarith))]
      ring
  unfold weight
  rw [shape x hx, shape y hy]
  apply mul_le_mul (min_le_min_right _ (div_le_div_of_nonneg_right hxy hb.le))
    (sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hxy he))
    (sinh_nonneg_iff.mpr (mul_nonneg he hx.1))
  exact le_min (div_nonneg hy.1 hb.le) zero_le_one

private lemma weight_falling {a b e : ℝ} (hb : 0 < b) (hwide : 7 * b ≤ a)
    (he : 0 ≤ e) (hsmall : e * (a + b) ≤ 1) :
    AntitoneOn (weight a b e) (Icc (a - b) (a + b)) := by
  let f := fun x : ℝ ↦ (a + b - x) * sinh (e * x)
  have hf : AntitoneOn f (Icc (a - b) (a + b)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (by dsimp [f]; fun_prop) (by dsimp [f]; fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    have hder : HasDerivAt f
        (-sinh (e * x) + (a + b - x) * (cosh (e * x) * e)) x := by
      convert (((hasDerivAt_const x (a + b)).sub (hasDerivAt_id x)).mul
        ((Real.hasDerivAt_sinh _).comp x ((hasDerivAt_id x).const_mul e))) using 1 <;>
        simp [f, Function.comp_def, Pi.mul_def, Pi.sub_def]
    rw [hder.deriv]
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have het := mul_nonneg he hx0
    have hx1 := (mul_le_mul_of_nonneg_left hx.2.le he).trans hsmall
    have hc : cosh (e * x) ≤ 3 := by
      rw [Real.cosh_eq]
      have h1 := (Real.exp_le_exp.mpr hx1).trans Real.exp_one_lt_three.le
      have h2 : exp (-(e * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (show 0 ≤ a + b - x by linarith [hx.2])) he
    have hxe := mul_le_mul_of_nonneg_right (show (a + b - x) * 3 ≤ x by linarith [hx.1]) he
    nlinarith [Real.self_le_sinh_iff.mpr het]
  intro x hx y hy hxy
  have shape (v : ℝ) (hv : v ∈ Icc (a - b) (a + b)) : weight a b e v = f v / (2 * b) := by
    rw [weight, smoothedHaarReal_outer hb.le (by linarith) hv.1 hv.2]
    dsimp [f]
    ring
  rw [shape x hx, shape y hy]
  exact div_le_div_of_nonneg_right (hf hx hy hxy) (by positivity)

private lemma smoothG_re_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    (smoothG a b z).re =
      2 * ∫ x in (0 : ℝ)..(a + b), weight a b z.im x * cos (z.re * x) := by
  let v := fun x : ℝ ↦ smoothedHaarReal a b x * exp (-(z.im * x)) * cos (z.re * x)
  have hv : Continuous v :=
    ((continuous_smoothedHaarReal a b).mul (by fun_prop)).mul (by fun_prop)
  have htransform : (smoothG a b z).re = ∫ x : ℝ, v x := by
    rw [← complexTransform_smoothedHaar_eq_smoothG ha hb, complexTransform]
    refine (integral_re (integrable_expTwist_smoothedHaar a b z)).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    simp [expTwist, smoothedHaar_eq_ofReal, Complex.exp_re, Complex.mul_re,
      Complex.mul_im, v, mul_assoc]
  have hsupp : (∫ x in -(a + b)..(a + b), v x) = ∫ x : ℝ, v x := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    have hlt : |x| < a + b := by
      by_contra h
      exact hx (by simp [v, smoothedHaarReal_zero_of_abs_ge ha.le (not_lt.mp h)])
    exact ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
  have hneg : (∫ x in (0 : ℝ)..(a + b), v (-x)) = ∫ x in -(a + b)..0, v x := by
    simp
  rw [htransform, ← hsupp, ← intervalIntegral.integral_add_adjacent_intervals
    (hv.intervalIntegrable (-(a + b)) 0) (hv.intervalIntegrable 0 (a + b)), ← hneg,
    ← intervalIntegral.integral_add (f := fun x ↦ v (-x))
      ((hv.comp continuous_neg).intervalIntegrable _ _) (hv.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp [v, weight, smoothedHaarReal_neg, Real.sinh_eq, mul_neg]
  ring

private lemma smoothG_axis {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    (smoothG a b ((d : ℂ) * Complex.I)).re =
      2 * (cosh (a * d) - 1) * sinh (b * d) / (b * d ^ 2) := by
  have hform := smoothG_closed ha hb (z := (d : ℂ) * Complex.I)
    (mul_ne_zero (by exact_mod_cast hd.ne') Complex.I_ne_zero)
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.cos_mul_I, Complex.sin_mul_I, mul_pow, Complex.I_sq,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh] at hform
  have he : smoothG a b ((d : ℂ) * Complex.I) =
      ((2 * (cosh (a * d) - 1) * sinh (b * d) / (b * d ^ 2) : ℝ) : ℂ) := by
    rw [hform]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [he, Complex.ofReal_re]

private lemma smoothG_abs_re {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    |(smoothG a b z).re| =
      2 * |∫ x in (0 : ℝ)..(a + b), weight a b |z.im| x * cos (z.re * x)| := by
  rw [smoothG_re_integral ha hb, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  by_cases he : 0 ≤ z.im
  · rw [abs_of_nonneg he]
  · rw [abs_of_neg (lt_of_not_ge he)]
    simp only [weight, neg_mul, sinh_neg, mul_neg, neg_mul, intervalIntegral.integral_neg, abs_neg]

private lemma smoothG_mass_bound {a b d : ℝ} (hb : 0 < b) (hab : 2 * b ≤ a)
    (hd : 0 < d) {z : ℂ} (hz : |z.im| ≤ d) :
    |(smoothG a b z).re| ≤ 2 * (cosh (a * d) - 1) * sinh (b * d) / (b * d ^ 2) := by
  have ha : 0 < a := by linarith
  have hL : 0 ≤ a + b := by linarith
  have hc : Continuous (fun x ↦ weight a b |z.im| x * cos (z.re * x)) :=
    (continuous_weight ..).mul (by fun_prop)
  have haxis := smoothG_re_integral ha hb ((d : ℂ) * Complex.I)
  simp only [Complex.mul_I_im, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, zero_mul, cos_zero, mul_one] at haxis
  rw [smoothG_abs_re ha hb, ← smoothG_axis ha hb hd, haxis]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (intervalIntegral.abs_integral_le_integral_abs hL).trans
  apply intervalIntegral.integral_mono_on hL (hc.abs.intervalIntegrable _ _)
    ((continuous_weight ..).intervalIntegrable _ _)
  intro x hx
  rw [abs_mul, abs_of_nonneg (weight_nonneg hb hab (abs_nonneg _) hx.1 hx.2)]
  calc
    _ ≤ weight a b |z.im| x * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨neg_one_le_cos _, cos_le_one _⟩) (weight_nonneg hb hab (abs_nonneg _) hx.1 hx.2)
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr (mul_le_mul_of_nonneg_right hz hx.1))
        (neg_nonneg.mpr (shape_nonpos hb hab hx.1 hx.2))

private lemma smoothG_frequency_bound {a b d : ℝ} (hb : 0 < b) (hwide : 7 * b ≤ a)
    (hsmall : d * (a + b) ≤ 1) {z : ℂ} (hz : |z.im| ≤ d) :
    |z.re * (smoothG a b z).re| ≤ 4 * sinh (d * (a - b)) := by
  let e := |z.im|
  let t := z.re
  let w := weight a b e
  let c := fun x : ℝ ↦ cos (t * x)
  have h0 : 0 ≤ a - b := by linarith
  have h1 : a - b ≤ a + b := by linarith
  have he : 0 ≤ e := abs_nonneg _
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hw : Continuous w := continuous_weight ..
  have hosc : Continuous (fun x ↦ t * c x) := continuous_const.mul hc
  have hprod : Continuous (fun x ↦ w x * (t * c x)) := hw.mul hosc
  have hmono := weight_rising hb (by linarith : 2 * b ≤ a) he
  have hanti := weight_falling hb hwide he ((mul_le_mul_of_nonneg_right hz
    (show 0 ≤ a + b by linarith)).trans hsmall)
  obtain ⟨u, _, hu⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
    (f := w) h0 (weight_nonneg hb (by linarith) he le_rfl (by linarith)) hmono
    (hosc.intervalIntegrable 0 (a - b))
  obtain ⟨v, _, hv⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    (f := w) h1 (weight_nonneg hb (by linarith) he (by linarith) le_rfl) hanti
    (hosc.intervalIntegrable (a - b) (a + b))
  have prim (l r : ℝ) : (∫ x in l..r, t * c x) = sin (t * r) - sin (t * l) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hosc.intervalIntegrable _ _)
    intro x _
    convert (Real.hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul t) using 1 <;>
      simp [c, Function.comp_def, mul_comm]
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hprod.intervalIntegrable (μ := volume) 0 (a - b))
    (hprod.intervalIntegrable (μ := volume) (a - b) (a + b))
  rw [hu, hv, prim, prim] at hs
  have heq : t * (∫ x in (0 : ℝ)..(a + b), w x * c x) =
      w (a - b) * (sin (t * v) - sin (t * u)) := by
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ = ∫ x in (0 : ℝ)..(a + b), w x * (t * c x) := by
        apply intervalIntegral.integral_congr
        intro _ _
        ring
      _ = _ := by rw [← hs]; ring
  have hpeak : w (a - b) = sinh (e * (a - b)) := by
    simp [w, weight, smoothedHaarReal_plateau hb (by linarith : b ≤ a - b) le_rfl]
  have hamp : |sin (t * v) - sin (t * u)| ≤ 2 := abs_le.mpr
    ⟨by linarith [neg_one_le_sin (t * v), sin_le_one (t * u)],
     by linarith [neg_one_le_sin (t * u), sin_le_one (t * v)]⟩
  have hk := sinh_le_sinh.mpr (mul_le_mul_of_nonneg_right hz h0)
  rw [abs_mul, smoothG_abs_re (by linarith) hb]
  change |t| * (2 * |∫ x in (0 : ℝ)..(a + b), w x * c x|) ≤ _
  rw [mul_left_comm, ← abs_mul, heq, abs_mul, hpeak,
    abs_of_nonneg (sinh_nonneg_iff.mpr (mul_nonneg he h0))]
  linarith [mul_le_mul_of_nonneg_left hamp (sinh_nonneg_iff.mpr (mul_nonneg he h0))]

/-- The exact low-zero coefficient controls the transform throughout the strip.
The width and support conditions ensure the tapered weight decreases past its peak. -/
theorem smoothH_low_strip {a b d : ℝ} (hb : 0 < b) (hwide : 7 * b ≤ a)
    (hd : 0 < d) (hsmall : d * (a + b) ≤ 1) {z : ℂ} (hz : |z.im| ≤ d) :
    -haarLowLoss a b d / (1 + z.re ^ 2) ≤ (smoothH a b z).re := by
  let U := 2 * (cosh (a * d) - 1) * sinh (b * d) / (b * d ^ 2)
  let V := 4 * sinh (d * (a - b))
  let N := 2 * a - 2 * b
  let G := smoothG a b z
  have hN : 0 < N := by dsimp [N]; linarith
  have ht : 0 < 1 + z.re ^ 2 := by positivity
  have hU : |G.re| ≤ U := smoothG_mass_bound hb (by linarith) hd hz
  have hV : |z.re * G.re| ≤ V := smoothG_frequency_bound hb hwide hsmall hz
  have hU2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
  have hV2 := pow_le_pow_left₀ (abs_nonneg _) hV 2
  rw [sq_abs] at hU2 hV2
  have hsum : G.re ^ 2 * (1 + z.re ^ 2) ≤ U ^ 2 + V ^ 2 := by nlinarith
  have hcoeff : haarLowLoss a b d = (U ^ 2 + V ^ 2) / N := by
    unfold haarLowLoss U V N
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hreal : (smoothH a b z).re = (G.im ^ 2 - G.re ^ 2) / N := by
    rw [smoothH_product, smoothG_neg]
    have hcast : 2 * (a : ℂ) - 2 * b = (N : ℂ) := by dsimp [N]; push_cast; rfl
    rw [hcast, Complex.div_ofReal_re]
    simp only [G, Complex.mul_re, Complex.neg_re, Complex.neg_im]
    ring
  rw [hreal, hcoeff, div_le_iff₀ ht, ← neg_div, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hN]
  nlinarith [mul_nonneg (sq_nonneg G.im) ht.le]

/-- Every cutoff in the four-row range satisfies the taper bound at strip half-width `1/100`. -/
theorem smoothH_row_low_zero {X : ℕ} (hX : 1 < X) (hmax : X ≤ 1000000)
    (ρ : ℂ) (hstrip : |ρ.re - 1 / 2| ≤ 1 / 100) :
    let a := 99 * log (X : ℝ) / 200
    let b := log (X : ℝ) / 200
    (-haarLowLoss a b (1 / 100)) / (1 + ρ.im ^ 2) ≤
      (smoothH a b ((ρ - 1 / 2) / Complex.I)).re := by
  intro a b
  have hL : 0 < log (X : ℝ) := log_pos (by exact_mod_cast hX)
  have hXpow : (X : ℝ) ≤ 2 ^ 20 := (show (X : ℝ) ≤ 1000000 by exact_mod_cast hmax).trans
    (by norm_num)
  have hbound := Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) hXpow
  rw [Real.log_pow] at hbound
  norm_num at hbound
  have hp := zeroFrequency_parts ρ
  have hz : |((ρ - 1 / 2) / Complex.I).im| ≤ 1 / 100 := by rwa [hp.2, abs_sub_comm]
  have h := smoothH_low_strip (a := a) (b := b) (by dsimp [b]; positivity)
    (by dsimp [a, b]; linarith) (by norm_num : (0 : ℝ) < 1 / 100)
    (by dsimp [a, b]; linarith [Real.log_two_lt_d9]) hz
  rwa [hp.1] at h

open Exp7.EF

/-- Each listed row discharges both transform estimates and the inert cutoff.
Only the undamped identity and the strict margin involving the zero masses remain. -/
theorem zeroRow_height60_obstruction {q : ℕ} [Fact q.Prime] (hE : IsExp7 q)
    {r : ZeroRow} (hr : r ∈ zeroRows) (hq : r.Qmin ≤ q) :
    let a := 99 * log (r.X : ℝ) / 200
    let b := log (r.X : ℝ) / 200
    let A := haarLowLoss a b (1 / 100)
    let f := fun u ↦ (smoothCorrelation a b u).re
    let H := fun ρ : ℂ ↦ (smoothH a b ((ρ - 1 / 2) / Complex.I)).re
    (∑' ρ : ℂ, (mult q ρ : ℝ) * H ρ) =
        log ((q : ℝ) / π) + psi34 + Jterm f - primeSum q f r.X →
    log ((q : ℝ) / π) + psi34 + 14 / (3 * (2 * a - 2 * b)) - inertSum f r.X <
        -(A * (2 * logDerivativeMass q 2) +
          (smoothTailConstant a b (1 / 2) * (7321 / 12960000)) *
            (logDerivativeMass q 61 / 60)) →
    ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ (chi q).LFunction ρ = 0 ∧
        51 / 100 < ρ.re ∧ |ρ.im| ≤ 60 := by
  intro a b A f H hEF hmargin
  obtain ⟨hX, hcut⟩ := zeroRows_cutoff r hr
  have hmax : r.X ≤ 1000000 := by
    simp only [zeroRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide
  exact row_height60_zero_obstruction hE hX (hcut.trans_le hq) hEF
    (fun ρ _ _ hstrip ↦ smoothH_row_low_zero hX hmax ρ hstrip) hmargin

end Exp7.Frontier
