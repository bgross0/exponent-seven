import Exp7Lean.Frontier.Undamped
import Exp7Lean.Numerics.Constants
import Mathlib.Analysis.SumIntegralComparisons

/-! # Conductor bounds for the two zero masses in the height-60 rows -/

namespace Exp7.Frontier

open Real Set Exp7.EF

private lemma log_sum_bound (N : ℕ) :
    ∑ n ∈ Finset.range N, log (n : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2 + 3 * log 2 / 4 := by
  let f := fun x : ℝ ↦ log x / x ^ 2
  let F := fun x : ℝ ↦ -(1 + log x) / x
  have anti : AntitoneOn f (Ici 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact (continuousOn_log.mono (fun x hx ↦ by have := hx.out; grind)).div
        (by fun_prop) (fun x hx ↦ by have := hx.out; positivity)
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : x ≠ 0 := by have := hx.out; linarith
      exact (((hasDerivAt_log hx0).div ((hasDerivAt_id x).pow 2)
        (pow_ne_zero _ hx0)).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx2 : 2 < x := hx
      have hx0 : 0 < x := by linarith
      have hd := ((hasDerivAt_log hx0.ne').div ((hasDerivAt_id x).pow 2)
        (pow_ne_zero _ hx0.ne')).deriv
      change deriv (log / id ^ (2:ℕ)) x ≤ 0
      rw [hd]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      rw [sq, inv_mul_cancel_left₀ hx0.ne' x]
      nlinarith [mul_le_mul_of_nonneg_right
        (show 1 / 2 ≤ log x from (by linarith [log_two_gt_d9] : 1 / 2 ≤ log 2).trans
          (log_le_log (by norm_num) hx2.le)) hx0.le]
  have hF (x : ℝ) (hx : 2 ≤ x) : HasDerivAt F (f x) x := by
    have hp : 0 < x := by linarith
    convert ((((hasDerivAt_log hp.ne').const_add 1).neg).div (hasDerivAt_id x) hp.ne') using 1
    all_goals first | rfl | (simp [f]; field_simp; ring)
  by_cases hn : N < 3
  · interval_cases N <;> norm_num [Finset.sum_range_succ] <;> linarith [log_two_gt_d9]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ N by omega)
  have hk : (2:ℝ) ≤ 2 + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hanti : AntitoneOn f (Icc 2 (2 + k)) := anti.mono Icc_subset_Ici_self
  have cmp := hanti.sum_le_integral (x₀ := 2) (a := k)
  have hi : IntervalIntegrable f MeasureTheory.volume 2 (2 + k) :=
    (show AntitoneOn f (uIcc 2 (2 + k)) by rwa [uIcc_of_le hk]).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (fun x hx ↦ hF x (by rw [uIcc_of_le hk] at hx; exact hx.1)) hi] at cmp
  have hneg : F (2 + k) ≤ 0 := by
    dsimp [F]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    linarith [log_nonneg (show 1 ≤ (2:ℝ) + k by linarith)]
  rw [Finset.sum_range_add]
  norm_num [Finset.sum_range_succ]
  have he (i : ℕ) : log ((3:ℝ) + i) / (3 + i)^2 = f (2 + ↑(i+1)) := by
    dsimp [f]; push_cast; ring_nf
  simp only [Nat.cast_add, he]
  simp only [Nat.cast_add] at cmp
  dsimp [F] at cmp hneg
  linarith

/-- Uniform real-axis bound from the absolutely convergent Dirichlet series. -/
theorem re_logDerivative_le {σ : ℝ} (hσ : 2 ≤ σ) (q : ℕ) [Fact q.Prime] :
    |(logDeriv (chi q).LFunction (σ : ℂ)).re| ≤ 1/2 + 3 * log 2 / 4 := by
  let g := fun n : ℕ ↦ coeff q n * (n : ℝ) ^ (-σ)
  have hδ : 1 / 2 < σ - 1 / 2 := by linarith
  have heq := re_logDeriv_LFunction q (σ - 1/2) hδ 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero,
    show 1/2 + (σ - 1/2) = σ by ring, dirichletR, Real.cos_zero, mul_one,
    show -(1/2 : ℝ) - (σ - 1/2) = -σ by ring] at heq
  change (logDeriv (chi q).LFunction (σ : ℂ)).re = -∑' n, g n at heq
  rw [heq, abs_neg, ← Real.norm_eq_abs]
  have hs := summable_abs_coeff_mul_rpow q hδ
  rw [show -(1/2 : ℝ) - (σ - 1/2) = -σ by ring] at hs
  have hnorm (n : ℕ) : ‖g n‖ = |coeff q n| * (n : ℝ)^(-σ) := by
    simp [g, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg n) _)]
  apply (norm_tsum_le_tsum_norm (by simpa only [hnorm] using hs)).trans
  apply (hs.congr fun n ↦ (hnorm n).symm).tsum_le_of_sum_range_le
  intro N
  refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (log_sum_bound N)
  rw [hnorm]
  by_cases hn : n = 0
  · simp [hn, coeff]
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hpow := Real.rpow_le_rpow_of_exponent_le h1 (show -σ ≤ -(2:ℝ) by linarith)
  rw [rpow_neg (Nat.cast_nonneg n) 2, rpow_two] at hpow
  rw [div_eq_mul_inv]
  exact mul_le_mul ((abs_coeff_le q n).trans ArithmeticFunction.vonMangoldt_le_log)
    hpow (rpow_nonneg (by positivity) _) (log_nonneg h1)

variable (q : ℕ) [Fact q.Prime]

theorem conductorMass_two_le (hq : q % 4 = 3) :
    2 * logDerivativeMass q 2 ≤ log q + 1 := by
  have h := (le_abs_self _).trans (re_logDerivative_le (by norm_num : (2:ℝ) ≤ 2) q)
  have hψ := Complex.digamma_apply_add_one (1/2 : ℂ) (fun n ↦ by
    intro he
    have := congrArg Complex.re he
    simp at this; linarith)
  rw [Complex.digamma_one_half] at hψ
  have hψr := congrArg Complex.re hψ
  norm_num [Complex.log_re, Complex.norm_ofNat] at hψr
  rw [logDerivativeMass_eq q hq (by norm_num),
    log_div (by exact_mod_cast (Fact.out : q.Prime).ne_zero) Real.pi_ne_zero]
  norm_num at h ⊢
  linarith [Num.gamma_mem.1, Num.log_pi_mem.1, log_two_gt_d9]

theorem conductorMass_sixtyOne_le (hq : q % 4 = 3) :
    logDerivativeMass q 61 / 60 ≤
      (log q - log π + (harmonic 30 : ℚ) - eulerMascheroniConstant + 4) / 120 := by
  have h := (le_abs_self _).trans (re_logDerivative_le (by norm_num : (2:ℝ) ≤ 61) q)
  have hψ := congrArg Complex.re (Complex.digamma_nat_add_one 30)
  norm_num only [Nat.cast_ofNat, Complex.sub_re, Complex.ratCast_re, Complex.ofReal_re] at hψ
  rw [logDerivativeMass_eq q hq (by norm_num),
    log_div (by exact_mod_cast (Fact.out : q.Prime).ne_zero) Real.pi_ne_zero]
  norm_num at h hψ ⊢
  linarith [log_two_lt_d9]

/-- The conductor-only lower threshold for the row's inert prime-power sum.
Here `lq` is the logarithm of the upper endpoint of the conductor interval. -/
noncomputable def requiredPrimeSum (X : ℕ) (lq : ℝ) : ℝ :=
  let a := 99 * log X / 200
  let b := log X / 200
  lq - log π + psi34 + 14 / (3 * (2*a - 2*b)) +
    haarLowLoss a b (1/100) * (lq + 1) +
    smoothTailConstant a b (1/2) * (7321/12960000) *
      ((lq - log π + (harmonic 30 : ℚ) - eulerMascheroniConstant + 4) / 120)

theorem zeroRow_height60_of_prime_sum {r : ZeroRow} (hr : r ∈ zeroRows)
    (hE : IsExp7 q) (hlo : r.Qmin ≤ q) (hhi : q ≤ r.Qmax)
    (hsum : requiredPrimeSum r.X (log r.Qmax) <
      inertSum (fun u ↦ (smoothCorrelation (99 * log r.X / 200) (log r.X / 200) u).re) r.X) :
    ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ (chi q).LFunction ρ = 0 ∧
      51 / 100 < ρ.re ∧ |ρ.im| ≤ 60 := by
  have hx : 0 < log (r.X : ℝ) := log_pos (by exact_mod_cast (zeroRows_cutoff r hr).1)
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hqlog := log_le_log hq0 (show (q : ℝ) ≤ r.Qmax by exact_mod_cast hhi)
  apply zeroRow_height60_of_margin hE hr hlo
  let a := 99 * log r.X / 200
  let b := log r.X / 200
  have hab : b < a := by dsimp [a,b]; linarith
  have hA : 0 ≤ haarLowLoss a b (1/100) := by
    have hn : 0 < 2*a - 2*b := by linarith
    unfold haarLowLoss
    positivity
  have hC := mul_nonneg (smoothTailConstant_nonneg hab (1/2)) (by norm_num : (0:ℝ) ≤ 7321/12960000)
  have hl := mul_le_mul_of_nonneg_left ((conductorMass_two_le q hE.2.1).trans
    (add_le_add_left hqlog 1)) hA
  have hh := mul_le_mul_of_nonneg_left (conductorMass_sixtyOne_le q hE.2.1) hC
  have hm : (log q - log π + (harmonic 30 : ℚ) - eulerMascheroniConstant + 4) / 120 ≤
      (log r.Qmax - log π + (harmonic 30 : ℚ) - eulerMascheroniConstant + 4) / 120 := by
    linarith only [hqlog]
  have he := mul_le_mul_of_nonneg_left hm hC
  rw [log_div hq0.ne' pi_ne_zero]
  unfold requiredPrimeSum at hsum
  dsimp [a,b] at hl hh he
  linarith only [hsum, hl, hh, he, hqlog]

end Exp7.Frontier
