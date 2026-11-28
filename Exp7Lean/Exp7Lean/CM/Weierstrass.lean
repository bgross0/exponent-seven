import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Analytic foundations for the curve of a complex period lattice

The functions in this file are Mathlib's actual Weierstrass functions, defined
by convergent lattice sums. No arithmetic identification or modular-polynomial
interpretation is assumed.
-/

noncomputable section

open Complex Filter Set
open scoped Topology

namespace Exp7.CM

namespace PeriodCurve

variable (L : PeriodPair)

/-- The reciprocal of a shifted Weierstrass function, with its removable
values at lattice points filled in by zero. -/
def reciprocal (a z : ℂ) : ℂ := by
  classical
  exact if z ∈ L.lattice then 0 else (L.weierstrassP z - a)⁻¹

@[simp] theorem reciprocal_coe (a : ℂ) (z : L.lattice) :
    reciprocal L a z = 0 := by simp [reciprocal]

theorem reciprocal_periodic (a z : ℂ) (w : L.lattice) :
    reciprocal L a (z + w) = reciprocal L a z := by
  classical
  have hm : z + (w : ℂ) ∈ L.lattice ↔ z ∈ L.lattice :=
    ⟨fun h => (L.lattice.add_mem_iff_left w.property).mp h,
      fun h => L.lattice.add_mem h w.property⟩
  simp only [reciprocal, hm, L.weierstrassP_add_coe]

/-- If the shifted function has no zero off the lattice, its reciprocal
extends analytically across every lattice point. -/
theorem analyticAt_reciprocal (a : ℂ)
    (ha : ∀ z ∉ L.lattice, L.weierstrassP z ≠ a) (x : ℂ) :
    AnalyticAt ℂ (reciprocal L a) x := by
  classical
  by_cases hx : x ∈ L.lattice
  · let D : ℂ → ℂ := fun z =>
      (z - x) ^ 2 * (L.weierstrassPExcept x z - a) + 1 -
        (z - x) ^ 2 * (x ^ 2)⁻¹
    have hd : AnalyticAt ℂ D x := by
      have hp := L.analyticAt_weierstrassPExcept x
      dsimp [D]
      fun_prop
    have hdx : D x ≠ 0 := by simp [D]
    have hg : AnalyticAt ℂ (fun z => (z - x) ^ 2 / D z) x :=
      (by fun_prop : AnalyticAt ℂ (fun z : ℂ => (z - x) ^ 2) x).div hd hdx
    apply hg.congr
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds x] with z hz
    by_cases hzx : z = x
    · subst z
      simp [reciprocal, hx, D]
    · have hzL : z ∉ L.lattice := by
        exact fun hzL => hz ⟨hzL, hzx⟩
      have hsq : (z - x) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hzx)
      have hident := L.ite_eq_one_sub_sq_mul_weierstrassP x hx z
      rw [ite_eq_right hzx, div_eq_mul_inv] at hident
      have hDz : D z = (z - x) ^ 2 * (L.weierstrassP z - a) := by
        dsimp [D]
        linear_combination -hident
      simp only [reciprocal, ite_eq_right hzL, hDz]
      field_simp
  · have hp : AnalyticAt ℂ (fun z => L.weierstrassP z - a) x :=
      (L.analyticOnNhd_weierstrassP x hx).sub analyticAt_const
    apply (hp.inv (sub_ne_zero.mpr (ha x hx))).congr
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with z hz
    simp only [reciprocal, ite_eq_right (show z ∉ L.lattice from hz)]
    rfl

/-- Every finite complex value is attained by the actual Weierstrass function
away from its period lattice. The proof fills in a reciprocal and applies
Liouville's theorem to its compact periodic range. -/
theorem exists_weierstrassP_eq (a : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ L.weierstrassP z = a := by
  classical
  by_contra! ha
  have hd : Differentiable ℂ (reciprocal L a) :=
    fun z => (analyticAt_reciprocal L a ha z).differentiableAt
  have hb := (IsZLattice.isCompact_range_of_periodic L.lattice _ hd.continuous
    (fun z w hw => reciprocal_periodic L a z ⟨w, hw⟩)).isBounded
  have he := hd.apply_eq_apply_of_bounded hb (L.ω₁ / 2) 0
  have hz := L.ω₁_div_two_notMem_lattice
  simp only [reciprocal, ite_eq_right hz, ite_eq_left (L.lattice.zero_mem), inv_eq_zero,
    sub_eq_zero] at he
  exact ha _ hz he

/-- A shifted Weierstrass function has finite meromorphic order at every point.
Its surjectivity supplies a nonzero analytic germ, and the meromorphic identity
theorem propagates nonvanishing of the germ through the complex plane. -/
theorem shifted_order_ne_top (a z : ℂ) :
    meromorphicOrderAt (fun w => L.weierstrassP w - a) z ≠ ⊤ := by
  obtain ⟨w, hw, hwa⟩ := exists_weierstrassP_eq L (a + 1)
  have han : AnalyticAt ℂ (fun t => L.weierstrassP t - a) w :=
    (L.analyticOnNhd_weierstrassP w hw).sub analyticAt_const
  have horder : meromorphicOrderAt (fun t => L.weierstrassP t - a) w = 0 := by
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (by simp [hwa])]
    rfl
  have hm : MeromorphicOn (fun t => L.weierstrassP t - a) Set.univ :=
    fun t _ => (L.meromorphic_weierstrassP t).sub (MeromorphicAt.const a t)
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ w) (mem_univ z) (by rw [horder]; simp)

/-- The differential equation for the actual Weierstrass function rules out
a repeated root of its cubic: at a point above such a root, the derivative
would have order both one less than and at least the order of the function. -/
theorem cubic_root_simple (a : ℂ)
    (ha : 4 * a ^ 3 - L.g₂ * a - L.g₃ = 0) :
    12 * a ^ 2 - L.g₂ ≠ 0 := by
  intro hder
  obtain ⟨z, hz, hza⟩ := exists_weierstrassP_eq L a
  let F : ℂ → ℂ := fun w => L.weierstrassP w - a
  have hF : AnalyticAt ℂ F z :=
    (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
  have hFz : F z = 0 := by simp [F, hza]
  have hfinite : meromorphicOrderAt F z ≠ ⊤ := shifted_order_ne_top L a z
  let n : ℤ := (meromorphicOrderAt F z).untop₀
  have hn : meromorphicOrderAt F z = (n : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top hfinite).symm
  have hnpos : 0 < n := by
    have hp := (tendsto_zero_iff_meromorphicOrderAt_pos hF.meromorphicAt).mp
      (by simpa only [hFz] using
        hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [hn] at hp
    exact_mod_cast hp
  have hd : meromorphicOrderAt (deriv F) z = ((n - 1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hnpos.ne') hn
  have hG : AnalyticAt ℂ (fun w => 4 * F w + 12 * a) z := by fun_prop
  have hid : (fun w => deriv F w ^ 2) =ᶠ[𝓝[≠] z]
      (fun w => F w ^ 2 * (4 * F w + 12 * a)) := by
    have hnear : ∀ᶠ w in 𝓝 z, w ∉ L.lattice :=
      L.isClosed_lattice.isOpen_compl.mem_nhds hz
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with w hw
    dsimp [F]
    rw [deriv_sub_const, L.deriv_weierstrassP, L.derivWeierstrassP_sq w hw]
    linear_combination ha + (L.weierstrassP w - a) * hder
  have ho := meromorphicOrderAt_congr hid
  change meromorphicOrderAt ((deriv F) ^ 2) z =
    meromorphicOrderAt (F ^ 2 * (fun w => 4 * F w + 12 * a)) z at ho
  rw [meromorphicOrderAt_pow hF.deriv.meromorphicAt,
    meromorphicOrderAt_mul (hF.pow 2).meromorphicAt hG.meromorphicAt,
    meromorphicOrderAt_pow hF.meromorphicAt, hd, hn] at ho
  have hle : ((2 * n : ℤ) : WithTop ℤ) ≤ ((2 * (n - 1) : ℤ) : WithTop ℤ) := by
    calc
      ((2 * n : ℤ) : WithTop ℤ) = 2 * (n : WithTop ℤ) := by norm_cast
      _ ≤ 2 * (n : WithTop ℤ) + meromorphicOrderAt (fun w => 4 * F w + 12 * a) z :=
        le_add_of_nonneg_right hG.meromorphicOrderAt_nonneg
      _ = 2 * ((n - 1 : ℤ) : WithTop ℤ) := ho.symm
      _ = ((2 * (n - 1) : ℤ) : WithTop ℤ) := by norm_cast
  norm_cast at hle
  omega

/-- The cubic obtained from the genuine lattice-sum Weierstrass function is
nonsingular. This is the analytic input needed to construct its elliptic
curve, proved without a CM or uniformization hypothesis. -/
theorem discriminant_ne_zero : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  intro hΔ
  by_cases h₂ : L.g₂ = 0
  · have h₃sq : L.g₃ ^ 2 = 0 := by
      rw [h₂] at hΔ
      linear_combination -(1 / 27 : ℂ) * hΔ
    have h₃ : L.g₃ = 0 := sq_eq_zero_iff.mp h₃sq
    exact cubic_root_simple L 0 (by simp [h₂, h₃]) (by simp [h₂])
  · let a : ℂ := -3 * L.g₃ / (2 * L.g₂)
    have ha : 2 * L.g₂ * a + 3 * L.g₃ = 0 := by
      dsimp [a]
      field_simp
      ring
    have hasq : 4 * L.g₂ ^ 2 * a ^ 2 - 9 * L.g₃ ^ 2 = 0 := by
      linear_combination (2 * L.g₂ * a - 3 * L.g₃) * ha
    have hprod : L.g₂ ^ 2 * (12 * a ^ 2 - L.g₂) = 0 := by
      linear_combination 3 * hasq - hΔ
    have hder : 12 * a ^ 2 - L.g₂ = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 h₂)
    have hroot : 4 * a ^ 3 - L.g₂ * a - L.g₃ = 0 := by
      linear_combination (a / 3) * hder - (1 / 3 : ℂ) * ha
    exact cubic_root_simple L a hroot hder

end PeriodCurve

end Exp7.CM
