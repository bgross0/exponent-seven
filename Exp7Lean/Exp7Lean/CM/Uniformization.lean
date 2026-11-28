import Exp7Lean.CM.Weierstrass
import Exp7Lean.CM.Parametrization

/-!
# Injectivity of the actual Weierstrass parametrization

The analytic differential equation determines a germ from its value and first
derivative. The meromorphic identity theorem and the literal pole lattice then
show that the pair `(℘, ℘')` separates lattice cosets. This file constructs a
bijection with the actual elliptic-curve points; compatibility with the curve
addition law is a separate statement.
-/

noncomputable section

open Complex Filter Set
open scoped Topology

namespace Exp7.CM.PeriodCurve

variable (L : PeriodPair)

/-- The derivative of `℘` is not locally identically zero anywhere. Its pole
at zero has order three, and the meromorphic identity theorem propagates
finiteness of its order through the complex plane. -/
theorem derivative_order_ne_top (z : ℂ) :
    meromorphicOrderAt L.derivWeierstrassP z ≠ ⊤ := by
  have h₀ : meromorphicOrderAt L.derivWeierstrassP 0 = ((-3 : ℤ) : WithTop ℤ) := by
    have h := meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (n := -2)
      (by norm_num) (by simpa using L.order_weierstrassP 0 L.lattice.zero_mem)
    simpa [L.deriv_weierstrassP] using h
  have hm : MeromorphicOn L.derivWeierstrassP Set.univ :=
    fun z _ => L.meromorphic_derivWeierstrassP z
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ 0) (mem_univ z) (by rw [h₀]; simp)

/-- Differentiating the cubic relation yields the second-order Weierstrass
equation. Isolated zeros of `℘'` are handled by continuity. -/
theorem second_deriv_weierstrass (z : ℂ) (hz : z ∉ L.lattice) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have hcancel (w : ℂ) (hw : w ∉ L.lattice) (hw' : L.derivWeierstrassP w ≠ 0) :
      deriv L.derivWeierstrassP w = 6 * L.weierstrassP w ^ 2 - L.g₂ / 2 := by
    have hP : HasDerivAt L.weierstrassP (L.derivWeierstrassP w) w := by
      simpa only [L.deriv_weierstrassP] using
        (L.analyticOnNhd_weierstrassP w hw).differentiableAt.hasDerivAt
    have hP' := (L.analyticOnNhd_derivWeierstrassP w hw).differentiableAt.hasDerivAt
    have hrel : (fun t => L.derivWeierstrassP t ^ 2) =ᶠ[𝓝 w]
        (fun t => 4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hw] with t ht
      exact L.derivWeierstrassP_sq t ht
    have he := (hP'.pow 2).unique
      ((((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃
        |>.congr_of_eventuallyEq hrel)
    have hp : L.derivWeierstrassP w *
        (deriv L.derivWeierstrassP w - (6 * L.weierstrassP w ^ 2 - L.g₂ / 2)) = 0 := by
      linear_combination he / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hw')
  have hnear : ∀ᶠ w in 𝓝 z, w ∉ L.lattice :=
    L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have hneq := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (L.meromorphic_derivWeierstrassP z)).mp (derivative_order_ne_top L z)
  have he : (fun w => deriv L.derivWeierstrassP w) =ᶠ[𝓝[≠] z]
      (fun w => 6 * L.weierstrassP w ^ 2 - L.g₂ / 2) := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hneq] with w hw hw'
    exact hcancel w hw hw'
  have hleft := (L.analyticOnNhd_derivWeierstrassP z hz).deriv.continuousAt
  have hright : ContinuousAt (fun w => 6 * L.weierstrassP w ^ 2 - L.g₂ / 2) z := by
    have hp := (L.analyticOnNhd_weierstrassP z hz).continuousAt
    fun_prop
  exact tendsto_nhds_unique_of_eventuallyEq
    (hleft.tendsto.mono_left nhdsWithin_le_nhds)
    (hright.tendsto.mono_left nhdsWithin_le_nhds) he

/-- An analytic solution of a homogeneous second-order equation with zero
value and zero first derivative has a zero germ. The proof compares orders,
so no separate analytic ODE existence or uniqueness theorem is assumed. -/
theorem order_eq_top_of_second_order_equation (D G : ℂ → ℂ) (z : ℂ)
    (hD : AnalyticAt ℂ D z) (hG : AnalyticAt ℂ G z)
    (hD₀ : D z = 0) (hD₁ : deriv D z = 0)
    (hODE : deriv (deriv D) =ᶠ[𝓝[≠] z] G * D) :
    meromorphicOrderAt D z = ⊤ := by
  by_contra hfinite
  let n : ℤ := (meromorphicOrderAt D z).untop₀
  have hn : meromorphicOrderAt D z = (n : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top hfinite).symm
  have hnpos : 0 < n := by
    have hp := (tendsto_zero_iff_meromorphicOrderAt_pos hD.meromorphicAt).mp
      (by simpa only [hD₀] using hD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [hn] at hp
    exact_mod_cast hp
  have hd : meromorphicOrderAt (deriv D) z = ((n - 1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hnpos.ne') hn
  have hdnpos : 0 < n - 1 := by
    have hp := (tendsto_zero_iff_meromorphicOrderAt_pos hD.deriv.meromorphicAt).mp
      (by simpa only [hD₁] using hD.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [hd] at hp
    exact_mod_cast hp
  have hdd : meromorphicOrderAt (deriv (deriv D)) z =
      (((n - 1) - 1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hdnpos.ne') hd
  have he := meromorphicOrderAt_congr hODE
  rw [meromorphicOrderAt_mul hG.meromorphicAt hD.meromorphicAt, hn, hdd] at he
  have hle : (n : WithTop ℤ) ≤ (((n - 1) - 1 : ℤ) : WithTop ℤ) := by
    calc
      (n : WithTop ℤ) ≤ meromorphicOrderAt G z + (n : WithTop ℤ) :=
        le_add_of_nonneg_left hG.meromorphicOrderAt_nonneg
      _ = (((n - 1) - 1 : ℤ) : WithTop ℤ) := he.symm
  norm_cast at hle
  omega

/-- Equality of both actual Weierstrass coordinates forces two complex
arguments to differ by a literal period. -/
theorem sub_mem_lattice_of_weierstrass_eq (z w : ℂ)
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (h₀ : L.weierstrassP z = L.weierstrassP w)
    (h₁ : L.derivWeierstrassP z = L.derivWeierstrassP w) :
    z - w ∈ L.lattice := by
  let F : ℂ → ℂ := fun t => L.weierstrassP (t + z)
  let G : ℂ → ℂ := fun t => L.weierstrassP (t + w)
  let D : ℂ → ℂ := fun t => F t - G t
  let A : ℂ → ℂ := fun t => 6 * (F t + G t)
  have hF : AnalyticAt ℂ F 0 := by
    exact AnalyticAt.fun_comp (f := fun t : ℂ => t + z) (x := 0)
      (L.analyticOnNhd_weierstrassP (0 + z) (by simpa using hz)) (by fun_prop)
  have hG : AnalyticAt ℂ G 0 := by
    exact AnalyticAt.fun_comp (f := fun t : ℂ => t + w) (x := 0)
      (L.analyticOnNhd_weierstrassP (0 + w) (by simpa using hw)) (by fun_prop)
  have hD : AnalyticAt ℂ D 0 := hF.sub hG
  have hA : AnalyticAt ℂ A 0 := by dsimp [A]; fun_prop
  have hD₀ : D 0 = 0 := by simpa [D, F, G] using sub_eq_zero.mpr h₀
  have hnearZ : ∀ᶠ t in 𝓝 (0 : ℂ), t + z ∉ L.lattice := by
    have ht : Tendsto (fun t : ℂ => t + z) (𝓝 0) (𝓝 z) := by
      simpa only [zero_add] using (continuous_add_const z).tendsto (0 : ℂ)
    exact ht.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have hnearW : ∀ᶠ t in 𝓝 (0 : ℂ), t + w ∉ L.lattice := by
    have ht : Tendsto (fun t : ℂ => t + w) (𝓝 0) (𝓝 w) := by
      simpa only [zero_add] using (continuous_add_const w).tendsto (0 : ℂ)
    exact ht.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds hw)
  have hfirst : deriv D =ᶠ[𝓝 (0 : ℂ)]
      (fun t => L.derivWeierstrassP (t + z) - L.derivWeierstrassP (t + w)) := by
    filter_upwards [hnearZ, hnearW] with t htZ htW
    have hz' := (L.analyticOnNhd_weierstrassP (t + z) htZ).differentiableAt.comp t
      (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => s + z) t)
    have hw' := (L.analyticOnNhd_weierstrassP (t + w) htW).differentiableAt.comp t
      (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => s + w) t)
    change DifferentiableAt ℂ (fun s => L.weierstrassP (s + z)) t at hz'
    change DifferentiableAt ℂ (fun s => L.weierstrassP (s + w)) t at hw'
    dsimp [D, F, G]
    rw [deriv_fun_sub hz' hw', deriv_comp_add_const, deriv_comp_add_const,
      L.deriv_weierstrassP]
  have hD₁ : deriv D 0 = 0 := by
    rw [hfirst.eq_of_nhds]
    simpa using sub_eq_zero.mpr h₁
  have hODE : deriv (deriv D) =ᶠ[𝓝[≠] (0 : ℂ)] A * D := by
    filter_upwards [hnearZ.filter_mono nhdsWithin_le_nhds,
      hnearW.filter_mono nhdsWithin_le_nhds,
      hfirst.deriv.filter_mono nhdsWithin_le_nhds] with t htZ htW htD
    have hz' := (L.analyticOnNhd_derivWeierstrassP (t + z) htZ).differentiableAt.comp t
      (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => s + z) t)
    have hw' := (L.analyticOnNhd_derivWeierstrassP (t + w) htW).differentiableAt.comp t
      (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => s + w) t)
    change DifferentiableAt ℂ (fun s => L.derivWeierstrassP (s + z)) t at hz'
    change DifferentiableAt ℂ (fun s => L.derivWeierstrassP (s + w)) t at hw'
    rw [htD, deriv_fun_sub hz' hw', deriv_comp_add_const, deriv_comp_add_const,
      second_deriv_weierstrass L _ htZ, second_deriv_weierstrass L _ htW]
    dsimp [A, D, F, G]
    ring
  have hzero := order_eq_top_of_second_order_equation D A 0 hD hA hD₀ hD₁ hODE
  have hMF : Meromorphic F :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr
      L.meromorphic_weierstrassP
  have hMG : Meromorphic G :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr
      L.meromorphic_weierstrassP
  have hMD : MeromorphicOn D Set.univ := fun t _ => (hMF t).sub (hMG t)
  have hzero' := hMD.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ 0) (mem_univ (-z)) hzero
  have heq : F =ᶠ[𝓝[≠] (-z)] G := by
    simpa only [D, sub_eq_zero, Filter.EventuallyEq] using meromorphicOrderAt_eq_top_iff.mp hzero'
  have ho := meromorphicOrderAt_congr heq
  change meromorphicOrderAt (L.weierstrassP ∘ (· + z)) (-z) =
    meromorphicOrderAt (L.weierstrassP ∘ (· + w)) (-z) at ho
  rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, neg_add_cancel,
    L.order_weierstrassP 0 L.lattice.zero_mem] at ho
  by_contra hnot
  have hnot' : -z + w ∉ L.lattice := by
    intro h
    apply hnot
    convert L.lattice.neg_mem h using 1; ring
  have hnonneg := (L.analyticOnNhd_weierstrassP (-z + w) hnot').meromorphicOrderAt_nonneg
  rw [← ho] at hnonneg
  change ((0 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ) at hnonneg
  norm_cast at hnonneg

/-- The actual parametrized points coincide exactly on lattice cosets. -/
theorem point_eq_point_iff (z w : ℂ) : point L z = point L w ↔ z - w ∈ L.lattice := by
  constructor
  · intro h
    by_cases hz : z ∈ L.lattice
    · have hw : w ∈ L.lattice := (point_eq_zero L w).mp (by rw [← h, point_of_mem L z hz])
      exact L.lattice.sub_mem hz hw
    · have hw : w ∉ L.lattice := by
        intro hw
        have hz' : z ∈ L.lattice := (point_eq_zero L z).mp (by rw [h, point_of_mem L w hw])
        exact hz hz'
      rw [point_of_notMem L z hz, point_of_notMem L w hw] at h
      simp only [WeierstrassCurve.Affine.Point.mk,
        WeierstrassCurve.Affine.Point.some.injEq] at h
      apply sub_mem_lattice_of_weierstrass_eq L z w hz hw h.1
      linear_combination 2 * h.2
  · intro h
    have hp := point_periodic L w ⟨z - w, h⟩
    simpa using hp

/-- The map from the literal complex torus to the actual elliptic-curve
points is injective. -/
theorem torusPoint_injective : Function.Injective (torusPoint L) := by
  intro x y h
  obtain ⟨z, rfl⟩ := Torus.mk_surjective L.lattice x
  obtain ⟨w, rfl⟩ := Torus.mk_surjective L.lattice y
  have hmem := (point_eq_point_iff L z w).mp h
  have heq := (Torus.mk_eq_zero L.lattice (z - w)).mpr hmem
  rw [map_sub, sub_eq_zero] at heq
  exact heq

/-- A bijection implemented by the actual Weierstrass parametrization.
This does not yet assert compatibility with the elliptic-curve group law. -/
def pointEquiv : Torus L.lattice ≃ (curve L).toAffine.Point :=
  Equiv.ofBijective (torusPoint L) ⟨torusPoint_injective L, torusPoint_surjective L⟩

@[simp] theorem pointEquiv_apply (z : Torus L.lattice) :
    pointEquiv L z = torusPoint L z := rfl

@[simp] theorem pointEquiv_mk (z : ℂ) :
    pointEquiv L (Torus.mk L.lattice z) = point L z := rfl

@[simp] theorem pointEquiv_zero : pointEquiv L 0 = 0 := torusPoint_zero L

@[simp] theorem pointEquiv_neg (z : Torus L.lattice) :
    pointEquiv L (-z) = -pointEquiv L z := torusPoint_neg L z

end Exp7.CM.PeriodCurve
