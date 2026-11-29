import Exp7Lean.CM.Uniformization
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

/-!
# Addition for the project's actual Weierstrass parametrization

The project and TauCeti curves have identical coefficients and point maps.
Transporting the upstream group law upgrades the existing bijection without
changing its underlying function or its representative conventions.

Source integration candidate. Compilation status belongs to the build receipt.
-/

noncomputable section

namespace Exp7.CM.PeriodCurve

theorem curve_eq_upstream (L : PeriodPair) :
    curve L = L.weierstrassCurve := by
  ext <;>
    simp only [curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆,
      PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
      PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve_a₄,
      PeriodPair.weierstrassCurve_a₆, neg_div]

private def pointCast {W W' : WeierstrassCurve ℂ} (h : W = W') :
    W.toAffine.Point ≃+ W'.toAffine.Point := by
  cases h
  exact AddEquiv.refl _

private theorem pointCast_some {W W' : WeierstrassCurve ℂ} (h : W = W')
    {x y : ℂ} (hp : W.toAffine.Nonsingular x y)
    (hp' : W'.toAffine.Nonsingular x y) :
    pointCast h (.some x y hp) = .some x y hp' := by
  cases h
  rfl

/-- Comparison with upstream, preserving the actual elliptic-curve group law. -/
def pointComparison (L : PeriodPair) :
    (curve L).toAffine.Point ≃+ L.weierstrassCurve.toAffine.Point :=
  pointCast (curve_eq_upstream L)

@[simp] theorem pointComparison_point (L : PeriodPair) (z : ℂ) :
    pointComparison L (point L z) = L.weierstrassPoint z := by
  by_cases hz : z ∈ L.lattice
  · rw [point_of_mem L z hz, map_zero, L.weierstrassPoint_of_mem hz]
  · rw [point_of_notMem L z hz, L.weierstrassPoint_of_notMem hz]
    exact pointCast_some (curve_eq_upstream L) _ _

theorem point_add (L : PeriodPair) (z w : ℂ) :
    point L (z + w) = point L z + point L w := by
  apply (pointComparison L).injective
  simpa only [map_add, pointComparison_point] using L.weierstrassPoint_add z w

theorem pointEquiv_add (L : PeriodPair) (x y : Torus L.lattice) :
    pointEquiv L (x + y) = pointEquiv L x + pointEquiv L y := by
  obtain ⟨z, rfl⟩ := Torus.mk_surjective L.lattice x
  obtain ⟨w, rfl⟩ := Torus.mk_surjective L.lattice y
  rw [← map_add, pointEquiv_mk, pointEquiv_mk, pointEquiv_mk]
  exact point_add L z w

/-- The existing point equivalence, now equipped with its proved additivity. -/
def pointAddEquiv (L : PeriodPair) :
    Torus L.lattice ≃+ (curve L).toAffine.Point where
  toEquiv := pointEquiv L
  map_add' := pointEquiv_add L

@[simp] theorem pointAddEquiv_apply (L : PeriodPair) (z : Torus L.lattice) :
    pointAddEquiv L z = pointEquiv L z := rfl

end Exp7.CM.PeriodCurve
