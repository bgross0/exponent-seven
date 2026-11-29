import Exp7Lean.CM.Uniformization
import Exp7Lean.CM.IndexTwoInvariants
import Exp7Lean.CM.ShortTwoIsogeny

/-!
# The actual index-two period map has the short Vélu coordinates

The hypotheses describe the actual two-coset overlattice.  Away from the
target lattice, the denominator is nonzero and both coordinates of the
target period point agree with the rational two-isogeny formulas.  The
exceptional representatives are exactly the zero and nonzero kernel cosets.
-/

noncomputable section

namespace PeriodPair

open Exp7.CM.ShortTwoIsogeny

variable {L M : PeriodPair} {u z : ℂ}

/-- A representative outside the target lattice avoids the two-torsion
denominator on the source curve. -/
theorem weierstrassP_sub_ne_zero_of_two_cosets
    (hu : u ∉ L.lattice)
    (hM : ∀ w : ℂ, w ∈ M.lattice ↔ w ∈ L.lattice ∨ w + u ∈ L.lattice)
    (hz : z ∉ M.lattice) : L.weierstrassP z - L.weierstrassP u ≠ 0 := by
  have hzL : z ∉ L.lattice := fun h ↦ hz ((hM z).mpr (Or.inl h))
  have h2u := two_mul_mem_lattice_of_mem_iff hu hM
  apply sub_ne_zero.mpr
  apply L.weierstrassP_ne_of_sub_notMem hzL hu h2u
  intro hzu
  apply hz
  apply (hM z).mpr
  apply Or.inr
  convert L.lattice.add_mem hzu h2u using 1 <;> ring

private theorem weierstrassP_add_halfPeriod_shortTwo
    (hu : u ∉ L.lattice) (h2u : 2 * u ∈ L.lattice)
    (hz : z ∉ L.lattice)
    (hd : L.weierstrassP z - L.weierstrassP u ≠ 0) :
    L.weierstrassP (z + u) = L.weierstrassP u +
      (3 * L.weierstrassP u ^ 2 + (-L.g₂ / 4)) /
        (L.weierstrassP z - L.weierstrassP u) := by
  have hy : L.derivWeierstrassP u = 0 :=
    (L.derivWeierstrassP_eq_zero_iff u).mpr h2u
  have hc : (L.derivWeierstrassP z / 2) ^ 2 =
      L.weierstrassP z ^ 3 + (-L.g₂ / 4) * L.weierstrassP z + (-L.g₃ / 4) := by
    linear_combination L.derivWeierstrassP_sq z hz / 4
  have he : L.weierstrassP u ^ 3 +
      (-L.g₂ / 4) * L.weierstrassP u + (-L.g₃ / 4) = 0 := by
    linear_combination L.weierstrassP_cubic_eq_zero hu h2u / 4
  calc
    L.weierstrassP (z + u) =
        ((L.derivWeierstrassP z / 2) /
          (L.weierstrassP z - L.weierstrassP u)) ^ 2 -
          L.weierstrassP z - L.weierstrassP u := by
      rw [L.weierstrassP_add hz hu (sub_ne_zero.mp hd), hy, sub_zero]
      ring
    _ = _ := translateX (-L.g₂ / 4) (-L.g₃ / 4)
      (L.weierstrassP u) (L.weierstrassP z) (L.derivWeierstrassP z / 2) hc he hd

/-- The actual target Weierstrass x-coordinate is the short Vélu x-formula. -/
theorem weierstrassP_eq_shortTwo_mapX
    (hu : u ∉ L.lattice)
    (hM : ∀ w : ℂ, w ∈ M.lattice ↔ w ∈ L.lattice ∨ w + u ∈ L.lattice)
    (hz : z ∉ M.lattice) :
    M.weierstrassP z = mapX (-L.g₂ / 4) (L.weierstrassP u) (L.weierstrassP z) := by
  have hzL : z ∉ L.lattice := fun h ↦ hz ((hM z).mpr (Or.inl h))
  have h2u := two_mul_mem_lattice_of_mem_iff hu hM
  have hd := weierstrassP_sub_ne_zero_of_two_cosets hu hM hz
  rw [weierstrassP_eq_add_sub_of_mem_iff hu hM,
    weierstrassP_add_halfPeriod_shortTwo hu h2u hzL hd]
  simp only [mapX]
  ring

/-- The actual target y-coordinate, normalized as `℘' / 2`, is the short
Vélu y-formula. -/
theorem derivWeierstrassP_div_two_eq_shortTwo_mapY
    (hu : u ∉ L.lattice)
    (hM : ∀ w : ℂ, w ∈ M.lattice ↔ w ∈ L.lattice ∨ w + u ∈ L.lattice)
    (hz : z ∉ M.lattice) :
    M.derivWeierstrassP z / 2 =
      mapY (-L.g₂ / 4) (L.weierstrassP u) (L.weierstrassP z)
        (L.derivWeierstrassP z / 2) := by
  have hzL : z ∉ L.lattice := fun h ↦ hz ((hM z).mpr (Or.inl h))
  have h2u := two_mul_mem_lattice_of_mem_iff hu hM
  have hd := weierstrassP_sub_ne_zero_of_two_cosets hu hM hz
  have hy : L.derivWeierstrassP u = 0 :=
    (L.derivWeierstrassP_eq_zero_iff u).mpr h2u
  rw [derivWeierstrassP_eq_add_of_mem_iff hu hM,
    L.derivWeierstrassP_add hzL hu (sub_ne_zero.mp hd), hy,
    weierstrassP_add_halfPeriod_shortTwo hu h2u hzL hd]
  simp only [sub_zero, mapY]
  field_simp [hd] <;> ring

end PeriodPair

namespace Exp7.CM.PeriodCurve

open WeierstrassCurve.Affine ShortTwoIsogeny

variable {L M : PeriodPair} {u z : ℂ}

/-- Recognition of the target point in its actual curve, with proof
irrelevance eliminating the choice of nonsingularity certificate. -/
theorem point_eq_some_shortTwo_of_two_cosets
    (hu : u ∉ L.lattice)
    (hM : ∀ w : ℂ, w ∈ M.lattice ↔ w ∈ L.lattice ∨ w + u ∈ L.lattice)
    (hz : z ∉ M.lattice)
    (h : (curve M).toAffine.Nonsingular
      (mapX (-L.g₂ / 4) (L.weierstrassP u) (L.weierstrassP z))
      (mapY (-L.g₂ / 4) (L.weierstrassP u) (L.weierstrassP z)
        (L.derivWeierstrassP z / 2))) :
    point M z = .some
      (mapX (-L.g₂ / 4) (L.weierstrassP u) (L.weierstrassP z))
      (mapY (-L.g₂ / 4) (L.weierstrassP u) (L.weierstrassP z)
        (L.derivWeierstrassP z / 2)) h := by
  rw [point_of_notMem M z hz]
  simp only [Point.mk, Point.some.injEq]
  exact ⟨PeriodPair.weierstrassP_eq_shortTwo_mapX hu hM hz,
    PeriodPair.derivWeierstrassP_div_two_eq_shortTwo_mapY hu hM hz⟩

/-- Representatives in the target lattice lie in one of the two actual
source-kernel cosets. -/
theorem point_eq_zero_or_kernel_of_two_cosets
    (hu : u ∉ L.lattice)
    (hM : ∀ w : ℂ, w ∈ M.lattice ↔ w ∈ L.lattice ∨ w + u ∈ L.lattice)
    (hz : z ∈ M.lattice) : point L z = 0 ∨ point L z = point L u := by
  rcases (hM z).mp hz with h | h
  · exact Or.inl (point_of_mem L z h)
  · apply Or.inr
    apply (point_eq_point_iff L z u).mpr
    have h2u := PeriodPair.two_mul_mem_lattice_of_mem_iff hu hM
    convert L.lattice.sub_mem h h2u using 1 <;> ring

/-- To identify a proposed point map with the actual period quotient, it
suffices to check the regular representatives and the two kernel points. -/
theorem pointMap_eq_of_two_cosets
    (hu : u ∉ L.lattice)
    (hM : ∀ w : ℂ, w ∈ M.lattice ↔ w ∈ L.lattice ∨ w + u ∈ L.lattice)
    {φ g : (curve L).toAffine.Point → (curve M).toAffine.Point}
    (hg : ∀ w : ℂ, g (point L w) = point M w)
    (hzero : φ 0 = 0) (hkernel : φ (point L u) = 0)
    (hregular : ∀ w : ℂ, w ∉ M.lattice → φ (point L w) = point M w) :
    φ = g := by
  funext P
  obtain ⟨w, rfl⟩ := point_surjective L P
  rw [hg]
  by_cases hw : w ∈ M.lattice
  · rw [point_of_mem M w hw]
    rcases point_eq_zero_or_kernel_of_two_cosets hu hM hw with h | h
    · simpa only [h] using hzero
    · simpa only [h] using hkernel
  · exact hregular w hw

end Exp7.CM.PeriodCurve
