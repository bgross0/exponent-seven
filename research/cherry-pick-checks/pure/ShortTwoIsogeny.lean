import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

/-!
# Exact rational formulas for a short Weierstrass two-isogeny

Verification status is recorded in the source-bound CI receipt.
All statements retain the actual source equation and the kernel-root equation.
No arithmetic or analytic identification is assumed by these polynomial lemmas.
-/

noncomputable section

namespace Exp7.CM.ShortTwoIsogeny

variable {F : Type*} [Field F]

def mapX (a e x : F) : F := x + (3 * e ^ 2 + a) / (x - e)

def mapY (a e x y : F) : F :=
  y * (1 - (3 * e ^ 2 + a) / (x - e) ^ 2)

def target (a e : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, -4 * a - 15 * e ^ 2, -22 * e ^ 3 - 8 * a * e⟩

/-- Addition by the nonzero two-torsion point in the short model. -/
theorem translateX (a b e x y : F)
    (hc : y ^ 2 = x ^ 3 + a * x + b)
    (he : e ^ 3 + a * e + b = 0)
    (hd : x - e ≠ 0) :
    (y / (x - e)) ^ 2 - x - e =
      e + (3 * e ^ 2 + a) / (x - e) := by
  have hn : y ^ 2 - (x + e) * (x - e) ^ 2 =
      e * (x - e) ^ 2 + (3 * e ^ 2 + a) * (x - e) := by
    linear_combination hc + he
  calc
    (y / (x - e)) ^ 2 - x - e =
        (y ^ 2 - (x + e) * (x - e) ^ 2) / (x - e) ^ 2 := by
      field_simp [hd]
      ring
    _ = (e * (x - e) ^ 2 + (3 * e ^ 2 + a) * (x - e)) / (x - e) ^ 2 := by
      rw [hn]
    _ = e + (3 * e ^ 2 + a) / (x - e) := by
      field_simp [hd]

theorem translateY (a e x y : F) (hd : x - e ≠ 0) :
    -(y / (x - e)) * (e + (3 * e ^ 2 + a) / (x - e) - x) - y =
      -(y * (3 * e ^ 2 + a)) / (x - e) ^ 2 := by
  field_simp [hd]
  ring

/-- The exact denominator-cleared equation certificate. -/
theorem clearedEquation (a b e x y : F)
    (hc : y ^ 2 = x ^ 3 + a * x + b)
    (he : e ^ 3 + a * e + b = 0) :
    ((x-e)^2-(3*e^2+a))^2*y^2
      - (x-e)*(x*(x-e)+(3*e^2+a))^3
      - (-4*a-15*e^2)*(x*(x-e)+(3*e^2+a))*(x-e)^3
      - (-22*e^3-8*a*e)*(x-e)^4 = 0 := by
  calc
    _ = ((x-e)^2-(3*e^2+a))^2 *
        ((y^2-(x^3+a*x+b))+(e^3+a*e+b)) := by ring
    _ = 0 := by rw [hc, he]; ring

theorem rationalEquation (a b e x y : F)
    (hc : y ^ 2 = x ^ 3 + a * x + b)
    (he : e ^ 3 + a * e + b = 0)
    (hd : x - e ≠ 0) :
    mapY a e x y ^ 2 =
      mapX a e x ^ 3 + (-4 * a - 15 * e ^ 2) * mapX a e x
        + (-22 * e ^ 3 - 8 * a * e) := by
  have hm : (x - e) ^ 4 *
      (mapY a e x y ^ 2 -
        (mapX a e x ^ 3 + (-4 * a - 15 * e ^ 2) * mapX a e x +
          (-22 * e ^ 3 - 8 * a * e))) = 0 := by
    calc
      _ = ((x-e)^2-(3*e^2+a))^2*y^2
          - (x-e)*(x*(x-e)+(3*e^2+a))^3
          - (-4*a-15*e^2)*(x*(x-e)+(3*e^2+a))*(x-e)^3
          - (-22*e^3-8*a*e)*(x-e)^4 := by
        unfold mapX mapY
        field_simp [hd]
        ring
      _ = 0 := clearedEquation a b e x y hc he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero 4 hd))

theorem equation_map (a b e x y : F)
    (hc : y ^ 2 = x ^ 3 + a * x + b)
    (he : e ^ 3 + a * e + b = 0)
    (hd : x - e ≠ 0) :
    (target a e).toAffine.Equation (mapX a e x) (mapY a e x y) := by
  simpa [WeierstrassCurve.Affine.equation_iff, target] using
    rationalEquation a b e x y hc he hd

end Exp7.CM.ShortTwoIsogeny
