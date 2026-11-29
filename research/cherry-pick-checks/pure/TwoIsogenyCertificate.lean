import Mathlib.Tactic

/-!
An exact polynomial certificate for the proposed norm-two isogeny adapter.

STATUS: candidate Lean source, not compiled in this session.
The polynomial identity has been independently checked by exact SymPy
arithmetic in check_cm_and_local_factors.py.

For d=x-e and B=3e^2+a, the rational map is
  X=x+B/d, Y=y*(1-B/d^2).
Its target is Y^2=X^3+(-4a-15e^2)X+(-22e^3-8ae).
The identity below is the denominator-cleared equation. The actual elliptic
curve/isogeny construction and its identification with the period target
are separate adapter obligations.
-/

namespace CMBridgeCertificate

theorem twoIsogenyPolynomialIdentity {R : Type*} [CommRing R]
    (a b e x y : R) :
    ((x-e)^2-(3*e^2+a))^2*y^2
      - (x-e)*(x*(x-e)+(3*e^2+a))^3
      - (-4*a-15*e^2)*(x*(x-e)+(3*e^2+a))*(x-e)^3
      - (-22*e^3-8*a*e)*(x-e)^4 =
    ((x-e)^2-(3*e^2+a))^2 *
      ((y^2-(x^3+a*x+b))+(e^3+a*e+b)) := by
  ring

theorem twoIsogenyEquationCleared {R : Type*} [CommRing R]
    (a b e x y : R)
    (hcurve : y^2 = x^3+a*x+b)
    (hroot : e^3+a*e+b = 0) :
    ((x-e)^2-(3*e^2+a))^2*y^2
      - (x-e)*(x*(x-e)+(3*e^2+a))^3
      - (-4*a-15*e^2)*(x*(x-e)+(3*e^2+a))*(x-e)^3
      - (-22*e^3-8*a*e)*(x-e)^4 = 0 := by
  rw [twoIsogenyPolynomialIdentity, hcurve, hroot]
  ring

theorem sourceDiscriminantFactorization {R : Type*} [CommRing R]
    (a e : R) :
    -16*(4*a^3+27*(-e^3-a*e)^2) =
      -16*(a+3*e^2)^2*(4*a+3*e^2) := by
  ring

theorem targetDiscriminantFactorization {R : Type*} [CommRing R]
    (a e : R) :
    -16*(4*(-4*a-15*e^2)^3+27*(-22*e^3-8*a*e)^2) =
      256*(a+3*e^2)*(4*a+3*e^2)^2 := by
  ring

end CMBridgeCertificate
