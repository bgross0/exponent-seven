import Mathlib

/-!
Small exact congruence certificates for E389 at 29.
Verification status is recorded in the source-bound CI receipt.
These congruences supply inputs for a separate Hensel-lifting and
arithmetic-normalization comparison.
-/

namespace Local29Certificate

theorem ordinaryRootMod841 :
    (139 : ZMod 841)^2 + 6*139 + 29 = 0 := by decide

theorem ordinaryRootResidue : (139 : ZMod 29) = 23 := by decide

theorem ordinaryRootInverse : (139 : ZMod 841)*720 = 1 := by decide

theorem teichmullerRootMod841 : (574 : ZMod 841)^7 = 1 := by decide

theorem teichmullerRootResidue : (574 : ZMod 29) = 23 := by decide

theorem ordinaryRootSeventh : (139 : ZMod 841)^7 = 88 := by decide

theorem residualEulerFactor : (1 : ZMod 841)-720*574 = 17*29 := by decide

theorem residualEulerQuotientNonzero : (17 : ZMod 29) ≠ 0 := by decide

end Local29Certificate
