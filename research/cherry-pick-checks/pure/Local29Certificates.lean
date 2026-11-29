import Mathlib

/-!
Small exact congruence certificates for E389 at 29.
STATUS: candidate Lean source, not compiled in this session.
These congruences were independently verified with exact integer arithmetic.
The Hensel-lifting interpretation and the arithmetic normalization comparison
are explained in the accompanying report; they are not asserted here.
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
