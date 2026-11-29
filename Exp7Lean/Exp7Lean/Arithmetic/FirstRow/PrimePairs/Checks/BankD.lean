import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.BankC

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices primeTestFrom12288 primeTest 12288 12800 8
check_slices primeTestFrom12800 primeTest 12800 13312 8
check_slices primeTestFrom13312 primeTest 13312 13824 8
check_slices primeTestFrom13824 primeTest 13824 14336 8
check_slices primeTestFrom14336 primeTest 14336 14848 8
check_slices primeTestFrom14848 primeTest 14848 15360 8
check_slices primeTestFrom15360 primeTest 15360 15872 4
check_slices primeTestFrom15872 primeTest 15872 16384 4

theorem bankD : RangeOK primeTest 12288 16384 :=
  primeTestFrom12288
    |>.join primeTestFrom12800
    |>.join primeTestFrom13312
    |>.join primeTestFrom13824
    |>.join primeTestFrom14336
    |>.join primeTestFrom14848
    |>.join primeTestFrom15360
    |>.join primeTestFrom15872

end Exp7.PrimePairs.Checks
