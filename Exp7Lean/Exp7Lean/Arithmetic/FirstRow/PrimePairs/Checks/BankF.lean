import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.BankE

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices primeTestFrom19456 primeTest 19456 19968 4
check_slices primeTestFrom19968 primeTest 19968 20480 4
check_slices primeTestFrom20480 primeTest 20480 20992 4
check_slices primeTestFrom20992 primeTest 20992 21504 4
check_slices primeTestFrom21504 primeTest 21504 22016 4
check_slices primeTestFrom22016 primeTest 22016 22528 4

theorem bankF : RangeOK primeTest 19456 22528 :=
  primeTestFrom19456
    |>.join primeTestFrom19968
    |>.join primeTestFrom20480
    |>.join primeTestFrom20992
    |>.join primeTestFrom21504
    |>.join primeTestFrom22016

end Exp7.PrimePairs.Checks
