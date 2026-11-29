import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.BankF

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices primeTestFrom22528 primeTest 22528 23040 4
check_slices primeTestFrom23040 primeTest 23040 23552 4
check_slices primeTestFrom23552 primeTest 23552 24064 4
check_slices primeTestFrom24064 primeTest 24064 24576 4

theorem bankG : RangeOK primeTest 22528 24576 :=
  primeTestFrom22528
    |>.join primeTestFrom23040
    |>.join primeTestFrom23552
    |>.join primeTestFrom24064

end Exp7.PrimePairs.Checks
