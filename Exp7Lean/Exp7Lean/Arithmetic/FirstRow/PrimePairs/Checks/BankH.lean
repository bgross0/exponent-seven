import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.BankG

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices primeTestFrom24576 primeTest 24576 25088 4
check_slices primeTestFrom25088 primeTest 25088 25600 4
check_slices primeTestFrom25600 primeTest 25600 26042 4

theorem bankH : RangeOK primeTest 24576 26042 :=
  primeTestFrom24576
    |>.join primeTestFrom25088
    |>.join primeTestFrom25600

end Exp7.PrimePairs.Checks
