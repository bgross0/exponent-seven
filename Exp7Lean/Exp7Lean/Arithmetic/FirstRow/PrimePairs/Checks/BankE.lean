import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.BankD

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices primeTestFrom16384 primeTest 16384 16896 4
check_slices primeTestFrom16896 primeTest 16896 17408 4
check_slices primeTestFrom17408 primeTest 17408 17920 4
check_slices primeTestFrom17920 primeTest 17920 18432 4
check_slices primeTestFrom18432 primeTest 18432 18944 4
check_slices primeTestFrom18944 primeTest 18944 19456 4

theorem bankE : RangeOK primeTest 16384 19456 :=
  primeTestFrom16384
    |>.join primeTestFrom16896
    |>.join primeTestFrom17408
    |>.join primeTestFrom17920
    |>.join primeTestFrom18432
    |>.join primeTestFrom18944

end Exp7.PrimePairs.Checks
