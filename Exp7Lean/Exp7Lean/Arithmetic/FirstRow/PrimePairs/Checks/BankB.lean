import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.BankA

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices primeTestFrom4096 primeTest 4096 4608 8
check_slices primeTestFrom4608 primeTest 4608 5120 8
check_slices primeTestFrom5120 primeTest 5120 5632 8
check_slices primeTestFrom5632 primeTest 5632 6144 8
check_slices primeTestFrom6144 primeTest 6144 6656 8
check_slices primeTestFrom6656 primeTest 6656 7168 8
check_slices primeTestFrom7168 primeTest 7168 7680 8
check_slices primeTestFrom7680 primeTest 7680 8192 8

theorem bankB : RangeOK primeTest 4096 8192 :=
  primeTestFrom4096
    |>.join primeTestFrom4608
    |>.join primeTestFrom5120
    |>.join primeTestFrom5632
    |>.join primeTestFrom6144
    |>.join primeTestFrom6656
    |>.join primeTestFrom7168
    |>.join primeTestFrom7680

end Exp7.PrimePairs.Checks
