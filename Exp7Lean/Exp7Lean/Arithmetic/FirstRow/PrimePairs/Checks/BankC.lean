import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.BankB

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices primeTestFrom8192 primeTest 8192 8704 8
check_slices primeTestFrom8704 primeTest 8704 9216 8
check_slices primeTestFrom9216 primeTest 9216 9728 8
check_slices primeTestFrom9728 primeTest 9728 10240 8
check_slices primeTestFrom10240 primeTest 10240 10752 8
check_slices primeTestFrom10752 primeTest 10752 11264 8
check_slices primeTestFrom11264 primeTest 11264 11776 8
check_slices primeTestFrom11776 primeTest 11776 12288 8

theorem bankC : RangeOK primeTest 8192 12288 :=
  primeTestFrom8192
    |>.join primeTestFrom8704
    |>.join primeTestFrom9216
    |>.join primeTestFrom9728
    |>.join primeTestFrom10240
    |>.join primeTestFrom10752
    |>.join primeTestFrom11264
    |>.join primeTestFrom11776

end Exp7.PrimePairs.Checks
