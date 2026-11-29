import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Tables

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

def primeTest (i : ℕ) : Bool :=
  primeStep (value Data.bank) (packedRead Data.witnesses 512 i) i

check_slices primeTestFrom0 primeTest 0 512 8
check_slices primeTestFrom512 primeTest 512 1024 8
check_slices primeTestFrom1024 primeTest 1024 1536 8
check_slices primeTestFrom1536 primeTest 1536 2048 8
check_slices primeTestFrom2048 primeTest 2048 2560 8
check_slices primeTestFrom2560 primeTest 2560 3072 8
check_slices primeTestFrom3072 primeTest 3072 3584 8
check_slices primeTestFrom3584 primeTest 3584 4096 8

theorem bankA : RangeOK primeTest 0 4096 :=
  primeTestFrom0
    |>.join primeTestFrom512
    |>.join primeTestFrom1024
    |>.join primeTestFrom1536
    |>.join primeTestFrom2048
    |>.join primeTestFrom2560
    |>.join primeTestFrom3072
    |>.join primeTestFrom3584

end Exp7.PrimePairs.Checks
