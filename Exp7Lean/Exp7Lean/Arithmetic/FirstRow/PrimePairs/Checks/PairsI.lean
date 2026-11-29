import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.PairsH

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices conductorTestFrom31501 conductorTest 31501 32013 12
check_slices conductorTestFrom32013 conductorTest 32013 32525 12
check_slices conductorTestFrom32525 conductorTest 32525 33037 12
check_slices conductorTestFrom33037 conductorTest 33037 33549 12
check_slices conductorTestFrom33549 conductorTest 33549 34061 12
check_slices conductorTestFrom34061 conductorTest 34061 34401 12

theorem pairsI : RangeOK conductorTest 31501 34401 :=
  conductorTestFrom31501
    |>.join conductorTestFrom32013
    |>.join conductorTestFrom32525
    |>.join conductorTestFrom33037
    |>.join conductorTestFrom33549
    |>.join conductorTestFrom34061

end Exp7.PrimePairs.Checks
