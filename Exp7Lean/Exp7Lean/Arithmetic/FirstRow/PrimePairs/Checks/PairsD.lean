import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.PairsC

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices conductorTestFrom25401 conductorTest 25401 25481 2
check_slices conductorTestFrom25481 conductorTest 25481 25561 2
check_slices conductorTestFrom25561 conductorTest 25561 25641 2
check_slices conductorTestFrom25641 conductorTest 25641 25721 2
check_slices conductorTestFrom25721 conductorTest 25721 25801 2

theorem pairsD : RangeOK conductorTest 25401 25801 :=
  conductorTestFrom25401
    |>.join conductorTestFrom25481
    |>.join conductorTestFrom25561
    |>.join conductorTestFrom25641
    |>.join conductorTestFrom25721

end Exp7.PrimePairs.Checks
