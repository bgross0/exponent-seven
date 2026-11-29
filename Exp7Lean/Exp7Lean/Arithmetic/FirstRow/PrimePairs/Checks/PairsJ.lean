import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.PairsI

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices conductorTestFrom34401 conductorTest 34401 34481 2
check_slices conductorTestFrom34481 conductorTest 34481 34561 2
check_slices conductorTestFrom34561 conductorTest 34561 34641 2
check_slices conductorTestFrom34641 conductorTest 34641 34721 2
check_slices conductorTestFrom34721 conductorTest 34721 34801 2

theorem pairsJ : RangeOK conductorTest 34401 34801 :=
  conductorTestFrom34401
    |>.join conductorTestFrom34481
    |>.join conductorTestFrom34561
    |>.join conductorTestFrom34641
    |>.join conductorTestFrom34721

end Exp7.PrimePairs.Checks
