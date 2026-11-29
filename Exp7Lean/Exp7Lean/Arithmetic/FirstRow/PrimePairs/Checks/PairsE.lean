import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.PairsD

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices conductorTestFrom25801 conductorTest 25801 26313 12
check_slices conductorTestFrom26313 conductorTest 26313 26825 12
check_slices conductorTestFrom26825 conductorTest 26825 27337 12
check_slices conductorTestFrom27337 conductorTest 27337 27849 12
check_slices conductorTestFrom27849 conductorTest 27849 28101 12

theorem pairsE : RangeOK conductorTest 25801 28101 :=
  conductorTestFrom25801
    |>.join conductorTestFrom26313
    |>.join conductorTestFrom26825
    |>.join conductorTestFrom27337
    |>.join conductorTestFrom27849

end Exp7.PrimePairs.Checks
