import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.PairsB

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices conductorTestFrom23401 conductorTest 23401 23913 12
check_slices conductorTestFrom23913 conductorTest 23913 24425 12
check_slices conductorTestFrom24425 conductorTest 24425 24937 12
check_slices conductorTestFrom24937 conductorTest 24937 25401 12

theorem pairsC : RangeOK conductorTest 23401 25401 :=
  conductorTestFrom23401
    |>.join conductorTestFrom23913
    |>.join conductorTestFrom24425
    |>.join conductorTestFrom24937

end Exp7.PrimePairs.Checks
