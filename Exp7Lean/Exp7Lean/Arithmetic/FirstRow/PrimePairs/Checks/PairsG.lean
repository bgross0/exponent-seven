import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.PairsF

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices conductorTestFrom28501 conductorTest 28501 29013 12
check_slices conductorTestFrom29013 conductorTest 29013 29525 12
check_slices conductorTestFrom29525 conductorTest 29525 30037 12
check_slices conductorTestFrom30037 conductorTest 30037 30549 12
check_slices conductorTestFrom30549 conductorTest 30549 31061 12
check_slices conductorTestFrom31061 conductorTest 31061 31101 12

theorem pairsG : RangeOK conductorTest 28501 31101 :=
  conductorTestFrom28501
    |>.join conductorTestFrom29013
    |>.join conductorTestFrom29525
    |>.join conductorTestFrom30037
    |>.join conductorTestFrom30549
    |>.join conductorTestFrom31061

end Exp7.PrimePairs.Checks
