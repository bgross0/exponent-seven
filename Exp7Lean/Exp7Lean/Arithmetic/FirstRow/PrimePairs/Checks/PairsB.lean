import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.PairsA

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices conductorTestFrom23001 conductorTest 23001 23081 2
check_slices conductorTestFrom23081 conductorTest 23081 23161 2
check_slices conductorTestFrom23161 conductorTest 23161 23241 2
check_slices conductorTestFrom23241 conductorTest 23241 23321 2
check_slices conductorTestFrom23321 conductorTest 23321 23401 2

theorem pairsB : RangeOK conductorTest 23001 23401 :=
  conductorTestFrom23001
    |>.join conductorTestFrom23081
    |>.join conductorTestFrom23161
    |>.join conductorTestFrom23241
    |>.join conductorTestFrom23321

end Exp7.PrimePairs.Checks
