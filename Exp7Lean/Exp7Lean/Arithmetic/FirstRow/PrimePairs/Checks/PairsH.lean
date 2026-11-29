import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.PairsG

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices conductorTestFrom31101 conductorTest 31101 31181 2
check_slices conductorTestFrom31181 conductorTest 31181 31261 2
check_slices conductorTestFrom31261 conductorTest 31261 31341 2
check_slices conductorTestFrom31341 conductorTest 31341 31421 2
check_slices conductorTestFrom31421 conductorTest 31421 31501 2

theorem pairsH : RangeOK conductorTest 31101 31501 :=
  conductorTestFrom31101
    |>.join conductorTestFrom31181
    |>.join conductorTestFrom31261
    |>.join conductorTestFrom31341
    |>.join conductorTestFrom31421

end Exp7.PrimePairs.Checks
