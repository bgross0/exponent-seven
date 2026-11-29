import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.PairsJ

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices conductorTestFrom34801 conductorTest 34801 35313 12
check_slices conductorTestFrom35313 conductorTest 35313 35825 12
check_slices conductorTestFrom35825 conductorTest 35825 36337 12
check_slices conductorTestFrom36337 conductorTest 36337 36849 12
check_slices conductorTestFrom36849 conductorTest 36849 37300 12

theorem pairsK : RangeOK conductorTest 34801 37300 :=
  conductorTestFrom34801
    |>.join conductorTestFrom35313
    |>.join conductorTestFrom35825
    |>.join conductorTestFrom36337
    |>.join conductorTestFrom36849

end Exp7.PrimePairs.Checks
