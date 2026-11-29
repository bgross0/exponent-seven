import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.PairsE

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

check_slices conductorTestFrom28101 conductorTest 28101 28181 2
check_slices conductorTestFrom28181 conductorTest 28181 28261 2
check_slices conductorTestFrom28261 conductorTest 28261 28341 2
check_slices conductorTestFrom28341 conductorTest 28341 28421 2
check_slices conductorTestFrom28421 conductorTest 28421 28501 2

theorem pairsF : RangeOK conductorTest 28101 28501 :=
  conductorTestFrom28101
    |>.join conductorTestFrom28181
    |>.join conductorTestFrom28261
    |>.join conductorTestFrom28341
    |>.join conductorTestFrom28421

end Exp7.PrimePairs.Checks
