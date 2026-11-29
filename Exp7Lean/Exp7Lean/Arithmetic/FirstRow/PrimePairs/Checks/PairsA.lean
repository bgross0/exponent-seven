import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.BankH

/-! Bounded reductions for one contiguous interval of the certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.PrimePairs.Checks

def conductorTest := baseCheck Data.bank Data.factors Data.count

check_slices conductorTestFrom19200 conductorTest 19200 19712 12
check_slices conductorTestFrom19712 conductorTest 19712 20224 12
check_slices conductorTestFrom20224 conductorTest 20224 20736 12
check_slices conductorTestFrom20736 conductorTest 20736 21248 12
check_slices conductorTestFrom21248 conductorTest 21248 21760 12
check_slices conductorTestFrom21760 conductorTest 21760 22272 12
check_slices conductorTestFrom22272 conductorTest 22272 22784 12
check_slices conductorTestFrom22784 conductorTest 22784 23001 12

theorem pairsA : RangeOK conductorTest 19200 23001 :=
  conductorTestFrom19200
    |>.join conductorTestFrom19712
    |>.join conductorTestFrom20224
    |>.join conductorTestFrom20736
    |>.join conductorTestFrom21248
    |>.join conductorTestFrom21760
    |>.join conductorTestFrom22272
    |>.join conductorTestFrom22784

end Exp7.PrimePairs.Checks
