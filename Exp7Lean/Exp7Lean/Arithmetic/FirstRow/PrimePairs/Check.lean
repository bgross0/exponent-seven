import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Checks.PairsK

/-! Complete coverage from the consecutive, individually restartable checks. -/

namespace Exp7.PrimePairs

theorem primeCoverage : RangeOK Checks.primeTest 0 26042 :=
  Checks.bankA
    |>.join Checks.bankB
    |>.join Checks.bankC
    |>.join Checks.bankD
    |>.join Checks.bankE
    |>.join Checks.bankF
    |>.join Checks.bankG
    |>.join Checks.bankH

theorem bank_primes (i : ℕ) (hi : i < Data.count) : (value Data.bank i).Prime :=
  prime_bank_sound (n := Data.count) (witness := packedRead Data.witnesses 512)
    (fun j hj ↦ primeCoverage j (Nat.zero_le _) hj) i hi

theorem pairCoverage : RangeOK Checks.conductorTest 19200 37300 :=
  Checks.pairsA
    |>.join Checks.pairsB
    |>.join Checks.pairsC
    |>.join Checks.pairsD
    |>.join Checks.pairsE
    |>.join Checks.pairsF
    |>.join Checks.pairsG
    |>.join Checks.pairsH
    |>.join Checks.pairsI
    |>.join Checks.pairsJ
    |>.join Checks.pairsK

end Exp7.PrimePairs
