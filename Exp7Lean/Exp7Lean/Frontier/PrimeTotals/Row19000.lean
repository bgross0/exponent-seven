import Exp7Lean.Frontier.FinitePrimeSum

/-! Exact fixed-point lower endpoints for prime bases in [0, 19000), at X = 19000. -/

namespace Exp7.Frontier

set_option Elab.async false
set_option maxRecDepth 50000

private theorem block0 : primeChunk 19000 0 5000 = 3140738612235819298699 := by
  decide +kernel

private theorem block5000 : primeChunk 19000 5000 5000 = 524892902955416210155 := by
  decide +kernel

private theorem block10000 : primeChunk 19000 10000 5000 = 153249171143645209824 := by
  decide +kernel

private theorem block15000 : primeChunk 19000 15000 4000 = 13645389217592570686 := by
  decide +kernel

attribute [local irreducible] primeChunk

theorem primeTotal19000 : primeChunk 19000 0 19000 =
    3832526075552473289364 :=
  primeChunk_join
    (primeChunk_join block0 block5000)
    (primeChunk_join block10000 block15000)

end Exp7.Frontier
