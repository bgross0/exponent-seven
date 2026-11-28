import Exp7Lean.Frontier.FinitePrimeSum

/-! Exact fixed-point lower endpoints for prime bases in [0, 30000), at X = 30000. -/

namespace Exp7.Frontier

set_option Elab.async false
set_option maxRecDepth 50000

private theorem block0 : primeChunk 30000 0 5000 = 3428526534014233301694 := by
  decide +kernel

private theorem block5000 : primeChunk 30000 5000 5000 = 762816715056179967853 := by
  decide +kernel

private theorem block10000 : primeChunk 30000 10000 5000 = 345487268911850569524 := by
  decide +kernel

private theorem block15000 : primeChunk 30000 15000 5000 = 165253071764848146583 := by
  decide +kernel

private theorem block20000 : primeChunk 30000 20000 5000 = 62801236664371187352 := by
  decide +kernel

private theorem block25000 : primeChunk 30000 25000 5000 = 6357073586225939209 := by
  decide +kernel

attribute [local irreducible] primeChunk

theorem primeTotal30000 : primeChunk 30000 0 30000 =
    4771241899997709112215 :=
  primeChunk_join
    (primeChunk_join
      block0
      (primeChunk_join block5000 block10000))
    (primeChunk_join
      block15000
      (primeChunk_join block20000 block25000))

end Exp7.Frontier
