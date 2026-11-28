import Exp7Lean.Frontier.FinitePrimeSum

/-! Exact fixed-point lower endpoints for prime bases in [0, 100000), at X = 100000. -/

namespace Exp7.Frontier

set_option Elab.async false
set_option maxRecDepth 50000

private theorem block0 : primeChunk 100000 0 5000 = 3961953391161801775701 := by
  decide +kernel

private theorem block5000 : primeChunk 100000 5000 5000 = 1299496595903343938358 := by
  decide +kernel

private theorem block10000 : primeChunk 100000 10000 5000 = 779114817552633376323 := by
  decide +kernel

private theorem block15000 : primeChunk 100000 15000 5000 = 545339304640244361636 := by
  decide +kernel

private theorem block20000 : primeChunk 100000 20000 5000 = 409711786288756194922 := by
  decide +kernel

private theorem block25000 : primeChunk 100000 25000 5000 = 311519881660057476052 := by
  decide +kernel

private theorem block30000 : primeChunk 100000 30000 5000 = 251465220475275529299 := by
  decide +kernel

private theorem block35000 : primeChunk 100000 35000 5000 = 196884469762547135659 := by
  decide +kernel

private theorem block40000 : primeChunk 100000 40000 5000 = 160384101937656450289 := by
  decide +kernel

private theorem block45000 : primeChunk 100000 45000 5000 = 126130614514415147723 := by
  decide +kernel

private theorem block50000 : primeChunk 100000 50000 5000 = 101850681792670494802 := by
  decide +kernel

private theorem block55000 : primeChunk 100000 55000 5000 = 83091998257403324675 := by
  decide +kernel

private theorem block60000 : primeChunk 100000 60000 5000 = 60720527927186551582 := by
  decide +kernel

private theorem block65000 : primeChunk 100000 65000 5000 = 46896315665685391128 := by
  decide +kernel

private theorem block70000 : primeChunk 100000 70000 5000 = 35016610270081120864 := by
  decide +kernel

private theorem block75000 : primeChunk 100000 75000 5000 = 22275320501250565588 := by
  decide +kernel

private theorem block80000 : primeChunk 100000 80000 5000 = 12149933393688827348 := by
  decide +kernel

private theorem block85000 : primeChunk 100000 85000 5000 = 4590083930303807238 := by
  decide +kernel

private theorem block90000 : primeChunk 100000 90000 5000 = 1000125439561238818 := by
  decide +kernel

private theorem block95000 : primeChunk 100000 95000 5000 = 61832781705797486 := by
  decide +kernel

attribute [local irreducible] primeChunk

theorem primeTotal100000 : primeChunk 100000 0 100000 =
    8409653613856268505491 :=
  primeChunk_join
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join block0 block5000)
        (primeChunk_join
          block10000
          (primeChunk_join block15000 block20000)))
      (primeChunk_join
        (primeChunk_join block25000 block30000)
        (primeChunk_join
          block35000
          (primeChunk_join block40000 block45000))))
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join block50000 block55000)
        (primeChunk_join
          block60000
          (primeChunk_join block65000 block70000)))
      (primeChunk_join
        (primeChunk_join block75000 block80000)
        (primeChunk_join
          block85000
          (primeChunk_join block90000 block95000))))

end Exp7.Frontier
