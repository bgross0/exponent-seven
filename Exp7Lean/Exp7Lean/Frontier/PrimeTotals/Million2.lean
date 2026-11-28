import Exp7Lean.Frontier.FinitePrimeSum

/-! Exact fixed-point lower endpoints for prime bases in [250000, 375000), at X = 1000000. -/

namespace Exp7.Frontier

set_option Elab.async false
set_option maxRecDepth 50000

private theorem block250000 : primeChunk 1000000 250000 5000 = 89188451409994067054 := by
  decide +kernel

private theorem block255000 : primeChunk 1000000 255000 5000 = 88182293386647802895 := by
  decide +kernel

private theorem block260000 : primeChunk 1000000 260000 5000 = 84772067446596323010 := by
  decide +kernel

private theorem block265000 : primeChunk 1000000 265000 5000 = 86806691210958402938 := by
  decide +kernel

private theorem block270000 : primeChunk 1000000 270000 5000 = 81499763955260866287 := by
  decide +kernel

private theorem block275000 : primeChunk 1000000 275000 5000 = 79216589840067835048 := by
  decide +kernel

private theorem block280000 : primeChunk 1000000 280000 5000 = 80717084282394482017 := by
  decide +kernel

private theorem block285000 : primeChunk 1000000 285000 5000 = 73099946982745160029 := by
  decide +kernel

private theorem block290000 : primeChunk 1000000 290000 5000 = 73529925428986359342 := by
  decide +kernel

private theorem block295000 : primeChunk 1000000 295000 5000 = 69848641023788716807 := by
  decide +kernel

private theorem block300000 : primeChunk 1000000 300000 5000 = 73828022535941132886 := by
  decide +kernel

private theorem block305000 : primeChunk 1000000 305000 5000 = 68526685727088556624 := by
  decide +kernel

private theorem block310000 : primeChunk 1000000 310000 5000 = 67846001404101145268 := by
  decide +kernel

private theorem block315000 : primeChunk 1000000 315000 5000 = 69028664940582776746 := by
  decide +kernel

private theorem block320000 : primeChunk 1000000 320000 5000 = 65229209820963687114 := by
  decide +kernel

private theorem block325000 : primeChunk 1000000 325000 5000 = 63809830057944836855 := by
  decide +kernel

private theorem block330000 : primeChunk 1000000 330000 5000 = 61482689841062798449 := by
  decide +kernel

private theorem block335000 : primeChunk 1000000 335000 5000 = 59241985974391197650 := by
  decide +kernel

private theorem block340000 : primeChunk 1000000 340000 5000 = 59749393918164992951 := by
  decide +kernel

private theorem block345000 : primeChunk 1000000 345000 5000 = 58306927464731887572 := by
  decide +kernel

private theorem block350000 : primeChunk 1000000 350000 5000 = 57481008868032805911 := by
  decide +kernel

private theorem block355000 : primeChunk 1000000 355000 5000 = 53448292892128306118 := by
  decide +kernel

private theorem block360000 : primeChunk 1000000 360000 5000 = 52843871622563183916 := by
  decide +kernel

private theorem block365000 : primeChunk 1000000 365000 5000 = 51351090973170660887 := by
  decide +kernel

private theorem block370000 : primeChunk 1000000 370000 5000 = 50358915646965625954 := by
  decide +kernel

attribute [local irreducible] primeChunk

theorem primeTotal1000000Part2 : primeChunk 1000000 250000 125000 =
    1719394046655273610328 :=
  primeChunk_join
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block250000
          (primeChunk_join block255000 block260000))
        (primeChunk_join
          block265000
          (primeChunk_join block270000 block275000)))
      (primeChunk_join
        (primeChunk_join
          block280000
          (primeChunk_join block285000 block290000))
        (primeChunk_join
          block295000
          (primeChunk_join block300000 block305000))))
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block310000
          (primeChunk_join block315000 block320000))
        (primeChunk_join
          block325000
          (primeChunk_join block330000 block335000)))
      (primeChunk_join
        (primeChunk_join
          block340000
          (primeChunk_join block345000 block350000))
        (primeChunk_join
          (primeChunk_join block355000 block360000)
          (primeChunk_join block365000 block370000))))

end Exp7.Frontier
