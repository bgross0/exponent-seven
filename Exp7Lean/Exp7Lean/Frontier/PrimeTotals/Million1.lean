import Exp7Lean.Frontier.FinitePrimeSum

/-! Exact fixed-point lower endpoints for prime bases in [125000, 250000), at X = 1000000. -/

namespace Exp7.Frontier

set_option Elab.async false
set_option maxRecDepth 50000

private theorem block125000 : primeChunk 1000000 125000 5000 = 198589517553673404311 := by
  decide +kernel

private theorem block130000 : primeChunk 1000000 130000 5000 = 187975694587553755241 := by
  decide +kernel

private theorem block135000 : primeChunk 1000000 135000 5000 = 188874168412250056584 := by
  decide +kernel

private theorem block140000 : primeChunk 1000000 140000 5000 = 173241933154730940355 := by
  decide +kernel

private theorem block145000 : primeChunk 1000000 145000 5000 = 173134545113638582875 := by
  decide +kernel

private theorem block150000 : primeChunk 1000000 150000 5000 = 166818917023685566004 := by
  decide +kernel

private theorem block155000 : primeChunk 1000000 155000 5000 = 156564686868996730918 := by
  decide +kernel

private theorem block160000 : primeChunk 1000000 160000 5000 = 151367574352934332842 := by
  decide +kernel

private theorem block165000 : primeChunk 1000000 165000 5000 = 144587370599370980577 := by
  decide +kernel

private theorem block170000 : primeChunk 1000000 170000 5000 = 145513471597692002545 := by
  decide +kernel

private theorem block175000 : primeChunk 1000000 175000 5000 = 143512130827482157666 := by
  decide +kernel

private theorem block180000 : primeChunk 1000000 180000 5000 = 131886232594243410903 := by
  decide +kernel

private theorem block185000 : primeChunk 1000000 185000 5000 = 135194265496581865493 := by
  decide +kernel

private theorem block190000 : primeChunk 1000000 190000 5000 = 124602384138815743901 := by
  decide +kernel

private theorem block195000 : primeChunk 1000000 195000 5000 = 123602607857279484992 := by
  decide +kernel

private theorem block200000 : primeChunk 1000000 200000 5000 = 116160507279536093101 := by
  decide +kernel

private theorem block205000 : primeChunk 1000000 205000 5000 = 121299738544580155295 := by
  decide +kernel

private theorem block210000 : primeChunk 1000000 210000 5000 = 112575016644558844374 := by
  decide +kernel

private theorem block215000 : primeChunk 1000000 215000 5000 = 109302761081289666865 := by
  decide +kernel

private theorem block220000 : primeChunk 1000000 220000 5000 = 105760078282887677650 := by
  decide +kernel

private theorem block225000 : primeChunk 1000000 225000 5000 = 106901353508609720749 := by
  decide +kernel

private theorem block230000 : primeChunk 1000000 230000 5000 = 98995958016156499827 := by
  decide +kernel

private theorem block235000 : primeChunk 1000000 235000 5000 = 94558148914137324955 := by
  decide +kernel

private theorem block240000 : primeChunk 1000000 240000 5000 = 97963173632452612979 := by
  decide +kernel

private theorem block245000 : primeChunk 1000000 245000 5000 = 95336389446123914866 := by
  decide +kernel

attribute [local irreducible] primeChunk

theorem primeTotal1000000Part1 : primeChunk 1000000 125000 125000 =
    3404318625529261525868 :=
  primeChunk_join
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block125000
          (primeChunk_join block130000 block135000))
        (primeChunk_join
          block140000
          (primeChunk_join block145000 block150000)))
      (primeChunk_join
        (primeChunk_join
          block155000
          (primeChunk_join block160000 block165000))
        (primeChunk_join
          block170000
          (primeChunk_join block175000 block180000))))
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block185000
          (primeChunk_join block190000 block195000))
        (primeChunk_join
          block200000
          (primeChunk_join block205000 block210000)))
      (primeChunk_join
        (primeChunk_join
          block215000
          (primeChunk_join block220000 block225000))
        (primeChunk_join
          (primeChunk_join block230000 block235000)
          (primeChunk_join block240000 block245000))))

end Exp7.Frontier
