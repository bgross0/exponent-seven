import Exp7Lean.Frontier.FinitePrimeSum

/-! Exact fixed-point lower endpoints for prime bases in [500000, 625000), at X = 1000000. -/

namespace Exp7.Frontier

set_option Elab.async false
set_option maxRecDepth 50000

private theorem block500000 : primeChunk 1000000 500000 5000 = 27986976528906442647 := by
  decide +kernel

private theorem block505000 : primeChunk 1000000 505000 5000 = 28032766640718641206 := by
  decide +kernel

private theorem block510000 : primeChunk 1000000 510000 5000 = 27475229758737021160 := by
  decide +kernel

private theorem block515000 : primeChunk 1000000 515000 5000 = 27280073787567825550 := by
  decide +kernel

private theorem block520000 : primeChunk 1000000 520000 5000 = 26192073777516863416 := by
  decide +kernel

private theorem block525000 : primeChunk 1000000 525000 5000 = 25738693815411110682 := by
  decide +kernel

private theorem block530000 : primeChunk 1000000 530000 5000 = 24496139761864989829 := by
  decide +kernel

private theorem block535000 : primeChunk 1000000 535000 5000 = 24000262525992936945 := by
  decide +kernel

private theorem block540000 : primeChunk 1000000 540000 5000 = 23633596672527855906 := by
  decide +kernel

private theorem block545000 : primeChunk 1000000 545000 5000 = 22833171119529877802 := by
  decide +kernel

private theorem block550000 : primeChunk 1000000 550000 5000 = 22842737823627044028 := by
  decide +kernel

private theorem block555000 : primeChunk 1000000 555000 5000 = 21483216461855840503 := by
  decide +kernel

private theorem block560000 : primeChunk 1000000 560000 5000 = 21325288942350731192 := by
  decide +kernel

private theorem block565000 : primeChunk 1000000 565000 5000 = 20754110275610307086 := by
  decide +kernel

private theorem block570000 : primeChunk 1000000 570000 5000 = 20859460607739710945 := by
  decide +kernel

private theorem block575000 : primeChunk 1000000 575000 5000 = 20398026091409033109 := by
  decide +kernel

private theorem block580000 : primeChunk 1000000 580000 5000 = 19379323019120066352 := by
  decide +kernel

private theorem block585000 : primeChunk 1000000 585000 5000 = 19562177589136232939 := by
  decide +kernel

private theorem block590000 : primeChunk 1000000 590000 5000 = 18322841828450367277 := by
  decide +kernel

private theorem block595000 : primeChunk 1000000 595000 5000 = 17915428340646848870 := by
  decide +kernel

private theorem block600000 : primeChunk 1000000 600000 5000 = 17780198234003913497 := by
  decide +kernel

private theorem block605000 : primeChunk 1000000 605000 5000 = 17362503412310436963 := by
  decide +kernel

private theorem block610000 : primeChunk 1000000 610000 5000 = 16378826587787594245 := by
  decide +kernel

private theorem block615000 : primeChunk 1000000 615000 5000 = 16426909556928455568 := by
  decide +kernel

private theorem block620000 : primeChunk 1000000 620000 5000 = 15686640757136532090 := by
  decide +kernel

attribute [local irreducible] primeChunk

theorem primeTotal1000000Part4 : primeChunk 1000000 500000 125000 =
    544146673916886679807 :=
  primeChunk_join
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block500000
          (primeChunk_join block505000 block510000))
        (primeChunk_join
          block515000
          (primeChunk_join block520000 block525000)))
      (primeChunk_join
        (primeChunk_join
          block530000
          (primeChunk_join block535000 block540000))
        (primeChunk_join
          block545000
          (primeChunk_join block550000 block555000))))
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block560000
          (primeChunk_join block565000 block570000))
        (primeChunk_join
          block575000
          (primeChunk_join block580000 block585000)))
      (primeChunk_join
        (primeChunk_join
          block590000
          (primeChunk_join block595000 block600000))
        (primeChunk_join
          (primeChunk_join block605000 block610000)
          (primeChunk_join block615000 block620000))))

end Exp7.Frontier
