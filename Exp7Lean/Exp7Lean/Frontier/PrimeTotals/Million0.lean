import Exp7Lean.Frontier.FinitePrimeSum

/-! Exact fixed-point lower endpoints for prime bases in [0, 125000), at X = 1000000. -/

namespace Exp7.Frontier

set_option Elab.async false
set_option maxRecDepth 50000

private theorem block0 : primeChunk 1000000 0 5000 = 4178124423539990192791 := by
  decide +kernel

private theorem block5000 : primeChunk 1000000 5000 5000 = 2065378719056500710551 := by
  decide +kernel

private theorem block10000 : primeChunk 1000000 10000 5000 = 1397933594747089091012 := by
  decide +kernel

private theorem block15000 : primeChunk 1000000 15000 5000 = 1087750640344485649414 := by
  decide +kernel

private theorem block20000 : primeChunk 1000000 20000 5000 = 904781742214470968705 := by
  decide +kernel

private theorem block25000 : primeChunk 1000000 25000 5000 = 761433355432533887129 := by
  decide +kernel

private theorem block30000 : primeChunk 1000000 30000 5000 = 682307485423734732443 := by
  decide +kernel

private theorem block35000 : primeChunk 1000000 35000 5000 = 595517734232024729622 := by
  decide +kernel

private theorem block40000 : primeChunk 1000000 40000 5000 = 544580449522759328166 := by
  decide +kernel

private theorem block45000 : primeChunk 1000000 45000 5000 = 486035199328684468056 := by
  decide +kernel

private theorem block50000 : primeChunk 1000000 50000 5000 = 449942013634846158388 := by
  decide +kernel

private theorem block55000 : primeChunk 1000000 55000 5000 = 428711587277613827568 := by
  decide +kernel

private theorem block60000 : primeChunk 1000000 60000 5000 = 374942503245776027536 := by
  decide +kernel

private theorem block65000 : primeChunk 1000000 65000 5000 = 357791290457173316557 := by
  decide +kernel

private theorem block70000 : primeChunk 1000000 70000 5000 = 349808239777313384018 := by
  decide +kernel

private theorem block75000 : primeChunk 1000000 75000 5000 = 320888383722142279071 := by
  decide +kernel

private theorem block80000 : primeChunk 1000000 80000 5000 = 302044464451114238190 := by
  decide +kernel

private theorem block85000 : primeChunk 1000000 85000 5000 = 284698788640898397128 := by
  decide +kernel

private theorem block90000 : primeChunk 1000000 90000 5000 = 276556844485464598460 := by
  decide +kernel

private theorem block95000 : primeChunk 1000000 95000 5000 = 258917240477482165669 := by
  decide +kernel

private theorem block100000 : primeChunk 1000000 100000 5000 = 246047137873074957799 := by
  decide +kernel

private theorem block105000 : primeChunk 1000000 105000 5000 = 234194892542799816252 := by
  decide +kernel

private theorem block110000 : primeChunk 1000000 110000 5000 = 219125472014046186166 := by
  decide +kernel

private theorem block115000 : primeChunk 1000000 115000 5000 = 216716861902602007808 := by
  decide +kernel

private theorem block120000 : primeChunk 1000000 120000 5000 = 210033369052976597902 := by
  decide +kernel

attribute [local irreducible] primeChunk

theorem primeTotal1000000Part0 : primeChunk 1000000 0 125000 =
    17234262433397597716401 :=
  primeChunk_join
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block0
          (primeChunk_join block5000 block10000))
        (primeChunk_join
          block15000
          (primeChunk_join block20000 block25000)))
      (primeChunk_join
        (primeChunk_join
          block30000
          (primeChunk_join block35000 block40000))
        (primeChunk_join
          block45000
          (primeChunk_join block50000 block55000))))
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block60000
          (primeChunk_join block65000 block70000))
        (primeChunk_join
          block75000
          (primeChunk_join block80000 block85000)))
      (primeChunk_join
        (primeChunk_join
          block90000
          (primeChunk_join block95000 block100000))
        (primeChunk_join
          (primeChunk_join block105000 block110000)
          (primeChunk_join block115000 block120000))))

end Exp7.Frontier
