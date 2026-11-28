import Exp7Lean.Frontier.FinitePrimeSum

/-! Exact fixed-point lower endpoints for prime bases in [875000, 1000000), at X = 1000000. -/

namespace Exp7.Frontier

set_option Elab.async false
set_option maxRecDepth 50000

private theorem block875000 : primeChunk 1000000 875000 5000 = 789532061740388887 := by
  decide +kernel

private theorem block880000 : primeChunk 1000000 880000 5000 = 667947185972187861 := by
  decide +kernel

private theorem block885000 : primeChunk 1000000 885000 5000 = 589083997127314793 := by
  decide +kernel

private theorem block890000 : primeChunk 1000000 890000 5000 = 499717834436457814 := by
  decide +kernel

private theorem block895000 : primeChunk 1000000 895000 5000 = 421587975930808689 := by
  decide +kernel

private theorem block900000 : primeChunk 1000000 900000 5000 = 362970506757264135 := by
  decide +kernel

private theorem block905000 : primeChunk 1000000 905000 5000 = 331669689539116888 := by
  decide +kernel

private theorem block910000 : primeChunk 1000000 910000 5000 = 242971916237955397 := by
  decide +kernel

private theorem block915000 : primeChunk 1000000 915000 5000 = 216769677101954877 := by
  decide +kernel

private theorem block920000 : primeChunk 1000000 920000 5000 = 180527150715125922 := by
  decide +kernel

private theorem block925000 : primeChunk 1000000 925000 5000 = 144361664064956277 := by
  decide +kernel

private theorem block930000 : primeChunk 1000000 930000 5000 = 113521969484973980 := by
  decide +kernel

private theorem block935000 : primeChunk 1000000 935000 5000 = 86312573580661015 := by
  decide +kernel

private theorem block940000 : primeChunk 1000000 940000 5000 = 71209394600834571 := by
  decide +kernel

private theorem block945000 : primeChunk 1000000 945000 5000 = 49421367555394970 := by
  decide +kernel

private theorem block950000 : primeChunk 1000000 950000 5000 = 38150728909843568 := by
  decide +kernel

private theorem block955000 : primeChunk 1000000 955000 5000 = 26003605113198897 := by
  decide +kernel

private theorem block960000 : primeChunk 1000000 960000 5000 = 19049654795524355 := by
  decide +kernel

private theorem block965000 : primeChunk 1000000 965000 5000 = 11688338480862835 := by
  decide +kernel

private theorem block970000 : primeChunk 1000000 970000 5000 = 7417421664892458 := by
  decide +kernel

private theorem block975000 : primeChunk 1000000 975000 5000 = 3670516167509678 := by
  decide +kernel

private theorem block980000 : primeChunk 1000000 980000 5000 = 1776023179435842 := by
  decide +kernel

private theorem block985000 : primeChunk 1000000 985000 5000 = 668934390291565 := by
  decide +kernel

private theorem block990000 : primeChunk 1000000 990000 5000 = 152753797464480 := by
  decide +kernel

private theorem block995000 : primeChunk 1000000 995000 5000 = 9912009057635 := by
  decide +kernel

attribute [local irreducible] primeChunk

theorem primeTotal1000000Part7 : primeChunk 1000000 875000 125000 =
    4876192853353477389 :=
  primeChunk_join
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block875000
          (primeChunk_join block880000 block885000))
        (primeChunk_join
          block890000
          (primeChunk_join block895000 block900000)))
      (primeChunk_join
        (primeChunk_join
          block905000
          (primeChunk_join block910000 block915000))
        (primeChunk_join
          block920000
          (primeChunk_join block925000 block930000))))
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block935000
          (primeChunk_join block940000 block945000))
        (primeChunk_join
          block950000
          (primeChunk_join block955000 block960000)))
      (primeChunk_join
        (primeChunk_join
          block965000
          (primeChunk_join block970000 block975000))
        (primeChunk_join
          (primeChunk_join block980000 block985000)
          (primeChunk_join block990000 block995000))))

end Exp7.Frontier
