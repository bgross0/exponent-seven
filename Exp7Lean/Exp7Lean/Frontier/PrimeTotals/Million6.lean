import Exp7Lean.Frontier.FinitePrimeSum

/-! Exact fixed-point lower endpoints for prime bases in [750000, 875000), at X = 1000000. -/

namespace Exp7.Frontier

set_option Elab.async false
set_option maxRecDepth 50000

private theorem block750000 : primeChunk 1000000 750000 5000 = 6398354313661855894 := by
  decide +kernel

private theorem block755000 : primeChunk 1000000 755000 5000 = 5768604856846906003 := by
  decide +kernel

private theorem block760000 : primeChunk 1000000 760000 5000 = 5730823606658590285 := by
  decide +kernel

private theorem block765000 : primeChunk 1000000 765000 5000 = 5479746661088824656 := by
  decide +kernel

private theorem block770000 : primeChunk 1000000 770000 5000 = 5061091570363587170 := by
  decide +kernel

private theorem block775000 : primeChunk 1000000 775000 5000 = 4710568727979185362 := by
  decide +kernel

private theorem block780000 : primeChunk 1000000 780000 5000 = 4501701871198505055 := by
  decide +kernel

private theorem block785000 : primeChunk 1000000 785000 5000 = 4209791097026536115 := by
  decide +kernel

private theorem block790000 : primeChunk 1000000 790000 5000 = 4022480909799358551 := by
  decide +kernel

private theorem block795000 : primeChunk 1000000 795000 5000 = 3713047628979194186 := by
  decide +kernel

private theorem block800000 : primeChunk 1000000 800000 5000 = 3443178473425394935 := by
  decide +kernel

private theorem block805000 : primeChunk 1000000 805000 5000 = 3166785169030626128 := by
  decide +kernel

private theorem block810000 : primeChunk 1000000 810000 5000 = 2976454705510114128 := by
  decide +kernel

private theorem block815000 : primeChunk 1000000 815000 5000 = 2710960947308027538 := by
  decide +kernel

private theorem block820000 : primeChunk 1000000 820000 5000 = 2608294044615963585 := by
  decide +kernel

private theorem block825000 : primeChunk 1000000 825000 5000 = 2302829204274965997 := by
  decide +kernel

private theorem block830000 : primeChunk 1000000 830000 5000 = 2144953770604075701 := by
  decide +kernel

private theorem block835000 : primeChunk 1000000 835000 5000 = 1871747436286717793 := by
  decide +kernel

private theorem block840000 : primeChunk 1000000 840000 5000 = 1749663991277296801 := by
  decide +kernel

private theorem block845000 : primeChunk 1000000 845000 5000 = 1540875108588109026 := by
  decide +kernel

private theorem block850000 : primeChunk 1000000 850000 5000 = 1382694260851808412 := by
  decide +kernel

private theorem block855000 : primeChunk 1000000 855000 5000 = 1267327568035364781 := by
  decide +kernel

private theorem block860000 : primeChunk 1000000 860000 5000 = 1149379142046060418 := by
  decide +kernel

private theorem block865000 : primeChunk 1000000 865000 5000 = 1031172048184525373 := by
  decide +kernel

private theorem block870000 : primeChunk 1000000 870000 5000 = 846702154336069482 := by
  decide +kernel

attribute [local irreducible] primeChunk

theorem primeTotal1000000Part6 : primeChunk 1000000 750000 125000 =
    79789229267977663375 :=
  primeChunk_join
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block750000
          (primeChunk_join block755000 block760000))
        (primeChunk_join
          block765000
          (primeChunk_join block770000 block775000)))
      (primeChunk_join
        (primeChunk_join
          block780000
          (primeChunk_join block785000 block790000))
        (primeChunk_join
          block795000
          (primeChunk_join block800000 block805000))))
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block810000
          (primeChunk_join block815000 block820000))
        (primeChunk_join
          block825000
          (primeChunk_join block830000 block835000)))
      (primeChunk_join
        (primeChunk_join
          block840000
          (primeChunk_join block845000 block850000))
        (primeChunk_join
          (primeChunk_join block855000 block860000)
          (primeChunk_join block865000 block870000))))

end Exp7.Frontier
