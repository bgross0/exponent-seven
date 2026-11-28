import Exp7Lean.Frontier.FinitePrimeSum

/-! Exact fixed-point lower endpoints for prime bases in [625000, 750000), at X = 1000000. -/

namespace Exp7.Frontier

set_option Elab.async false
set_option maxRecDepth 50000

private theorem block625000 : primeChunk 1000000 625000 5000 = 14483282384801924978 := by
  decide +kernel

private theorem block630000 : primeChunk 1000000 630000 5000 = 14956925360433940348 := by
  decide +kernel

private theorem block635000 : primeChunk 1000000 635000 5000 = 13740148193797819163 := by
  decide +kernel

private theorem block640000 : primeChunk 1000000 640000 5000 = 13942349169318535738 := by
  decide +kernel

private theorem block645000 : primeChunk 1000000 645000 5000 = 14016072647822180652 := by
  decide +kernel

private theorem block650000 : primeChunk 1000000 650000 5000 = 12967404647593698399 := by
  decide +kernel

private theorem block655000 : primeChunk 1000000 655000 5000 = 12555303366279472188 := by
  decide +kernel

private theorem block660000 : primeChunk 1000000 660000 5000 = 12679077786667861538 := by
  decide +kernel

private theorem block665000 : primeChunk 1000000 665000 5000 = 11744208292716998096 := by
  decide +kernel

private theorem block670000 : primeChunk 1000000 670000 5000 = 11783530270020419306 := by
  decide +kernel

private theorem block675000 : primeChunk 1000000 675000 5000 = 11403761031483234302 := by
  decide +kernel

private theorem block680000 : primeChunk 1000000 680000 5000 = 10807705089369378465 := by
  decide +kernel

private theorem block685000 : primeChunk 1000000 685000 5000 = 10845872151841293946 := by
  decide +kernel

private theorem block690000 : primeChunk 1000000 690000 5000 = 9984147517840601656 := by
  decide +kernel

private theorem block695000 : primeChunk 1000000 695000 5000 = 9598769641207727146 := by
  decide +kernel

private theorem block700000 : primeChunk 1000000 700000 5000 = 9813990146686268948 := by
  decide +kernel

private theorem block705000 : primeChunk 1000000 705000 5000 = 9290588178123966930 := by
  decide +kernel

private theorem block710000 : primeChunk 1000000 710000 5000 = 8646675650856183837 := by
  decide +kernel

private theorem block715000 : primeChunk 1000000 715000 5000 = 8161074473732752469 := by
  decide +kernel

private theorem block720000 : primeChunk 1000000 720000 5000 = 8522363538305075919 := by
  decide +kernel

private theorem block725000 : primeChunk 1000000 725000 5000 = 7801582635584177597 := by
  decide +kernel

private theorem block730000 : primeChunk 1000000 730000 5000 = 7362171917605554258 := by
  decide +kernel

private theorem block735000 : primeChunk 1000000 735000 5000 = 7287170733204768228 := by
  decide +kernel

private theorem block740000 : primeChunk 1000000 740000 5000 = 6381851153850565963 := by
  decide +kernel

private theorem block745000 : primeChunk 1000000 745000 5000 = 6391310342919762233 := by
  decide +kernel

attribute [local irreducible] primeChunk

theorem primeTotal1000000Part5 : primeChunk 1000000 625000 125000 =
    265167336322064162303 :=
  primeChunk_join
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block625000
          (primeChunk_join block630000 block635000))
        (primeChunk_join
          block640000
          (primeChunk_join block645000 block650000)))
      (primeChunk_join
        (primeChunk_join
          block655000
          (primeChunk_join block660000 block665000))
        (primeChunk_join
          block670000
          (primeChunk_join block675000 block680000))))
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block685000
          (primeChunk_join block690000 block695000))
        (primeChunk_join
          block700000
          (primeChunk_join block705000 block710000)))
      (primeChunk_join
        (primeChunk_join
          block715000
          (primeChunk_join block720000 block725000))
        (primeChunk_join
          (primeChunk_join block730000 block735000)
          (primeChunk_join block740000 block745000))))

end Exp7.Frontier
