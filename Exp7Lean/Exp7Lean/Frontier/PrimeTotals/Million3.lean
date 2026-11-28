import Exp7Lean.Frontier.FinitePrimeSum

/-! Exact fixed-point lower endpoints for prime bases in [375000, 500000), at X = 1000000. -/

namespace Exp7.Frontier

set_option Elab.async false
set_option maxRecDepth 50000

private theorem block375000 : primeChunk 1000000 375000 5000 = 51111661612183142235 := by
  decide +kernel

private theorem block380000 : primeChunk 1000000 380000 5000 = 48120326223901745065 := by
  decide +kernel

private theorem block385000 : primeChunk 1000000 385000 5000 = 47728477431710952483 := by
  decide +kernel

private theorem block390000 : primeChunk 1000000 390000 5000 = 49385179856760066580 := by
  decide +kernel

private theorem block395000 : primeChunk 1000000 395000 5000 = 45605533740212184214 := by
  decide +kernel

private theorem block400000 : primeChunk 1000000 400000 5000 = 41984110455447733148 := by
  decide +kernel

private theorem block405000 : primeChunk 1000000 405000 5000 = 44495107712450744259 := by
  decide +kernel

private theorem block410000 : primeChunk 1000000 410000 5000 = 43001503735195162001 := by
  decide +kernel

private theorem block415000 : primeChunk 1000000 415000 5000 = 42311733599585327315 := by
  decide +kernel

private theorem block420000 : primeChunk 1000000 420000 5000 = 41415640408507154749 := by
  decide +kernel

private theorem block425000 : primeChunk 1000000 425000 5000 = 39906271067374137011 := by
  decide +kernel

private theorem block430000 : primeChunk 1000000 430000 5000 = 41209813273559415039 := by
  decide +kernel

private theorem block435000 : primeChunk 1000000 435000 5000 = 37451523912593010930 := by
  decide +kernel

private theorem block440000 : primeChunk 1000000 440000 5000 = 39676692638731277667 := by
  decide +kernel

private theorem block445000 : primeChunk 1000000 445000 5000 = 34335255311248952008 := by
  decide +kernel

private theorem block450000 : primeChunk 1000000 450000 5000 = 35313553433374196546 := by
  decide +kernel

private theorem block455000 : primeChunk 1000000 455000 5000 = 34373065081397518994 := by
  decide +kernel

private theorem block460000 : primeChunk 1000000 460000 5000 = 34243268551506718494 := by
  decide +kernel

private theorem block465000 : primeChunk 1000000 465000 5000 = 33604091066777389217 := by
  decide +kernel

private theorem block470000 : primeChunk 1000000 470000 5000 = 34004741877094963806 := by
  decide +kernel

private theorem block475000 : primeChunk 1000000 475000 5000 = 32431659210274251624 := by
  decide +kernel

private theorem block480000 : primeChunk 1000000 480000 5000 = 30996752350933727468 := by
  decide +kernel

private theorem block485000 : primeChunk 1000000 485000 5000 = 30863478020618002523 := by
  decide +kernel

private theorem block490000 : primeChunk 1000000 490000 5000 = 30118769787295866207 := by
  decide +kernel

private theorem block495000 : primeChunk 1000000 495000 5000 = 29924376483152414993 := by
  decide +kernel

attribute [local irreducible] primeChunk

theorem primeTotal1000000Part3 : primeChunk 1000000 375000 125000 =
    973612586841886054576 :=
  primeChunk_join
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block375000
          (primeChunk_join block380000 block385000))
        (primeChunk_join
          block390000
          (primeChunk_join block395000 block400000)))
      (primeChunk_join
        (primeChunk_join
          block405000
          (primeChunk_join block410000 block415000))
        (primeChunk_join
          block420000
          (primeChunk_join block425000 block430000))))
    (primeChunk_join
      (primeChunk_join
        (primeChunk_join
          block435000
          (primeChunk_join block440000 block445000))
        (primeChunk_join
          block450000
          (primeChunk_join block455000 block460000)))
      (primeChunk_join
        (primeChunk_join
          block465000
          (primeChunk_join block470000 block475000))
        (primeChunk_join
          (primeChunk_join block480000 block485000)
          (primeChunk_join block490000 block495000))))

end Exp7.Frontier
