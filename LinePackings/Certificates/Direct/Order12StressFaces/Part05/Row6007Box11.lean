module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6007 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box6007_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6007Pattern row6007Cuts (208221114021707, 208959985835573)))).map Grid.toRows)
private def box6007_11_start : Option (Grid 12) := box6007_11_startRows.map Grid.ofRows
private theorem box6007_11_start_eq : (some (angleStart row6007Pattern row6007Cuts (208221114021707, 208959985835573))) = box6007_11_start := by decide +kernel

private def box6007_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_start.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694a1849864a843874381437143326140312130321064a964a8b387a3874387a6948374a843874332612130321064a964a8a3874387a3847483a843874343712130))).map Grid.toRows)
private def box6007_11_gram0_run0 : Option (Grid 12) := box6007_11_gram0_run0Rows.map Grid.ofRows
private theorem box6007_11_gram0_run0_eq : (box6007_11_start.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694a1849864a843874381437143326140312130321064a964a8b387a3874387a6948374a843874332612130321064a964a8a3874387a3847483a843874343712130)) = box6007_11_gram0_run0 := by decide +kernel

private def box6007_11_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram0_run0.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694a1849864a843874381437143326140312130321064a964a8b387a3874387a6948374a843874332612130321064a964a8))).map Grid.toRows)
private def box6007_11_gram0_run8 : Option (Grid 12) := box6007_11_gram0_run8Rows.map Grid.ofRows
private theorem box6007_11_gram0_run8_eq : (box6007_11_gram0_run0.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694a1849864a843874381437143326140312130321064a964a8b387a3874387a6948374a843874332612130321064a964a8)) = box6007_11_gram0_run8 := by decide +kernel

private def box6007_11_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram0_run8.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694a1849864a843874381437143326140312130321064a964a8b387a3874387a694))).map Grid.toRows)
private def box6007_11_gram0_run16 : Option (Grid 12) := box6007_11_gram0_run16Rows.map Grid.ofRows
private theorem box6007_11_gram0_run16_eq : (box6007_11_gram0_run8.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694a1849864a843874381437143326140312130321064a964a8b387a3874387a694)) = box6007_11_gram0_run16 := by decide +kernel

private def box6007_11_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram0_run16.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694a1849864a84387438143714332614031))).map Grid.toRows)
private def box6007_11_gram0_run24 : Option (Grid 12) := box6007_11_gram0_run24Rows.map Grid.ofRows
private theorem box6007_11_gram0_run24_eq : (box6007_11_gram0_run16.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694a1849864a84387438143714332614031)) = box6007_11_gram0_run24 := by decide +kernel

private def box6007_11_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram0_run24.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694))).map Grid.toRows)
private def box6007_11_gram0_run32 : Option (Grid 12) := box6007_11_gram0_run32Rows.map Grid.ofRows
private theorem box6007_11_gram0_run32_eq : (box6007_11_gram0_run24.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694)) = box6007_11_gram0_run32 := by decide +kernel

private def box6007_11_gram0_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram0_run32.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a9))).map Grid.toRows)
private def box6007_11_gram0_run40 : Option (Grid 12) := box6007_11_gram0_run40Rows.map Grid.ofRows
private theorem box6007_11_gram0_run40_eq : (box6007_11_gram0_run32.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a9)) = box6007_11_gram0_run40 := by decide +kernel

private def box6007_11_gram0_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram0_run40.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387))).map Grid.toRows)
private def box6007_11_gram0_run48 : Option (Grid 12) := box6007_11_gram0_run48Rows.map Grid.ofRows
private theorem box6007_11_gram0_run48_eq : (box6007_11_gram0_run40.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387)) = box6007_11_gram0_run48 := by decide +kernel

private def box6007_11_gram0_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram0_run48.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063))).map Grid.toRows)
private def box6007_11_gram0_run56 : Option (Grid 12) := box6007_11_gram0_run56Rows.map Grid.ofRows
private theorem box6007_11_gram0_run56_eq : (box6007_11_gram0_run48.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063)) = box6007_11_gram0_run56 := by decide +kernel

private def box6007_11_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram0_run56.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8))).map Grid.toRows)
private def box6007_11_gram0_run64 : Option (Grid 12) := box6007_11_gram0_run64Rows.map Grid.ofRows
private theorem box6007_11_gram0_run64_eq : (box6007_11_gram0_run56.bind (run row6007Orientation.signs 8 0xa286a6949063829132612130321064a993a8)) = box6007_11_gram0_run64 := by decide +kernel

private def box6007_11_gram0_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram0_run64.bind (run row6007Orientation.signs 1 0xa286))).map Grid.toRows)
private def box6007_11_gram0_run72 : Option (Grid 12) := box6007_11_gram0_run72Rows.map Grid.ofRows
private theorem box6007_11_gram0_run72_eq : (box6007_11_gram0_run64.bind (run row6007Orientation.signs 1 0xa286)) = box6007_11_gram0_run72 := by decide +kernel

private theorem box6007_11_gram0_run : box6007_11_start.bind (run row6007Orientation.signs 73 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694a1849864a843874381437143326140312130321064a964a8b387a3874387a6948374a843874332612130321064a964a8a3874387a3847483a843874343712130) = box6007_11_gram0_run72 :=
  run_from_eq row6007Orientation.signs 8 65 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694a1849864a843874381437143326140312130321064a964a8b387a3874387a6948374a843874332612130321064a964a8a3874387a3847483a843874343712130 box6007_11_gram0_run0_eq (run_from_eq row6007Orientation.signs 8 57 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694a1849864a843874381437143326140312130321064a964a8b387a3874387a6948374a843874332612130321064a964a8 box6007_11_gram0_run8_eq (run_from_eq row6007Orientation.signs 8 49 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694a1849864a843874381437143326140312130321064a964a8b387a3874387a694 box6007_11_gram0_run16_eq (run_from_eq row6007Orientation.signs 8 41 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694a1849864a84387438143714332614031 box6007_11_gram0_run24_eq (run_from_eq row6007Orientation.signs 8 33 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694 box6007_11_gram0_run32_eq (run_from_eq row6007Orientation.signs 8 25 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a9 box6007_11_gram0_run40_eq (run_from_eq row6007Orientation.signs 8 17 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387 box6007_11_gram0_run48_eq (run_from_eq row6007Orientation.signs 8 9 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063 box6007_11_gram0_run56_eq (run_from_eq row6007Orientation.signs 8 1 0xa286a6949063829132612130321064a993a8 box6007_11_gram0_run64_eq (box6007_11_gram0_run72_eq)))))))))

private def box6007_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_11_gram0_run72 0 0 1 5 (66942055589168) false).map Grid.toRows)
private def box6007_11_gram0_left : Option (Grid 12) := box6007_11_gram0_leftRows.map Grid.ofRows
private theorem box6007_11_gram0_left_eq : splitChild? row6007Orientation.signs box6007_11_gram0_run72 0 0 1 5 (66942055589168) false = box6007_11_gram0_left := by decide +kernel

private def box6007_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_11_gram0_run72 0 0 1 5 (66942055589168) true).map Grid.toRows)
private def box6007_11_gram0_right : Option (Grid 12) := box6007_11_gram0_rightRows.map Grid.ofRows
private theorem box6007_11_gram0_right_eq : splitChild? row6007Orientation.signs box6007_11_gram0_run72 0 0 1 5 (66942055589168) true = box6007_11_gram0_right := by decide +kernel

private def box6007_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram0_left.bind (run row6007Orientation.signs 8 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7b3a785a3ba5353b7b3a7ba5353b7b3a7ba5353b7754351925341213032105483519232612130321053b785a3758132612130321053a785435341213032105192))).map Grid.toRows)
private def box6007_11_gram1_run0 : Option (Grid 12) := box6007_11_gram1_run0Rows.map Grid.ofRows
private theorem box6007_11_gram1_run0_eq : (box6007_11_gram0_left.bind (run row6007Orientation.signs 8 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7b3a785a3ba5353b7b3a7ba5353b7b3a7ba5353b7754351925341213032105483519232612130321053b785a3758132612130321053a785435341213032105192)) = box6007_11_gram1_run0 := by decide +kernel

private def box6007_11_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram1_run0.bind (run row6007Orientation.signs 8 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7b3a785a3ba5353b7b3a7ba5353b7b3a7ba5353b7754351925341213032105483519232612130321053b785a375813261))).map Grid.toRows)
private def box6007_11_gram1_run8 : Option (Grid 12) := box6007_11_gram1_run8Rows.map Grid.ofRows
private theorem box6007_11_gram1_run8_eq : (box6007_11_gram1_run0.bind (run row6007Orientation.signs 8 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7b3a785a3ba5353b7b3a7ba5353b7b3a7ba5353b7754351925341213032105483519232612130321053b785a375813261)) = box6007_11_gram1_run8 := by decide +kernel

private def box6007_11_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram1_run8.bind (run row6007Orientation.signs 8 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7b3a785a3ba5353b7b3a7ba5353b7b3a7ba5353b7754351925341213032105483))).map Grid.toRows)
private def box6007_11_gram1_run16 : Option (Grid 12) := box6007_11_gram1_run16Rows.map Grid.ofRows
private theorem box6007_11_gram1_run16_eq : (box6007_11_gram1_run8.bind (run row6007Orientation.signs 8 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7b3a785a3ba5353b7b3a7ba5353b7b3a7ba5353b7754351925341213032105483)) = box6007_11_gram1_run16 := by decide +kernel

private def box6007_11_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram1_run16.bind (run row6007Orientation.signs 8 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7b3a785a3ba5353b7b3a7ba5353b7b3a7))).map Grid.toRows)
private def box6007_11_gram1_run24 : Option (Grid 12) := box6007_11_gram1_run24Rows.map Grid.ofRows
private theorem box6007_11_gram1_run24_eq : (box6007_11_gram1_run16.bind (run row6007Orientation.signs 8 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7b3a785a3ba5353b7b3a7ba5353b7b3a7)) = box6007_11_gram1_run24 := by decide +kernel

private def box6007_11_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram1_run24.bind (run row6007Orientation.signs 8 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7))).map Grid.toRows)
private def box6007_11_gram1_run32 : Option (Grid 12) := box6007_11_gram1_run32Rows.map Grid.ofRows
private theorem box6007_11_gram1_run32_eq : (box6007_11_gram1_run24.bind (run row6007Orientation.signs 8 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7)) = box6007_11_gram1_run32 := by decide +kernel

private def box6007_11_gram1_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram1_run32.bind (run row6007Orientation.signs 8 0x53b7b3a791a4905485a35483ba53a1535043519253415041))).map Grid.toRows)
private def box6007_11_gram1_run40 : Option (Grid 12) := box6007_11_gram1_run40Rows.map Grid.ofRows
private theorem box6007_11_gram1_run40_eq : (box6007_11_gram1_run32.bind (run row6007Orientation.signs 8 0x53b7b3a791a4905485a35483ba53a1535043519253415041)) = box6007_11_gram1_run40 := by decide +kernel

private def box6007_11_gram1_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram1_run40.bind (run row6007Orientation.signs 4 0x53b7b3a791a49054))).map Grid.toRows)
private def box6007_11_gram1_run48 : Option (Grid 12) := box6007_11_gram1_run48Rows.map Grid.ofRows
private theorem box6007_11_gram1_run48_eq : (box6007_11_gram1_run40.bind (run row6007Orientation.signs 4 0x53b7b3a791a49054)) = box6007_11_gram1_run48 := by decide +kernel

private theorem box6007_11_gram1_run : box6007_11_gram0_left.bind (run row6007Orientation.signs 52 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7b3a785a3ba5353b7b3a7ba5353b7b3a7ba5353b7754351925341213032105483519232612130321053b785a3758132612130321053a785435341213032105192) = box6007_11_gram1_run48 :=
  run_from_eq row6007Orientation.signs 8 44 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7b3a785a3ba5353b7b3a7ba5353b7b3a7ba5353b7754351925341213032105483519232612130321053b785a3758132612130321053a785435341213032105192 box6007_11_gram1_run0_eq (run_from_eq row6007Orientation.signs 8 36 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7b3a785a3ba5353b7b3a7ba5353b7b3a7ba5353b7754351925341213032105483519232612130321053b785a375813261 box6007_11_gram1_run8_eq (run_from_eq row6007Orientation.signs 8 28 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7b3a785a3ba5353b7b3a7ba5353b7b3a7ba5353b7754351925341213032105483 box6007_11_gram1_run16_eq (run_from_eq row6007Orientation.signs 8 20 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7b3a785a3ba5353b7b3a7ba5353b7b3a7 box6007_11_gram1_run24_eq (run_from_eq row6007Orientation.signs 8 12 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7 box6007_11_gram1_run32_eq (run_from_eq row6007Orientation.signs 8 4 0x53b7b3a791a4905485a35483ba53a1535043519253415041 box6007_11_gram1_run40_eq (box6007_11_gram1_run48_eq))))))

private def box6007_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_11_gram1_run48 0 0 0 5 (147582346239491) false).map Grid.toRows)
private def box6007_11_gram1_left : Option (Grid 12) := box6007_11_gram1_leftRows.map Grid.ofRows
private theorem box6007_11_gram1_left_eq : splitChild? row6007Orientation.signs box6007_11_gram1_run48 0 0 0 5 (147582346239491) false = box6007_11_gram1_left := by decide +kernel

private def box6007_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_11_gram1_run48 0 0 0 5 (147582346239491) true).map Grid.toRows)
private def box6007_11_gram1_right : Option (Grid 12) := box6007_11_gram1_rightRows.map Grid.ofRows
private theorem box6007_11_gram1_right_eq : splitChild? row6007Orientation.signs box6007_11_gram1_run48 0 0 0 5 (147582346239491) true = box6007_11_gram1_right := by decide +kernel

private def box6007_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram1_left.bind (run row6007Orientation.signs 8 0x53415430513053b7b3a7ba5350435092534153b7b3a790545483ba53519250925341))).map Grid.toRows)
private def box6007_11_gram2_run0 : Option (Grid 12) := box6007_11_gram2_run0Rows.map Grid.ofRows
private theorem box6007_11_gram2_run0_eq : (box6007_11_gram1_left.bind (run row6007Orientation.signs 8 0x53415430513053b7b3a7ba5350435092534153b7b3a790545483ba53519250925341)) = box6007_11_gram2_run0 := by decide +kernel

private def box6007_11_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram2_run0.bind (run row6007Orientation.signs 8 0x53415430513053b7b3a7ba53504350925341))).map Grid.toRows)
private def box6007_11_gram2_run8 : Option (Grid 12) := box6007_11_gram2_run8Rows.map Grid.ofRows
private theorem box6007_11_gram2_run8_eq : (box6007_11_gram2_run0.bind (run row6007Orientation.signs 8 0x53415430513053b7b3a7ba53504350925341)) = box6007_11_gram2_run8 := by decide +kernel

private def box6007_11_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram2_run8.bind (run row6007Orientation.signs 1 0x5341))).map Grid.toRows)
private def box6007_11_gram2_run16 : Option (Grid 12) := box6007_11_gram2_run16Rows.map Grid.ofRows
private theorem box6007_11_gram2_run16_eq : (box6007_11_gram2_run8.bind (run row6007Orientation.signs 1 0x5341)) = box6007_11_gram2_run16 := by decide +kernel

private theorem box6007_11_gram2_run : box6007_11_gram1_left.bind (run row6007Orientation.signs 17 0x53415430513053b7b3a7ba5350435092534153b7b3a790545483ba53519250925341) = box6007_11_gram2_run16 :=
  run_from_eq row6007Orientation.signs 8 9 0x53415430513053b7b3a7ba5350435092534153b7b3a790545483ba53519250925341 box6007_11_gram2_run0_eq (run_from_eq row6007Orientation.signs 8 1 0x53415430513053b7b3a7ba53504350925341 box6007_11_gram2_run8_eq (box6007_11_gram2_run16_eq))

def box6007_11_gram2 : Tree 12 := .close 17 0x53415430513053b7b3a7ba5350435092534153b7b3a790545483ba53519250925341
private theorem box6007_11_gram2_checked : box6007_11_gram2.checkToFrom row6007Orientation.signs (fun _ => false) box6007_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box6007_11_gram2_run (by decide +kernel)

private def box6007_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram1_right.bind (run row6007Orientation.signs 1 0x5120))).map Grid.toRows)
private def box6007_11_gram3_run0 : Option (Grid 12) := box6007_11_gram3_run0Rows.map Grid.ofRows
private theorem box6007_11_gram3_run0_eq : (box6007_11_gram1_right.bind (run row6007Orientation.signs 1 0x5120)) = box6007_11_gram3_run0 := by decide +kernel

private theorem box6007_11_gram3_run : box6007_11_gram1_right.bind (run row6007Orientation.signs 1 0x5120) = box6007_11_gram3_run0 :=
  box6007_11_gram3_run0_eq

def box6007_11_gram3 : Tree 12 := .close 1 0x5120
private theorem box6007_11_gram3_checked : box6007_11_gram3.checkToFrom row6007Orientation.signs (fun _ => false) box6007_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box6007_11_gram3_run (by decide +kernel)

def box6007_11_gram1 : Tree 12 := .split 52 0x53b7b3a791a4905485a35483ba53a153504351925341504153b7b3a791a485a35483ba53a15353b7b3a785a3ba5353b7b3a7ba5353b7b3a7ba5353b7754351925341213032105483519232612130321053b785a3758132612130321053a785435341213032105192 0 5 (147582346239491) box6007_11_gram2 box6007_11_gram3
private theorem box6007_11_gram1_checked : box6007_11_gram1.checkToFrom row6007Orientation.signs (fun _ => false) box6007_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box6007_11_gram1_run box6007_11_gram1_left_eq box6007_11_gram1_right_eq box6007_11_gram2_checked box6007_11_gram3_checked

private def box6007_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_11_gram0_right.bind (run row6007Orientation.signs 7 0x321021a5a1635192326121303210))).map Grid.toRows)
private def box6007_11_gram4_run0 : Option (Grid 12) := box6007_11_gram4_run0Rows.map Grid.ofRows
private theorem box6007_11_gram4_run0_eq : (box6007_11_gram0_right.bind (run row6007Orientation.signs 7 0x321021a5a1635192326121303210)) = box6007_11_gram4_run0 := by decide +kernel

private theorem box6007_11_gram4_run : box6007_11_gram0_right.bind (run row6007Orientation.signs 7 0x321021a5a1635192326121303210) = box6007_11_gram4_run0 :=
  box6007_11_gram4_run0_eq

def box6007_11_gram4 : Tree 12 := .close 7 0x321021a5a1635192326121303210
private theorem box6007_11_gram4_checked : box6007_11_gram4.checkToFrom row6007Orientation.signs (fun _ => false) box6007_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box6007_11_gram4_run (by decide +kernel)

def box6007_11_gram0 : Tree 12 := .split 73 0xa286a6949063829132612130321064a993a8ba87819698a493a490a4a6947183a063a843603232612130321064a964a8a387a694b374b483a84332612130321064a964a8a387a69432612130321064a9a694a1849864a843874381437143326140312130321064a964a8b387a3874387a6948374a843874332612130321064a964a8a3874387a3847483a843874343712130 1 5 (66942055589168) box6007_11_gram1 box6007_11_gram4
private theorem box6007_11_gram0_checked : box6007_11_gram0.checkToFrom row6007Orientation.signs (fun _ => false) box6007_11_start = true :=
  Tree.checkToFrom_split_eq box6007_11_gram0_run box6007_11_gram0_left_eq box6007_11_gram0_right_eq box6007_11_gram1_checked box6007_11_gram4_checked

def box6007_11 : CoherenceTree 12 := .box box6007_11_gram0

theorem box6007_11_checked : box6007_11.withAngles row6007Pattern row6007Orientation.signs row6007Cuts
    (fun _ _ => false) (208221114021707, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6007Pattern) (s := row6007Orientation.signs) (cuts := row6007Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208959985835573)) (t := box6007_11_gram0)
    box6007_11_start_eq box6007_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
