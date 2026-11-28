module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.Bounds

/-! # Gram checks for row 13172 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13172_15_gram1_run : box13172_15_gram0_left.bind (run row13172Orientation.signs 0 0x0) = box13172_15_gram0_left :=
  run_from_zero row13172Orientation.signs 0 box13172_15_gram0_left

private def box13172_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram0_left 0 0 3 4 (72936408678423) false).map Grid.toRows)
private def box13172_15_gram1_left : Option (Grid 12) := box13172_15_gram1_leftRows.map Grid.ofRows
private theorem box13172_15_gram1_left_eq : splitChild? row13172Orientation.signs box13172_15_gram0_left 0 0 3 4 (72936408678423) false = box13172_15_gram1_left := by decide +kernel

private def box13172_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram0_left 0 0 3 4 (72936408678423) true).map Grid.toRows)
private def box13172_15_gram1_right : Option (Grid 12) := box13172_15_gram1_rightRows.map Grid.ofRows
private theorem box13172_15_gram1_right_eq : splitChild? row13172Orientation.signs box13172_15_gram0_left 0 0 3 4 (72936408678423) true = box13172_15_gram1_right := by decide +kernel

private def box13172_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram1_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_15_gram2_run0 : Option (Grid 12) := box13172_15_gram2_run0Rows.map Grid.ofRows
private theorem box13172_15_gram2_run0_eq : (box13172_15_gram1_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_15_gram2_run0 := by decide +kernel

private theorem box13172_15_gram2_run : box13172_15_gram1_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_15_gram2_run0 :=
  box13172_15_gram2_run0_eq

private def box13172_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram2_run0 0 0 3 10 (-169619013292189) false).map Grid.toRows)
private def box13172_15_gram2_left : Option (Grid 12) := box13172_15_gram2_leftRows.map Grid.ofRows
private theorem box13172_15_gram2_left_eq : splitChild? row13172Orientation.signs box13172_15_gram2_run0 0 0 3 10 (-169619013292189) false = box13172_15_gram2_left := by decide +kernel

private def box13172_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram2_run0 0 0 3 10 (-169619013292189) true).map Grid.toRows)
private def box13172_15_gram2_right : Option (Grid 12) := box13172_15_gram2_rightRows.map Grid.ofRows
private theorem box13172_15_gram2_right_eq : splitChild? row13172Orientation.signs box13172_15_gram2_run0 0 0 3 10 (-169619013292189) true = box13172_15_gram2_right := by decide +kernel

private def box13172_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram2_left.bind (run row13172Orientation.signs 1 0xa031))).map Grid.toRows)
private def box13172_15_gram3_run0 : Option (Grid 12) := box13172_15_gram3_run0Rows.map Grid.ofRows
private theorem box13172_15_gram3_run0_eq : (box13172_15_gram2_left.bind (run row13172Orientation.signs 1 0xa031)) = box13172_15_gram3_run0 := by decide +kernel

private theorem box13172_15_gram3_run : box13172_15_gram2_left.bind (run row13172Orientation.signs 1 0xa031) = box13172_15_gram3_run0 :=
  box13172_15_gram3_run0_eq

def box13172_15_gram3 : Tree 12 := .close 1 0xa031
private theorem box13172_15_gram3_checked : box13172_15_gram3.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram3_run (by decide +kernel)

private def box13172_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram2_right.bind (run row13172Orientation.signs 32 0x93b8b0a8b3a793b6a8b3b783875363b8b3a7537454b3b7838753537454b386b9b3a786b3b783875363b8b3a8b3a75374b7835483a87384738753b3a8b38553745483a8738473875353a7a57454838473875353a7a5745483847387307043407163a753a770a3a073a031))).map Grid.toRows)
private def box13172_15_gram4_run0 : Option (Grid 12) := box13172_15_gram4_run0Rows.map Grid.ofRows
private theorem box13172_15_gram4_run0_eq : (box13172_15_gram2_right.bind (run row13172Orientation.signs 32 0x93b8b0a8b3a793b6a8b3b783875363b8b3a7537454b3b7838753537454b386b9b3a786b3b783875363b8b3a8b3a75374b7835483a87384738753b3a8b38553745483a8738473875353a7a57454838473875353a7a5745483847387307043407163a753a770a3a073a031)) = box13172_15_gram4_run0 := by decide +kernel

private def box13172_15_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram4_run0.bind (run row13172Orientation.signs 21 0x93b8b0a8b3a793b6a8b3b783875363b8b3a7537454b3b7838753537454b386b9b3a786b3b783875363b8))).map Grid.toRows)
private def box13172_15_gram4_run32 : Option (Grid 12) := box13172_15_gram4_run32Rows.map Grid.ofRows
private theorem box13172_15_gram4_run32_eq : (box13172_15_gram4_run0.bind (run row13172Orientation.signs 21 0x93b8b0a8b3a793b6a8b3b783875363b8b3a7537454b3b7838753537454b386b9b3a786b3b783875363b8)) = box13172_15_gram4_run32 := by decide +kernel

private theorem box13172_15_gram4_run : box13172_15_gram2_right.bind (run row13172Orientation.signs 53 0x93b8b0a8b3a793b6a8b3b783875363b8b3a7537454b3b7838753537454b386b9b3a786b3b783875363b8b3a8b3a75374b7835483a87384738753b3a8b38553745483a8738473875353a7a57454838473875353a7a5745483847387307043407163a753a770a3a073a031) = box13172_15_gram4_run32 :=
  run_from_eq row13172Orientation.signs 32 21 0x93b8b0a8b3a793b6a8b3b783875363b8b3a7537454b3b7838753537454b386b9b3a786b3b783875363b8b3a8b3a75374b7835483a87384738753b3a8b38553745483a8738473875353a7a57454838473875353a7a5745483847387307043407163a753a770a3a073a031 box13172_15_gram4_run0_eq (box13172_15_gram4_run32_eq)

private def box13172_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram4_run32 0 0 3 4 (51406390316012) false).map Grid.toRows)
private def box13172_15_gram4_left : Option (Grid 12) := box13172_15_gram4_leftRows.map Grid.ofRows
private theorem box13172_15_gram4_left_eq : splitChild? row13172Orientation.signs box13172_15_gram4_run32 0 0 3 4 (51406390316012) false = box13172_15_gram4_left := by decide +kernel

private def box13172_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram4_run32 0 0 3 4 (51406390316012) true).map Grid.toRows)
private def box13172_15_gram4_right : Option (Grid 12) := box13172_15_gram4_rightRows.map Grid.ofRows
private theorem box13172_15_gram4_right_eq : splitChild? row13172Orientation.signs box13172_15_gram4_run32 0 0 3 4 (51406390316012) true = box13172_15_gram4_right := by decide +kernel

private def box13172_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram4_left.bind (run row13172Orientation.signs 14 0x87535387537474838753845353747483548384535384537454838473))).map Grid.toRows)
private def box13172_15_gram5_run0 : Option (Grid 12) := box13172_15_gram5_run0Rows.map Grid.ofRows
private theorem box13172_15_gram5_run0_eq : (box13172_15_gram4_left.bind (run row13172Orientation.signs 14 0x87535387537474838753845353747483548384535384537454838473)) = box13172_15_gram5_run0 := by decide +kernel

private theorem box13172_15_gram5_run : box13172_15_gram4_left.bind (run row13172Orientation.signs 14 0x87535387537474838753845353747483548384535384537454838473) = box13172_15_gram5_run0 :=
  box13172_15_gram5_run0_eq

def box13172_15_gram5 : Tree 12 := .close 14 0x87535387537474838753845353747483548384535384537454838473
private theorem box13172_15_gram5_checked : box13172_15_gram5.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram5_run (by decide +kernel)

private def box13172_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram4_right.bind (run row13172Orientation.signs 3 0x904191434031))).map Grid.toRows)
private def box13172_15_gram6_run0 : Option (Grid 12) := box13172_15_gram6_run0Rows.map Grid.ofRows
private theorem box13172_15_gram6_run0_eq : (box13172_15_gram4_right.bind (run row13172Orientation.signs 3 0x904191434031)) = box13172_15_gram6_run0 := by decide +kernel

private theorem box13172_15_gram6_run : box13172_15_gram4_right.bind (run row13172Orientation.signs 3 0x904191434031) = box13172_15_gram6_run0 :=
  box13172_15_gram6_run0_eq

private def box13172_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram6_run0 0 0 3 10 (-149579091113564) false).map Grid.toRows)
private def box13172_15_gram6_left : Option (Grid 12) := box13172_15_gram6_leftRows.map Grid.ofRows
private theorem box13172_15_gram6_left_eq : splitChild? row13172Orientation.signs box13172_15_gram6_run0 0 0 3 10 (-149579091113564) false = box13172_15_gram6_left := by decide +kernel

private def box13172_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram6_run0 0 0 3 10 (-149579091113564) true).map Grid.toRows)
private def box13172_15_gram6_right : Option (Grid 12) := box13172_15_gram6_rightRows.map Grid.ofRows
private theorem box13172_15_gram6_right_eq : splitChild? row13172Orientation.signs box13172_15_gram6_run0 0 0 3 10 (-149579091113564) true = box13172_15_gram6_right := by decide +kernel

private def box13172_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram6_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_15_gram7_run0 : Option (Grid 12) := box13172_15_gram7_run0Rows.map Grid.ofRows
private theorem box13172_15_gram7_run0_eq : (box13172_15_gram6_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_15_gram7_run0 := by decide +kernel

private theorem box13172_15_gram7_run : box13172_15_gram6_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_15_gram7_run0 :=
  box13172_15_gram7_run0_eq

def box13172_15_gram7 : Tree 12 := .close 1 0xa043
private theorem box13172_15_gram7_checked : box13172_15_gram7.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram7_run (by decide +kernel)

private def box13172_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram6_right.bind (run row13172Orientation.signs 10 0x53a8a574537454b3b78393b8b3a853a8b3a7a873))).map Grid.toRows)
private def box13172_15_gram8_run0 : Option (Grid 12) := box13172_15_gram8_run0Rows.map Grid.ofRows
private theorem box13172_15_gram8_run0_eq : (box13172_15_gram6_right.bind (run row13172Orientation.signs 10 0x53a8a574537454b3b78393b8b3a853a8b3a7a873)) = box13172_15_gram8_run0 := by decide +kernel

private theorem box13172_15_gram8_run : box13172_15_gram6_right.bind (run row13172Orientation.signs 10 0x53a8a574537454b3b78393b8b3a853a8b3a7a873) = box13172_15_gram8_run0 :=
  box13172_15_gram8_run0_eq

private def box13172_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram8_run0 0 0 3 4 (62171399497217) false).map Grid.toRows)
private def box13172_15_gram8_left : Option (Grid 12) := box13172_15_gram8_leftRows.map Grid.ofRows
private theorem box13172_15_gram8_left_eq : splitChild? row13172Orientation.signs box13172_15_gram8_run0 0 0 3 4 (62171399497217) false = box13172_15_gram8_left := by decide +kernel

private def box13172_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram8_run0 0 0 3 4 (62171399497217) true).map Grid.toRows)
private def box13172_15_gram8_right : Option (Grid 12) := box13172_15_gram8_rightRows.map Grid.ofRows
private theorem box13172_15_gram8_right_eq : splitChild? row13172Orientation.signs box13172_15_gram8_run0 0 0 3 4 (62171399497217) true = box13172_15_gram8_right := by decide +kernel

private def box13172_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram8_left.bind (run row13172Orientation.signs 32 0x92a6a984a85384539243a271a521217032404230a9b832a75387a29672b542b5b875a1b4b7a49384b1745174b254b15442b374835483b18371835183a8738753845381439270a9b8b3a8b29697859285b875b7a45384a974537474835483a85387538453b943974395439043978593845384537482547483548387538453954342703270a57453745483847370434031))).map Grid.toRows)
private def box13172_15_gram9_run0 : Option (Grid 12) := box13172_15_gram9_run0Rows.map Grid.ofRows
private theorem box13172_15_gram9_run0_eq : (box13172_15_gram8_left.bind (run row13172Orientation.signs 32 0x92a6a984a85384539243a271a521217032404230a9b832a75387a29672b542b5b875a1b4b7a49384b1745174b254b15442b374835483b18371835183a8738753845381439270a9b8b3a8b29697859285b875b7a45384a974537474835483a85387538453b943974395439043978593845384537482547483548387538453954342703270a57453745483847370434031)) = box13172_15_gram9_run0 := by decide +kernel

private def box13172_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram9_run0.bind (run row13172Orientation.signs 32 0x92a6a984a85384539243a271a521217032404230a9b832a75387a29672b542b5b875a1b4b7a49384b1745174b254b15442b374835483b18371835183a8738753845381439270a9b8b3a8b29697859285))).map Grid.toRows)
private def box13172_15_gram9_run32 : Option (Grid 12) := box13172_15_gram9_run32Rows.map Grid.ofRows
private theorem box13172_15_gram9_run32_eq : (box13172_15_gram9_run0.bind (run row13172Orientation.signs 32 0x92a6a984a85384539243a271a521217032404230a9b832a75387a29672b542b5b875a1b4b7a49384b1745174b254b15442b374835483b18371835183a8738753845381439270a9b8b3a8b29697859285)) = box13172_15_gram9_run32 := by decide +kernel

private def box13172_15_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram9_run32.bind (run row13172Orientation.signs 8 0x92a6a984a85384539243a271a5212170))).map Grid.toRows)
private def box13172_15_gram9_run64 : Option (Grid 12) := box13172_15_gram9_run64Rows.map Grid.ofRows
private theorem box13172_15_gram9_run64_eq : (box13172_15_gram9_run32.bind (run row13172Orientation.signs 8 0x92a6a984a85384539243a271a5212170)) = box13172_15_gram9_run64 := by decide +kernel

private theorem box13172_15_gram9_run : box13172_15_gram8_left.bind (run row13172Orientation.signs 72 0x92a6a984a85384539243a271a521217032404230a9b832a75387a29672b542b5b875a1b4b7a49384b1745174b254b15442b374835483b18371835183a8738753845381439270a9b8b3a8b29697859285b875b7a45384a974537474835483a85387538453b943974395439043978593845384537482547483548387538453954342703270a57453745483847370434031) = box13172_15_gram9_run64 :=
  run_from_eq row13172Orientation.signs 32 40 0x92a6a984a85384539243a271a521217032404230a9b832a75387a29672b542b5b875a1b4b7a49384b1745174b254b15442b374835483b18371835183a8738753845381439270a9b8b3a8b29697859285b875b7a45384a974537474835483a85387538453b943974395439043978593845384537482547483548387538453954342703270a57453745483847370434031 box13172_15_gram9_run0_eq (run_from_eq row13172Orientation.signs 32 8 0x92a6a984a85384539243a271a521217032404230a9b832a75387a29672b542b5b875a1b4b7a49384b1745174b254b15442b374835483b18371835183a8738753845381439270a9b8b3a8b29697859285 box13172_15_gram9_run32_eq (box13172_15_gram9_run64_eq))

def box13172_15_gram9 : Tree 12 := .close 72 0x92a6a984a85384539243a271a521217032404230a9b832a75387a29672b542b5b875a1b4b7a49384b1745174b254b15442b374835483b18371835183a8738753845381439270a9b8b3a8b29697859285b875b7a45384a974537474835483a85387538453b943974395439043978593845384537482547483548387538453954342703270a57453745483847370434031
private theorem box13172_15_gram9_checked : box13172_15_gram9.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram9_run (by decide +kernel)

private def box13172_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram8_right.bind (run row13172Orientation.signs 32 0x42b5b2969243324042b5b2969243324042b5b2969243324042b5b296927121709785718381439580507454b384539743427032709740b14053a89785a574537454b3847395439143b043904370434031))).map Grid.toRows)
private def box13172_15_gram10_run0 : Option (Grid 12) := box13172_15_gram10_run0Rows.map Grid.ofRows
private theorem box13172_15_gram10_run0_eq : (box13172_15_gram8_right.bind (run row13172Orientation.signs 32 0x42b5b2969243324042b5b2969243324042b5b2969243324042b5b296927121709785718381439580507454b384539743427032709740b14053a89785a574537454b3847395439143b043904370434031)) = box13172_15_gram10_run0 := by decide +kernel

private def box13172_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram10_run0.bind (run row13172Orientation.signs 8 0x42b5b2969243324042b5b29692433240))).map Grid.toRows)
private def box13172_15_gram10_run32 : Option (Grid 12) := box13172_15_gram10_run32Rows.map Grid.ofRows
private theorem box13172_15_gram10_run32_eq : (box13172_15_gram10_run0.bind (run row13172Orientation.signs 8 0x42b5b2969243324042b5b29692433240)) = box13172_15_gram10_run32 := by decide +kernel

private theorem box13172_15_gram10_run : box13172_15_gram8_right.bind (run row13172Orientation.signs 40 0x42b5b2969243324042b5b2969243324042b5b2969243324042b5b296927121709785718381439580507454b384539743427032709740b14053a89785a574537454b3847395439143b043904370434031) = box13172_15_gram10_run32 :=
  run_from_eq row13172Orientation.signs 32 8 0x42b5b2969243324042b5b2969243324042b5b2969243324042b5b296927121709785718381439580507454b384539743427032709740b14053a89785a574537454b3847395439143b043904370434031 box13172_15_gram10_run0_eq (box13172_15_gram10_run32_eq)

private def box13172_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram10_run32 0 0 3 10 (-139559130024251) false).map Grid.toRows)
private def box13172_15_gram10_left : Option (Grid 12) := box13172_15_gram10_leftRows.map Grid.ofRows
private theorem box13172_15_gram10_left_eq : splitChild? row13172Orientation.signs box13172_15_gram10_run32 0 0 3 10 (-139559130024251) false = box13172_15_gram10_left := by decide +kernel

private def box13172_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram10_run32 0 0 3 10 (-139559130024251) true).map Grid.toRows)
private def box13172_15_gram10_right : Option (Grid 12) := box13172_15_gram10_rightRows.map Grid.ofRows
private theorem box13172_15_gram10_right_eq : splitChild? row13172Orientation.signs box13172_15_gram10_run32 0 0 3 10 (-139559130024251) true = box13172_15_gram10_right := by decide +kernel

private def box13172_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram10_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_15_gram11_run0 : Option (Grid 12) := box13172_15_gram11_run0Rows.map Grid.ofRows
private theorem box13172_15_gram11_run0_eq : (box13172_15_gram10_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_15_gram11_run0 := by decide +kernel

private theorem box13172_15_gram11_run : box13172_15_gram10_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_15_gram11_run0 :=
  box13172_15_gram11_run0_eq

def box13172_15_gram11 : Tree 12 := .close 1 0xa043
private theorem box13172_15_gram11_checked : box13172_15_gram11.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram11_run (by decide +kernel)

private def box13172_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram10_right.bind (run row13172Orientation.signs 25 0x53a8a574537454b3906274baa9b853a860a8a574537454b3b783a873875392433240537454b393b8b3a853a8b3a7a873a043))).map Grid.toRows)
private def box13172_15_gram12_run0 : Option (Grid 12) := box13172_15_gram12_run0Rows.map Grid.ofRows
private theorem box13172_15_gram12_run0_eq : (box13172_15_gram10_right.bind (run row13172Orientation.signs 25 0x53a8a574537454b3906274baa9b853a860a8a574537454b3b783a873875392433240537454b393b8b3a853a8b3a7a873a043)) = box13172_15_gram12_run0 := by decide +kernel

private theorem box13172_15_gram12_run : box13172_15_gram10_right.bind (run row13172Orientation.signs 25 0x53a8a574537454b3906274baa9b853a860a8a574537454b3b783a873875392433240537454b393b8b3a853a8b3a7a873a043) = box13172_15_gram12_run0 :=
  box13172_15_gram12_run0_eq

private def box13172_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram12_run0 0 0 3 4 (67553904087820) false).map Grid.toRows)
private def box13172_15_gram12_left : Option (Grid 12) := box13172_15_gram12_leftRows.map Grid.ofRows
private theorem box13172_15_gram12_left_eq : splitChild? row13172Orientation.signs box13172_15_gram12_run0 0 0 3 4 (67553904087820) false = box13172_15_gram12_left := by decide +kernel

private def box13172_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram12_run0 0 0 3 4 (67553904087820) true).map Grid.toRows)
private def box13172_15_gram12_right : Option (Grid 12) := box13172_15_gram12_rightRows.map Grid.ofRows
private theorem box13172_15_gram12_right_eq : splitChild? row13172Orientation.signs box13172_15_gram12_run0 0 0 3 4 (67553904087820) true = box13172_15_gram12_right := by decide +kernel

private def box13172_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram12_left.bind (run row13172Orientation.signs 32 0x32a7a29672b5b7a474838453b253a962a251a52121703240a9b8b3a853a85198b296a29672b542b5b875b7a45374a583748354837183a87387538453b253b943954392439143814351437043a5324270a9403240a9b853a8b296a296a1b4a0b493849084a574537454b37483518384738453b943a943b143a143b04370434031))).map Grid.toRows)
private def box13172_15_gram13_run0 : Option (Grid 12) := box13172_15_gram13_run0Rows.map Grid.ofRows
private theorem box13172_15_gram13_run0_eq : (box13172_15_gram12_left.bind (run row13172Orientation.signs 32 0x32a7a29672b5b7a474838453b253a962a251a52121703240a9b8b3a853a85198b296a29672b542b5b875b7a45374a583748354837183a87387538453b253b943954392439143814351437043a5324270a9403240a9b853a8b296a296a1b4a0b493849084a574537454b37483518384738453b943a943b143a143b04370434031)) = box13172_15_gram13_run0 := by decide +kernel

private def box13172_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram13_run0.bind (run row13172Orientation.signs 32 0x32a7a29672b5b7a474838453b253a962a251a52121703240a9b8b3a853a85198b296a29672b542b5b875b7a45374a583748354837183a87387538453b253b943))).map Grid.toRows)
private def box13172_15_gram13_run32 : Option (Grid 12) := box13172_15_gram13_run32Rows.map Grid.ofRows
private theorem box13172_15_gram13_run32_eq : (box13172_15_gram13_run0.bind (run row13172Orientation.signs 32 0x32a7a29672b5b7a474838453b253a962a251a52121703240a9b8b3a853a85198b296a29672b542b5b875b7a45374a583748354837183a87387538453b253b943)) = box13172_15_gram13_run32 := by decide +kernel

private theorem box13172_15_gram13_run : box13172_15_gram12_left.bind (run row13172Orientation.signs 64 0x32a7a29672b5b7a474838453b253a962a251a52121703240a9b8b3a853a85198b296a29672b542b5b875b7a45374a583748354837183a87387538453b253b943954392439143814351437043a5324270a9403240a9b853a8b296a296a1b4a0b493849084a574537454b37483518384738453b943a943b143a143b04370434031) = box13172_15_gram13_run32 :=
  run_from_eq row13172Orientation.signs 32 32 0x32a7a29672b5b7a474838453b253a962a251a52121703240a9b8b3a853a85198b296a29672b542b5b875b7a45374a583748354837183a87387538453b253b943954392439143814351437043a5324270a9403240a9b853a8b296a296a1b4a0b493849084a574537454b37483518384738453b943a943b143a143b04370434031 box13172_15_gram13_run0_eq (box13172_15_gram13_run32_eq)

def box13172_15_gram13 : Tree 12 := .close 64 0x32a7a29672b5b7a474838453b253a962a251a52121703240a9b8b3a853a85198b296a29672b542b5b875b7a45374a583748354837183a87387538453b253b943954392439143814351437043a5324270a9403240a9b853a8b296a296a1b4a0b493849084a574537454b37483518384738453b943a943b143a143b04370434031
private theorem box13172_15_gram13_checked : box13172_15_gram13.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram13_run (by decide +kernel)

private def box13172_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram12_right.bind (run row13172Orientation.signs 32 0xa285827582a372a3a573a273a853a5323240423053a853a732a7a29672b542b5a943a5329340324053a8b296a2969384537454b3b7a38453b253b943a9439062a53242709340324053a8a296b3a49384a574537474a384738453a943924370434031))).map Grid.toRows)
private def box13172_15_gram14_run0 : Option (Grid 12) := box13172_15_gram14_run0Rows.map Grid.ofRows
private theorem box13172_15_gram14_run0_eq : (box13172_15_gram12_right.bind (run row13172Orientation.signs 32 0xa285827582a372a3a573a273a853a5323240423053a853a732a7a29672b542b5a943a5329340324053a8b296a2969384537454b3b7a38453b253b943a9439062a53242709340324053a8a296b3a49384a574537474a384738453a943924370434031)) = box13172_15_gram14_run0 := by decide +kernel

private def box13172_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram14_run0.bind (run row13172Orientation.signs 17 0xa285827582a372a3a573a273a853a5323240423053a853a732a7a29672b542b5a943))).map Grid.toRows)
private def box13172_15_gram14_run32 : Option (Grid 12) := box13172_15_gram14_run32Rows.map Grid.ofRows
private theorem box13172_15_gram14_run32_eq : (box13172_15_gram14_run0.bind (run row13172Orientation.signs 17 0xa285827582a372a3a573a273a853a5323240423053a853a732a7a29672b542b5a943)) = box13172_15_gram14_run32 := by decide +kernel

private theorem box13172_15_gram14_run : box13172_15_gram12_right.bind (run row13172Orientation.signs 49 0xa285827582a372a3a573a273a853a5323240423053a853a732a7a29672b542b5a943a5329340324053a8b296a2969384537454b3b7a38453b253b943a9439062a53242709340324053a8a296b3a49384a574537474a384738453a943924370434031) = box13172_15_gram14_run32 :=
  run_from_eq row13172Orientation.signs 32 17 0xa285827582a372a3a573a273a853a5323240423053a853a732a7a29672b542b5a943a5329340324053a8b296a2969384537454b3b7a38453b253b943a9439062a53242709340324053a8a296b3a49384a574537474a384738453a943924370434031 box13172_15_gram14_run0_eq (box13172_15_gram14_run32_eq)

def box13172_15_gram14 : Tree 12 := .close 49 0xa285827582a372a3a573a273a853a5323240423053a853a732a7a29672b542b5a943a5329340324053a8b296a2969384537454b3b7a38453b253b943a9439062a53242709340324053a8a296b3a49384a574537474a384738453a943924370434031
private theorem box13172_15_gram14_checked : box13172_15_gram14.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram14_run (by decide +kernel)

def box13172_15_gram12 : Tree 12 := .split 25 0x53a8a574537454b3906274baa9b853a860a8a574537454b3b783a873875392433240537454b393b8b3a853a8b3a7a873a043 3 4 (67553904087820) box13172_15_gram13 box13172_15_gram14
private theorem box13172_15_gram12_checked : box13172_15_gram12.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram12_run box13172_15_gram12_left_eq box13172_15_gram12_right_eq box13172_15_gram13_checked box13172_15_gram14_checked

def box13172_15_gram10 : Tree 12 := .split 40 0x42b5b2969243324042b5b2969243324042b5b2969243324042b5b296927121709785718381439580507454b384539743427032709740b14053a89785a574537454b3847395439143b043904370434031 3 10 (-139559130024251) box13172_15_gram11 box13172_15_gram12
private theorem box13172_15_gram10_checked : box13172_15_gram10.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram10_run box13172_15_gram10_left_eq box13172_15_gram10_right_eq box13172_15_gram11_checked box13172_15_gram12_checked

def box13172_15_gram8 : Tree 12 := .split 10 0x53a8a574537454b3b78393b8b3a853a8b3a7a873 3 4 (62171399497217) box13172_15_gram9 box13172_15_gram10
private theorem box13172_15_gram8_checked : box13172_15_gram8.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram8_run box13172_15_gram8_left_eq box13172_15_gram8_right_eq box13172_15_gram9_checked box13172_15_gram10_checked

def box13172_15_gram6 : Tree 12 := .split 3 0x904191434031 3 10 (-149579091113564) box13172_15_gram7 box13172_15_gram8
private theorem box13172_15_gram6_checked : box13172_15_gram6.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram6_run box13172_15_gram6_left_eq box13172_15_gram6_right_eq box13172_15_gram7_checked box13172_15_gram8_checked

def box13172_15_gram4 : Tree 12 := .split 53 0x93b8b0a8b3a793b6a8b3b783875363b8b3a7537454b3b7838753537454b386b9b3a786b3b783875363b8b3a8b3a75374b7835483a87384738753b3a8b38553745483a8738473875353a7a57454838473875353a7a5745483847387307043407163a753a770a3a073a031 3 4 (51406390316012) box13172_15_gram5 box13172_15_gram6
private theorem box13172_15_gram4_checked : box13172_15_gram4.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram4_run box13172_15_gram4_left_eq box13172_15_gram4_right_eq box13172_15_gram5_checked box13172_15_gram6_checked

def box13172_15_gram2 : Tree 12 := .split 1 0x4031 3 10 (-169619013292189) box13172_15_gram3 box13172_15_gram4
private theorem box13172_15_gram2_checked : box13172_15_gram2.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram2_run box13172_15_gram2_left_eq box13172_15_gram2_right_eq box13172_15_gram3_checked box13172_15_gram4_checked

private def box13172_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram1_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_15_gram15_run0 : Option (Grid 12) := box13172_15_gram15_run0Rows.map Grid.ofRows
private theorem box13172_15_gram15_run0_eq : (box13172_15_gram1_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_15_gram15_run0 := by decide +kernel

private theorem box13172_15_gram15_run : box13172_15_gram1_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_15_gram15_run0 :=
  box13172_15_gram15_run0_eq

def box13172_15_gram15 : Tree 12 := .close 1 0xa043
private theorem box13172_15_gram15_checked : box13172_15_gram15.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram15_run (by decide +kernel)

def box13172_15_gram1 : Tree 12 := .split 0 0x0 3 4 (72936408678423) box13172_15_gram2 box13172_15_gram15
theorem box13172_15_gram1_checked : box13172_15_gram1.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram1_run box13172_15_gram1_left_eq box13172_15_gram1_right_eq box13172_15_gram2_checked box13172_15_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
