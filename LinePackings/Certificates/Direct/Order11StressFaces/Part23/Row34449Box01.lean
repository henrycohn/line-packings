module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34449 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34449_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34449Pattern row34449Cuts (194647598996347, 195077464062342)))).map Grid.toRows)
private def box34449_1_start : Option (Grid 11) := box34449_1_startRows.map Grid.ofRows
private theorem box34449_1_start_eq : (some (angleStart row34449Pattern row34449Cuts (194647598996347, 195077464062342))) = box34449_1_start := by decide +kernel

private def box34449_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_start.bind (run row34449Orientation.signs 7 0x70323210a1657043604121303210))).map Grid.toRows)
private def box34449_1_gram0_run0 : Option (Grid 11) := box34449_1_gram0_run0Rows.map Grid.ofRows
private theorem box34449_1_gram0_run0_eq : (box34449_1_start.bind (run row34449Orientation.signs 7 0x70323210a1657043604121303210)) = box34449_1_gram0_run0 := by decide +kernel

private theorem box34449_1_gram0_run : box34449_1_start.bind (run row34449Orientation.signs 7 0x70323210a1657043604121303210) = box34449_1_gram0_run0 :=
  box34449_1_gram0_run0_eq

private def box34449_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram0_run0 0 0 1 9 (91405350363414) false).map Grid.toRows)
private def box34449_1_gram0_left : Option (Grid 11) := box34449_1_gram0_leftRows.map Grid.ofRows
private theorem box34449_1_gram0_left_eq : splitChild? row34449Orientation.signs box34449_1_gram0_run0 0 0 1 9 (91405350363414) false = box34449_1_gram0_left := by decide +kernel

private def box34449_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram0_run0 0 0 1 9 (91405350363414) true).map Grid.toRows)
private def box34449_1_gram0_right : Option (Grid 11) := box34449_1_gram0_rightRows.map Grid.ofRows
private theorem box34449_1_gram0_right_eq : splitChild? row34449Orientation.signs box34449_1_gram0_run0 0 0 1 9 (91405350363414) true = box34449_1_gram0_right := by decide +kernel

private theorem box34449_1_gram1_run : box34449_1_gram0_left.bind (run row34449Orientation.signs 0 0x0) = box34449_1_gram0_left :=
  run_from_zero row34449Orientation.signs 0 box34449_1_gram0_left

private def box34449_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram0_left 0 0 3 9 (-91405350363414) false).map Grid.toRows)
private def box34449_1_gram1_left : Option (Grid 11) := box34449_1_gram1_leftRows.map Grid.ofRows
private theorem box34449_1_gram1_left_eq : splitChild? row34449Orientation.signs box34449_1_gram0_left 0 0 3 9 (-91405350363414) false = box34449_1_gram1_left := by decide +kernel

private def box34449_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram0_left 0 0 3 9 (-91405350363414) true).map Grid.toRows)
private def box34449_1_gram1_right : Option (Grid 11) := box34449_1_gram1_rightRows.map Grid.ofRows
private theorem box34449_1_gram1_right_eq : splitChild? row34449Orientation.signs box34449_1_gram0_left 0 0 3 9 (-91405350363414) true = box34449_1_gram1_right := by decide +kernel

private def box34449_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram1_left.bind (run row34449Orientation.signs 1 0x9083))).map Grid.toRows)
private def box34449_1_gram2_run0 : Option (Grid 11) := box34449_1_gram2_run0Rows.map Grid.ofRows
private theorem box34449_1_gram2_run0_eq : (box34449_1_gram1_left.bind (run row34449Orientation.signs 1 0x9083)) = box34449_1_gram2_run0 := by decide +kernel

private theorem box34449_1_gram2_run : box34449_1_gram1_left.bind (run row34449Orientation.signs 1 0x9083) = box34449_1_gram2_run0 :=
  box34449_1_gram2_run0_eq

private def box34449_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram2_run0 0 0 1 9 (39569293513950) false).map Grid.toRows)
private def box34449_1_gram2_left : Option (Grid 11) := box34449_1_gram2_leftRows.map Grid.ofRows
private theorem box34449_1_gram2_left_eq : splitChild? row34449Orientation.signs box34449_1_gram2_run0 0 0 1 9 (39569293513950) false = box34449_1_gram2_left := by decide +kernel

private def box34449_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram2_run0 0 0 1 9 (39569293513950) true).map Grid.toRows)
private def box34449_1_gram2_right : Option (Grid 11) := box34449_1_gram2_rightRows.map Grid.ofRows
private theorem box34449_1_gram2_right_eq : splitChild? row34449Orientation.signs box34449_1_gram2_run0 0 0 1 9 (39569293513950) true = box34449_1_gram2_right := by decide +kernel

private theorem box34449_1_gram3_run : box34449_1_gram2_left.bind (run row34449Orientation.signs 0 0x0) = box34449_1_gram2_left :=
  run_from_zero row34449Orientation.signs 0 box34449_1_gram2_left

private def box34449_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram2_left 0 0 3 9 (-143241407212878) false).map Grid.toRows)
private def box34449_1_gram3_left : Option (Grid 11) := box34449_1_gram3_leftRows.map Grid.ofRows
private theorem box34449_1_gram3_left_eq : splitChild? row34449Orientation.signs box34449_1_gram2_left 0 0 3 9 (-143241407212878) false = box34449_1_gram3_left := by decide +kernel

private def box34449_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram2_left 0 0 3 9 (-143241407212878) true).map Grid.toRows)
private def box34449_1_gram3_right : Option (Grid 11) := box34449_1_gram3_rightRows.map Grid.ofRows
private theorem box34449_1_gram3_right_eq : splitChild? row34449Orientation.signs box34449_1_gram2_left 0 0 3 9 (-143241407212878) true = box34449_1_gram3_right := by decide +kernel

private def box34449_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram3_left.bind (run row34449Orientation.signs 8 0x31203287218782a68793a2738273a75386436372849176813270a39873989387a79587939473a95371437043739887937593))).map Grid.toRows)
private def box34449_1_gram4_run0 : Option (Grid 11) := box34449_1_gram4_run0Rows.map Grid.ofRows
private theorem box34449_1_gram4_run0_eq : (box34449_1_gram3_left.bind (run row34449Orientation.signs 8 0x31203287218782a68793a2738273a75386436372849176813270a39873989387a79587939473a95371437043739887937593)) = box34449_1_gram4_run0 := by decide +kernel

private def box34449_1_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram4_run0.bind (run row34449Orientation.signs 8 0x31203287218782a68793a2738273a75386436372849176813270a39873989387a795))).map Grid.toRows)
private def box34449_1_gram4_run8 : Option (Grid 11) := box34449_1_gram4_run8Rows.map Grid.ofRows
private theorem box34449_1_gram4_run8_eq : (box34449_1_gram4_run0.bind (run row34449Orientation.signs 8 0x31203287218782a68793a2738273a75386436372849176813270a39873989387a795)) = box34449_1_gram4_run8 := by decide +kernel

private def box34449_1_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram4_run8.bind (run row34449Orientation.signs 8 0x31203287218782a68793a2738273a7538643))).map Grid.toRows)
private def box34449_1_gram4_run16 : Option (Grid 11) := box34449_1_gram4_run16Rows.map Grid.ofRows
private theorem box34449_1_gram4_run16_eq : (box34449_1_gram4_run8.bind (run row34449Orientation.signs 8 0x31203287218782a68793a2738273a7538643)) = box34449_1_gram4_run16 := by decide +kernel

private def box34449_1_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram4_run16.bind (run row34449Orientation.signs 1 0x3120))).map Grid.toRows)
private def box34449_1_gram4_run24 : Option (Grid 11) := box34449_1_gram4_run24Rows.map Grid.ofRows
private theorem box34449_1_gram4_run24_eq : (box34449_1_gram4_run16.bind (run row34449Orientation.signs 1 0x3120)) = box34449_1_gram4_run24 := by decide +kernel

private theorem box34449_1_gram4_run : box34449_1_gram3_left.bind (run row34449Orientation.signs 25 0x31203287218782a68793a2738273a75386436372849176813270a39873989387a79587939473a95371437043739887937593) = box34449_1_gram4_run24 :=
  run_from_eq row34449Orientation.signs 8 17 0x31203287218782a68793a2738273a75386436372849176813270a39873989387a79587939473a95371437043739887937593 box34449_1_gram4_run0_eq (run_from_eq row34449Orientation.signs 8 9 0x31203287218782a68793a2738273a75386436372849176813270a39873989387a795 box34449_1_gram4_run8_eq (run_from_eq row34449Orientation.signs 8 1 0x31203287218782a68793a2738273a7538643 box34449_1_gram4_run16_eq (box34449_1_gram4_run24_eq)))

def box34449_1_gram4 : Tree 11 := .close 25 0x31203287218782a68793a2738273a75386436372849176813270a39873989387a79587939473a95371437043739887937593
private theorem box34449_1_gram4_checked : box34449_1_gram4.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box34449_1_gram4_run (by decide +kernel)

private def box34449_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram3_right.bind (run row34449Orientation.signs 8 0x9671764071407064607270627691968170646072869176819640967470938791768190317194879390439431))).map Grid.toRows)
private def box34449_1_gram5_run0 : Option (Grid 11) := box34449_1_gram5_run0Rows.map Grid.ofRows
private theorem box34449_1_gram5_run0_eq : (box34449_1_gram3_right.bind (run row34449Orientation.signs 8 0x9671764071407064607270627691968170646072869176819640967470938791768190317194879390439431)) = box34449_1_gram5_run0 := by decide +kernel

private def box34449_1_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram5_run0.bind (run row34449Orientation.signs 8 0x96717640714070646072706276919681706460728691768196409674))).map Grid.toRows)
private def box34449_1_gram5_run8 : Option (Grid 11) := box34449_1_gram5_run8Rows.map Grid.ofRows
private theorem box34449_1_gram5_run8_eq : (box34449_1_gram5_run0.bind (run row34449Orientation.signs 8 0x96717640714070646072706276919681706460728691768196409674)) = box34449_1_gram5_run8 := by decide +kernel

private def box34449_1_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram5_run8.bind (run row34449Orientation.signs 6 0x967176407140706460727062))).map Grid.toRows)
private def box34449_1_gram5_run16 : Option (Grid 11) := box34449_1_gram5_run16Rows.map Grid.ofRows
private theorem box34449_1_gram5_run16_eq : (box34449_1_gram5_run8.bind (run row34449Orientation.signs 6 0x967176407140706460727062)) = box34449_1_gram5_run16 := by decide +kernel

private theorem box34449_1_gram5_run : box34449_1_gram3_right.bind (run row34449Orientation.signs 22 0x9671764071407064607270627691968170646072869176819640967470938791768190317194879390439431) = box34449_1_gram5_run16 :=
  run_from_eq row34449Orientation.signs 8 14 0x9671764071407064607270627691968170646072869176819640967470938791768190317194879390439431 box34449_1_gram5_run0_eq (run_from_eq row34449Orientation.signs 8 6 0x96717640714070646072706276919681706460728691768196409674 box34449_1_gram5_run8_eq (box34449_1_gram5_run16_eq))

def box34449_1_gram5 : Tree 11 := .close 22 0x9671764071407064607270627691968170646072869176819640967470938791768190317194879390439431
private theorem box34449_1_gram5_checked : box34449_1_gram5.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box34449_1_gram5_run (by decide +kernel)

def box34449_1_gram3 : Tree 11 := .split 0 0x0 3 9 (-143241407212878) box34449_1_gram4 box34449_1_gram5
private theorem box34449_1_gram3_checked : box34449_1_gram3.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box34449_1_gram3_run box34449_1_gram3_left_eq box34449_1_gram3_right_eq box34449_1_gram4_checked box34449_1_gram5_checked

private def box34449_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram2_right.bind (run row34449Orientation.signs 1 0x9341))).map Grid.toRows)
private def box34449_1_gram6_run0 : Option (Grid 11) := box34449_1_gram6_run0Rows.map Grid.ofRows
private theorem box34449_1_gram6_run0_eq : (box34449_1_gram2_right.bind (run row34449Orientation.signs 1 0x9341)) = box34449_1_gram6_run0 := by decide +kernel

private theorem box34449_1_gram6_run : box34449_1_gram2_right.bind (run row34449Orientation.signs 1 0x9341) = box34449_1_gram6_run0 :=
  box34449_1_gram6_run0_eq

private def box34449_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram6_run0 0 0 3 9 (-140064534354684) false).map Grid.toRows)
private def box34449_1_gram6_left : Option (Grid 11) := box34449_1_gram6_leftRows.map Grid.ofRows
private theorem box34449_1_gram6_left_eq : splitChild? row34449Orientation.signs box34449_1_gram6_run0 0 0 3 9 (-140064534354684) false = box34449_1_gram6_left := by decide +kernel

private def box34449_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram6_run0 0 0 3 9 (-140064534354684) true).map Grid.toRows)
private def box34449_1_gram6_right : Option (Grid 11) := box34449_1_gram6_rightRows.map Grid.ofRows
private theorem box34449_1_gram6_right_eq : splitChild? row34449Orientation.signs box34449_1_gram6_run0 0 0 3 9 (-140064534354684) true = box34449_1_gram6_right := by decide +kernel

private def box34449_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram6_left.bind (run row34449Orientation.signs 8 0x846084308610807360727062879176818793714370436081739887938093908390419431))).map Grid.toRows)
private def box34449_1_gram7_run0 : Option (Grid 11) := box34449_1_gram7_run0Rows.map Grid.ofRows
private theorem box34449_1_gram7_run0_eq : (box34449_1_gram6_left.bind (run row34449Orientation.signs 8 0x846084308610807360727062879176818793714370436081739887938093908390419431)) = box34449_1_gram7_run0 := by decide +kernel

private def box34449_1_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram7_run0.bind (run row34449Orientation.signs 8 0x8460843086108073607270628791768187937143))).map Grid.toRows)
private def box34449_1_gram7_run8 : Option (Grid 11) := box34449_1_gram7_run8Rows.map Grid.ofRows
private theorem box34449_1_gram7_run8_eq : (box34449_1_gram7_run0.bind (run row34449Orientation.signs 8 0x8460843086108073607270628791768187937143)) = box34449_1_gram7_run8 := by decide +kernel

private def box34449_1_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram7_run8.bind (run row34449Orientation.signs 2 0x84608430))).map Grid.toRows)
private def box34449_1_gram7_run16 : Option (Grid 11) := box34449_1_gram7_run16Rows.map Grid.ofRows
private theorem box34449_1_gram7_run16_eq : (box34449_1_gram7_run8.bind (run row34449Orientation.signs 2 0x84608430)) = box34449_1_gram7_run16 := by decide +kernel

private theorem box34449_1_gram7_run : box34449_1_gram6_left.bind (run row34449Orientation.signs 18 0x846084308610807360727062879176818793714370436081739887938093908390419431) = box34449_1_gram7_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x846084308610807360727062879176818793714370436081739887938093908390419431 box34449_1_gram7_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x8460843086108073607270628791768187937143 box34449_1_gram7_run8_eq (box34449_1_gram7_run16_eq))

def box34449_1_gram7 : Tree 11 := .close 18 0x846084308610807360727062879176818793714370436081739887938093908390419431
private theorem box34449_1_gram7_checked : box34449_1_gram7.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box34449_1_gram7_run (by decide +kernel)

private def box34449_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram6_right.bind (run row34449Orientation.signs 3 0x857376818793))).map Grid.toRows)
private def box34449_1_gram8_run0 : Option (Grid 11) := box34449_1_gram8_run0Rows.map Grid.ofRows
private theorem box34449_1_gram8_run0_eq : (box34449_1_gram6_right.bind (run row34449Orientation.signs 3 0x857376818793)) = box34449_1_gram8_run0 := by decide +kernel

private theorem box34449_1_gram8_run : box34449_1_gram6_right.bind (run row34449Orientation.signs 3 0x857376818793) = box34449_1_gram8_run0 :=
  box34449_1_gram8_run0_eq

private def box34449_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram8_run0 0 0 1 9 (65487321938682) false).map Grid.toRows)
private def box34449_1_gram8_left : Option (Grid 11) := box34449_1_gram8_leftRows.map Grid.ofRows
private theorem box34449_1_gram8_left_eq : splitChild? row34449Orientation.signs box34449_1_gram8_run0 0 0 1 9 (65487321938682) false = box34449_1_gram8_left := by decide +kernel

private def box34449_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram8_run0 0 0 1 9 (65487321938682) true).map Grid.toRows)
private def box34449_1_gram8_right : Option (Grid 11) := box34449_1_gram8_rightRows.map Grid.ofRows
private theorem box34449_1_gram8_right_eq : splitChild? row34449Orientation.signs box34449_1_gram8_run0 0 0 1 9 (65487321938682) true = box34449_1_gram8_right := by decide +kernel

private def box34449_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram8_left.bind (run row34449Orientation.signs 8 0x762060747064607270627691968186a59674607470646072706276916591968165a896748691768196a5a9857194967485919431))).map Grid.toRows)
private def box34449_1_gram9_run0 : Option (Grid 11) := box34449_1_gram9_run0Rows.map Grid.ofRows
private theorem box34449_1_gram9_run0_eq : (box34449_1_gram8_left.bind (run row34449Orientation.signs 8 0x762060747064607270627691968186a59674607470646072706276916591968165a896748691768196a5a9857194967485919431)) = box34449_1_gram9_run0 := by decide +kernel

private def box34449_1_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram9_run0.bind (run row34449Orientation.signs 8 0x762060747064607270627691968186a59674607470646072706276916591968165a89674))).map Grid.toRows)
private def box34449_1_gram9_run8 : Option (Grid 11) := box34449_1_gram9_run8Rows.map Grid.ofRows
private theorem box34449_1_gram9_run8_eq : (box34449_1_gram9_run0.bind (run row34449Orientation.signs 8 0x762060747064607270627691968186a59674607470646072706276916591968165a89674)) = box34449_1_gram9_run8 := by decide +kernel

private def box34449_1_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram9_run8.bind (run row34449Orientation.signs 8 0x762060747064607270627691968186a596746074))).map Grid.toRows)
private def box34449_1_gram9_run16 : Option (Grid 11) := box34449_1_gram9_run16Rows.map Grid.ofRows
private theorem box34449_1_gram9_run16_eq : (box34449_1_gram9_run8.bind (run row34449Orientation.signs 8 0x762060747064607270627691968186a596746074)) = box34449_1_gram9_run16 := by decide +kernel

private def box34449_1_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram9_run16.bind (run row34449Orientation.signs 2 0x76206074))).map Grid.toRows)
private def box34449_1_gram9_run24 : Option (Grid 11) := box34449_1_gram9_run24Rows.map Grid.ofRows
private theorem box34449_1_gram9_run24_eq : (box34449_1_gram9_run16.bind (run row34449Orientation.signs 2 0x76206074)) = box34449_1_gram9_run24 := by decide +kernel

private theorem box34449_1_gram9_run : box34449_1_gram8_left.bind (run row34449Orientation.signs 26 0x762060747064607270627691968186a59674607470646072706276916591968165a896748691768196a5a9857194967485919431) = box34449_1_gram9_run24 :=
  run_from_eq row34449Orientation.signs 8 18 0x762060747064607270627691968186a59674607470646072706276916591968165a896748691768196a5a9857194967485919431 box34449_1_gram9_run0_eq (run_from_eq row34449Orientation.signs 8 10 0x762060747064607270627691968186a59674607470646072706276916591968165a89674 box34449_1_gram9_run8_eq (run_from_eq row34449Orientation.signs 8 2 0x762060747064607270627691968186a596746074 box34449_1_gram9_run16_eq (box34449_1_gram9_run24_eq)))

def box34449_1_gram9 : Tree 11 := .close 26 0x762060747064607270627691968186a59674607470646072706276916591968165a896748691768196a5a9857194967485919431
private theorem box34449_1_gram9_checked : box34449_1_gram9.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box34449_1_gram9_run (by decide +kernel)

private def box34449_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram8_right.bind (run row34449Orientation.signs 4 0xa985607285918195))).map Grid.toRows)
private def box34449_1_gram10_run0 : Option (Grid 11) := box34449_1_gram10_run0Rows.map Grid.ofRows
private theorem box34449_1_gram10_run0_eq : (box34449_1_gram8_right.bind (run row34449Orientation.signs 4 0xa985607285918195)) = box34449_1_gram10_run0 := by decide +kernel

private theorem box34449_1_gram10_run : box34449_1_gram8_right.bind (run row34449Orientation.signs 4 0xa985607285918195) = box34449_1_gram10_run0 :=
  box34449_1_gram10_run0_eq

private def box34449_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram10_run0 0 0 3 9 (-115734942359049) false).map Grid.toRows)
private def box34449_1_gram10_left : Option (Grid 11) := box34449_1_gram10_leftRows.map Grid.ofRows
private theorem box34449_1_gram10_left_eq : splitChild? row34449Orientation.signs box34449_1_gram10_run0 0 0 3 9 (-115734942359049) false = box34449_1_gram10_left := by decide +kernel

private def box34449_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram10_run0 0 0 3 9 (-115734942359049) true).map Grid.toRows)
private def box34449_1_gram10_right : Option (Grid 11) := box34449_1_gram10_rightRows.map Grid.ofRows
private theorem box34449_1_gram10_right_eq : splitChild? row34449Orientation.signs box34449_1_gram10_run0 0 0 3 9 (-115734942359049) true = box34449_1_gram10_right := by decide +kernel

private def box34449_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram10_left.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790829086709270216076406140a165657460747593907380737043607270627681608154318031a7987398539887938093549190419431))).map Grid.toRows)
private def box34449_1_gram11_run0 : Option (Grid 11) := box34449_1_gram11_run0Rows.map Grid.ofRows
private theorem box34449_1_gram11_run0_eq : (box34449_1_gram10_left.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790829086709270216076406140a165657460747593907380737043607270627681608154318031a7987398539887938093549190419431)) = box34449_1_gram11_run0 := by decide +kernel

private def box34449_1_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram11_run0.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790829086709270216076406140a165657460747593907380737043607270627681608154318031))).map Grid.toRows)
private def box34449_1_gram11_run8 : Option (Grid 11) := box34449_1_gram11_run8Rows.map Grid.ofRows
private theorem box34449_1_gram11_run8_eq : (box34449_1_gram11_run0.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790829086709270216076406140a165657460747593907380737043607270627681608154318031)) = box34449_1_gram11_run8 := by decide +kernel

private def box34449_1_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram11_run8.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790829086709270216076406140a1656574607475939073))).map Grid.toRows)
private def box34449_1_gram11_run16 : Option (Grid 11) := box34449_1_gram11_run16Rows.map Grid.ofRows
private theorem box34449_1_gram11_run16_eq : (box34449_1_gram11_run8.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790829086709270216076406140a1656574607475939073)) = box34449_1_gram11_run16 := by decide +kernel

private def box34449_1_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram11_run16.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790829086709270))).map Grid.toRows)
private def box34449_1_gram11_run24 : Option (Grid 11) := box34449_1_gram11_run24Rows.map Grid.ofRows
private theorem box34449_1_gram11_run24_eq : (box34449_1_gram11_run16.bind (run row34449Orientation.signs 8 0xa7627681a281a26182618790829086709270)) = box34449_1_gram11_run24 := by decide +kernel

private def box34449_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram11_run24.bind (run row34449Orientation.signs 1 0xa762))).map Grid.toRows)
private def box34449_1_gram11_run32 : Option (Grid 11) := box34449_1_gram11_run32Rows.map Grid.ofRows
private theorem box34449_1_gram11_run32_eq : (box34449_1_gram11_run24.bind (run row34449Orientation.signs 1 0xa762)) = box34449_1_gram11_run32 := by decide +kernel

private theorem box34449_1_gram11_run : box34449_1_gram10_left.bind (run row34449Orientation.signs 33 0xa7627681a281a26182618790829086709270216076406140a165657460747593907380737043607270627681608154318031a7987398539887938093549190419431) = box34449_1_gram11_run32 :=
  run_from_eq row34449Orientation.signs 8 25 0xa7627681a281a26182618790829086709270216076406140a165657460747593907380737043607270627681608154318031a7987398539887938093549190419431 box34449_1_gram11_run0_eq (run_from_eq row34449Orientation.signs 8 17 0xa7627681a281a26182618790829086709270216076406140a165657460747593907380737043607270627681608154318031 box34449_1_gram11_run8_eq (run_from_eq row34449Orientation.signs 8 9 0xa7627681a281a26182618790829086709270216076406140a1656574607475939073 box34449_1_gram11_run16_eq (run_from_eq row34449Orientation.signs 8 1 0xa7627681a281a26182618790829086709270 box34449_1_gram11_run24_eq (box34449_1_gram11_run32_eq))))

def box34449_1_gram11 : Tree 11 := .close 33 0xa7627681a281a26182618790829086709270216076406140a165657460747593907380737043607270627681608154318031a7987398539887938093549190419431
private theorem box34449_1_gram11_checked : box34449_1_gram11.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box34449_1_gram11_run (by decide +kernel)

private def box34449_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram10_right.bind (run row34449Orientation.signs 8 0x7062768160818031719487938093709394319031))).map Grid.toRows)
private def box34449_1_gram12_run0 : Option (Grid 11) := box34449_1_gram12_run0Rows.map Grid.ofRows
private theorem box34449_1_gram12_run0_eq : (box34449_1_gram10_right.bind (run row34449Orientation.signs 8 0x7062768160818031719487938093709394319031)) = box34449_1_gram12_run0 := by decide +kernel

private def box34449_1_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram12_run0.bind (run row34449Orientation.signs 2 0x70627681))).map Grid.toRows)
private def box34449_1_gram12_run8 : Option (Grid 11) := box34449_1_gram12_run8Rows.map Grid.ofRows
private theorem box34449_1_gram12_run8_eq : (box34449_1_gram12_run0.bind (run row34449Orientation.signs 2 0x70627681)) = box34449_1_gram12_run8 := by decide +kernel

private theorem box34449_1_gram12_run : box34449_1_gram10_right.bind (run row34449Orientation.signs 10 0x7062768160818031719487938093709394319031) = box34449_1_gram12_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x7062768160818031719487938093709394319031 box34449_1_gram12_run0_eq (box34449_1_gram12_run8_eq)

def box34449_1_gram12 : Tree 11 := .close 10 0x7062768160818031719487938093709394319031
private theorem box34449_1_gram12_checked : box34449_1_gram12.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box34449_1_gram12_run (by decide +kernel)

def box34449_1_gram10 : Tree 11 := .split 4 0xa985607285918195 3 9 (-115734942359049) box34449_1_gram11 box34449_1_gram12
private theorem box34449_1_gram10_checked : box34449_1_gram10.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box34449_1_gram10_run box34449_1_gram10_left_eq box34449_1_gram10_right_eq box34449_1_gram11_checked box34449_1_gram12_checked

def box34449_1_gram8 : Tree 11 := .split 3 0x857376818793 1 9 (65487321938682) box34449_1_gram9 box34449_1_gram10
private theorem box34449_1_gram8_checked : box34449_1_gram8.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box34449_1_gram8_run box34449_1_gram8_left_eq box34449_1_gram8_right_eq box34449_1_gram9_checked box34449_1_gram10_checked

def box34449_1_gram6 : Tree 11 := .split 1 0x9341 3 9 (-140064534354684) box34449_1_gram7 box34449_1_gram8
private theorem box34449_1_gram6_checked : box34449_1_gram6.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box34449_1_gram6_run box34449_1_gram6_left_eq box34449_1_gram6_right_eq box34449_1_gram7_checked box34449_1_gram8_checked

def box34449_1_gram2 : Tree 11 := .split 1 0x9083 1 9 (39569293513950) box34449_1_gram3 box34449_1_gram6
private theorem box34449_1_gram2_checked : box34449_1_gram2.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box34449_1_gram2_run box34449_1_gram2_left_eq box34449_1_gram2_right_eq box34449_1_gram3_checked box34449_1_gram6_checked

private def box34449_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram1_right.bind (run row34449Orientation.signs 7 0x9273507332707031719587937593))).map Grid.toRows)
private def box34449_1_gram13_run0 : Option (Grid 11) := box34449_1_gram13_run0Rows.map Grid.ofRows
private theorem box34449_1_gram13_run0_eq : (box34449_1_gram1_right.bind (run row34449Orientation.signs 7 0x9273507332707031719587937593)) = box34449_1_gram13_run0 := by decide +kernel

private theorem box34449_1_gram13_run : box34449_1_gram1_right.bind (run row34449Orientation.signs 7 0x9273507332707031719587937593) = box34449_1_gram13_run0 :=
  box34449_1_gram13_run0_eq

private def box34449_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram13_run0 0 0 1 9 (39569293513950) false).map Grid.toRows)
private def box34449_1_gram13_left : Option (Grid 11) := box34449_1_gram13_leftRows.map Grid.ofRows
private theorem box34449_1_gram13_left_eq : splitChild? row34449Orientation.signs box34449_1_gram13_run0 0 0 1 9 (39569293513950) false = box34449_1_gram13_left := by decide +kernel

private def box34449_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram13_run0 0 0 1 9 (39569293513950) true).map Grid.toRows)
private def box34449_1_gram13_right : Option (Grid 11) := box34449_1_gram13_rightRows.map Grid.ofRows
private theorem box34449_1_gram13_right_eq : splitChild? row34449Orientation.signs box34449_1_gram13_run0 0 0 1 9 (39569293513950) true = box34449_1_gram13_right := by decide +kernel

private def box34449_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram13_left.bind (run row34449Orientation.signs 8 0x31202196967476536591968196419431))).map Grid.toRows)
private def box34449_1_gram14_run0 : Option (Grid 11) := box34449_1_gram14_run0Rows.map Grid.ofRows
private theorem box34449_1_gram14_run0_eq : (box34449_1_gram13_left.bind (run row34449Orientation.signs 8 0x31202196967476536591968196419431)) = box34449_1_gram14_run0 := by decide +kernel

private theorem box34449_1_gram14_run : box34449_1_gram13_left.bind (run row34449Orientation.signs 8 0x31202196967476536591968196419431) = box34449_1_gram14_run0 :=
  box34449_1_gram14_run0_eq

def box34449_1_gram14 : Tree 11 := .close 8 0x31202196967476536591968196419431
private theorem box34449_1_gram14_checked : box34449_1_gram14.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box34449_1_gram14_run (by decide +kernel)

private def box34449_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram13_right.bind (run row34449Orientation.signs 8 0x90749073706276819031879190519431))).map Grid.toRows)
private def box34449_1_gram15_run0 : Option (Grid 11) := box34449_1_gram15_run0Rows.map Grid.ofRows
private theorem box34449_1_gram15_run0_eq : (box34449_1_gram13_right.bind (run row34449Orientation.signs 8 0x90749073706276819031879190519431)) = box34449_1_gram15_run0 := by decide +kernel

private theorem box34449_1_gram15_run : box34449_1_gram13_right.bind (run row34449Orientation.signs 8 0x90749073706276819031879190519431) = box34449_1_gram15_run0 :=
  box34449_1_gram15_run0_eq

def box34449_1_gram15 : Tree 11 := .close 8 0x90749073706276819031879190519431
private theorem box34449_1_gram15_checked : box34449_1_gram15.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box34449_1_gram15_run (by decide +kernel)

def box34449_1_gram13 : Tree 11 := .split 7 0x9273507332707031719587937593 1 9 (39569293513950) box34449_1_gram14 box34449_1_gram15
private theorem box34449_1_gram13_checked : box34449_1_gram13.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box34449_1_gram13_run box34449_1_gram13_left_eq box34449_1_gram13_right_eq box34449_1_gram14_checked box34449_1_gram15_checked

def box34449_1_gram1 : Tree 11 := .split 0 0x0 3 9 (-91405350363414) box34449_1_gram2 box34449_1_gram13
private theorem box34449_1_gram1_checked : box34449_1_gram1.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box34449_1_gram1_run box34449_1_gram1_left_eq box34449_1_gram1_right_eq box34449_1_gram2_checked box34449_1_gram13_checked

private theorem box34449_1_gram16_run : box34449_1_gram0_right.bind (run row34449Orientation.signs 0 0x0) = box34449_1_gram0_right :=
  run_from_zero row34449Orientation.signs 0 box34449_1_gram0_right

private def box34449_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram0_right 0 0 3 9 (-81025961691904) false).map Grid.toRows)
private def box34449_1_gram16_left : Option (Grid 11) := box34449_1_gram16_leftRows.map Grid.ofRows
private theorem box34449_1_gram16_left_eq : splitChild? row34449Orientation.signs box34449_1_gram0_right 0 0 3 9 (-81025961691904) false = box34449_1_gram16_left := by decide +kernel

private def box34449_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram0_right 0 0 3 9 (-81025961691904) true).map Grid.toRows)
private def box34449_1_gram16_right : Option (Grid 11) := box34449_1_gram16_rightRows.map Grid.ofRows
private theorem box34449_1_gram16_right_eq : splitChild? row34449Orientation.signs box34449_1_gram0_right 0 0 3 9 (-81025961691904) true = box34449_1_gram16_right := by decide +kernel

private def box34449_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram16_left.bind (run row34449Orientation.signs 1 0x9083))).map Grid.toRows)
private def box34449_1_gram17_run0 : Option (Grid 11) := box34449_1_gram17_run0Rows.map Grid.ofRows
private theorem box34449_1_gram17_run0_eq : (box34449_1_gram16_left.bind (run row34449Orientation.signs 1 0x9083)) = box34449_1_gram17_run0 := by decide +kernel

private theorem box34449_1_gram17_run : box34449_1_gram16_left.bind (run row34449Orientation.signs 1 0x9083) = box34449_1_gram17_run0 :=
  box34449_1_gram17_run0_eq

private def box34449_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram17_run0 0 0 1 9 (137204518209807) false).map Grid.toRows)
private def box34449_1_gram17_left : Option (Grid 11) := box34449_1_gram17_leftRows.map Grid.ofRows
private theorem box34449_1_gram17_left_eq : splitChild? row34449Orientation.signs box34449_1_gram17_run0 0 0 1 9 (137204518209807) false = box34449_1_gram17_left := by decide +kernel

private def box34449_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram17_run0 0 0 1 9 (137204518209807) true).map Grid.toRows)
private def box34449_1_gram17_right : Option (Grid 11) := box34449_1_gram17_rightRows.map Grid.ofRows
private theorem box34449_1_gram17_right_eq : splitChild? row34449Orientation.signs box34449_1_gram17_run0 0 0 1 9 (137204518209807) true = box34449_1_gram17_right := by decide +kernel

private def box34449_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram17_left.bind (run row34449Orientation.signs 1 0x9341))).map Grid.toRows)
private def box34449_1_gram18_run0 : Option (Grid 11) := box34449_1_gram18_run0Rows.map Grid.ofRows
private theorem box34449_1_gram18_run0_eq : (box34449_1_gram17_left.bind (run row34449Orientation.signs 1 0x9341)) = box34449_1_gram18_run0 := by decide +kernel

private theorem box34449_1_gram18_run : box34449_1_gram17_left.bind (run row34449Orientation.signs 1 0x9341) = box34449_1_gram18_run0 :=
  box34449_1_gram18_run0_eq

private def box34449_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram18_run0 0 0 3 9 (-119381363862376) false).map Grid.toRows)
private def box34449_1_gram18_left : Option (Grid 11) := box34449_1_gram18_leftRows.map Grid.ofRows
private theorem box34449_1_gram18_left_eq : splitChild? row34449Orientation.signs box34449_1_gram18_run0 0 0 3 9 (-119381363862376) false = box34449_1_gram18_left := by decide +kernel

private def box34449_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram18_run0 0 0 3 9 (-119381363862376) true).map Grid.toRows)
private def box34449_1_gram18_right : Option (Grid 11) := box34449_1_gram18_rightRows.map Grid.ofRows
private theorem box34449_1_gram18_right_eq : splitChild? row34449Orientation.signs box34449_1_gram18_run0 0 0 3 9 (-119381363862376) true = box34449_1_gram18_right := by decide +kernel

private def box34449_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram18_left.bind (run row34449Orientation.signs 8 0x847084608640861060748073607270627681608187908490947080437043706276816081904184909430739887938093908390419431))).map Grid.toRows)
private def box34449_1_gram19_run0 : Option (Grid 11) := box34449_1_gram19_run0Rows.map Grid.ofRows
private theorem box34449_1_gram19_run0_eq : (box34449_1_gram18_left.bind (run row34449Orientation.signs 8 0x847084608640861060748073607270627681608187908490947080437043706276816081904184909430739887938093908390419431)) = box34449_1_gram19_run0 := by decide +kernel

private def box34449_1_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram19_run0.bind (run row34449Orientation.signs 8 0x8470846086408610607480736072706276816081879084909470804370437062768160819041))).map Grid.toRows)
private def box34449_1_gram19_run8 : Option (Grid 11) := box34449_1_gram19_run8Rows.map Grid.ofRows
private theorem box34449_1_gram19_run8_eq : (box34449_1_gram19_run0.bind (run row34449Orientation.signs 8 0x8470846086408610607480736072706276816081879084909470804370437062768160819041)) = box34449_1_gram19_run8 := by decide +kernel

private def box34449_1_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram19_run8.bind (run row34449Orientation.signs 8 0x84708460864086106074807360727062768160818790))).map Grid.toRows)
private def box34449_1_gram19_run16 : Option (Grid 11) := box34449_1_gram19_run16Rows.map Grid.ofRows
private theorem box34449_1_gram19_run16_eq : (box34449_1_gram19_run8.bind (run row34449Orientation.signs 8 0x84708460864086106074807360727062768160818790)) = box34449_1_gram19_run16 := by decide +kernel

private def box34449_1_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram19_run16.bind (run row34449Orientation.signs 3 0x847084608640))).map Grid.toRows)
private def box34449_1_gram19_run24 : Option (Grid 11) := box34449_1_gram19_run24Rows.map Grid.ofRows
private theorem box34449_1_gram19_run24_eq : (box34449_1_gram19_run16.bind (run row34449Orientation.signs 3 0x847084608640)) = box34449_1_gram19_run24 := by decide +kernel

private theorem box34449_1_gram19_run : box34449_1_gram18_left.bind (run row34449Orientation.signs 27 0x847084608640861060748073607270627681608187908490947080437043706276816081904184909430739887938093908390419431) = box34449_1_gram19_run24 :=
  run_from_eq row34449Orientation.signs 8 19 0x847084608640861060748073607270627681608187908490947080437043706276816081904184909430739887938093908390419431 box34449_1_gram19_run0_eq (run_from_eq row34449Orientation.signs 8 11 0x8470846086408610607480736072706276816081879084909470804370437062768160819041 box34449_1_gram19_run8_eq (run_from_eq row34449Orientation.signs 8 3 0x84708460864086106074807360727062768160818790 box34449_1_gram19_run16_eq (box34449_1_gram19_run24_eq)))

def box34449_1_gram19 : Tree 11 := .close 27 0x847084608640861060748073607270627681608187908490947080437043706276816081904184909430739887938093908390419431
private theorem box34449_1_gram19_checked : box34449_1_gram19.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box34449_1_gram19_run (by decide +kernel)

private def box34449_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram18_right.bind (run row34449Orientation.signs 5 0x85736072768187937593))).map Grid.toRows)
private def box34449_1_gram20_run0 : Option (Grid 11) := box34449_1_gram20_run0Rows.map Grid.ofRows
private theorem box34449_1_gram20_run0_eq : (box34449_1_gram18_right.bind (run row34449Orientation.signs 5 0x85736072768187937593)) = box34449_1_gram20_run0 := by decide +kernel

private theorem box34449_1_gram20_run : box34449_1_gram18_right.bind (run row34449Orientation.signs 5 0x85736072768187937593) = box34449_1_gram20_run0 :=
  box34449_1_gram20_run0_eq

private def box34449_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram20_run0 0 0 1 9 (114304934286610) false).map Grid.toRows)
private def box34449_1_gram20_left : Option (Grid 11) := box34449_1_gram20_leftRows.map Grid.ofRows
private theorem box34449_1_gram20_left_eq : splitChild? row34449Orientation.signs box34449_1_gram20_run0 0 0 1 9 (114304934286610) false = box34449_1_gram20_left := by decide +kernel

private def box34449_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram20_run0 0 0 1 9 (114304934286610) true).map Grid.toRows)
private def box34449_1_gram20_right : Option (Grid 11) := box34449_1_gram20_rightRows.map Grid.ofRows
private theorem box34449_1_gram20_right_eq : splitChild? row34449Orientation.signs box34449_1_gram20_run0 0 0 1 9 (114304934286610) true = box34449_1_gram20_right := by decide +kernel

private def box34449_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram20_left.bind (run row34449Orientation.signs 8 0x864086108410607480736072706286a176816081803186a58195a165657480938591549190419431))).map Grid.toRows)
private def box34449_1_gram21_run0 : Option (Grid 11) := box34449_1_gram21_run0Rows.map Grid.ofRows
private theorem box34449_1_gram21_run0_eq : (box34449_1_gram20_left.bind (run row34449Orientation.signs 8 0x864086108410607480736072706286a176816081803186a58195a165657480938591549190419431)) = box34449_1_gram21_run0 := by decide +kernel

private def box34449_1_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram21_run0.bind (run row34449Orientation.signs 8 0x864086108410607480736072706286a176816081803186a5))).map Grid.toRows)
private def box34449_1_gram21_run8 : Option (Grid 11) := box34449_1_gram21_run8Rows.map Grid.ofRows
private theorem box34449_1_gram21_run8_eq : (box34449_1_gram21_run0.bind (run row34449Orientation.signs 8 0x864086108410607480736072706286a176816081803186a5)) = box34449_1_gram21_run8 := by decide +kernel

private def box34449_1_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram21_run8.bind (run row34449Orientation.signs 4 0x8640861084106074))).map Grid.toRows)
private def box34449_1_gram21_run16 : Option (Grid 11) := box34449_1_gram21_run16Rows.map Grid.ofRows
private theorem box34449_1_gram21_run16_eq : (box34449_1_gram21_run8.bind (run row34449Orientation.signs 4 0x8640861084106074)) = box34449_1_gram21_run16 := by decide +kernel

private theorem box34449_1_gram21_run : box34449_1_gram20_left.bind (run row34449Orientation.signs 20 0x864086108410607480736072706286a176816081803186a58195a165657480938591549190419431) = box34449_1_gram21_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x864086108410607480736072706286a176816081803186a58195a165657480938591549190419431 box34449_1_gram21_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x864086108410607480736072706286a176816081803186a5 box34449_1_gram21_run8_eq (box34449_1_gram21_run16_eq))

def box34449_1_gram21 : Tree 11 := .close 20 0x864086108410607480736072706286a176816081803186a58195a165657480938591549190419431
private theorem box34449_1_gram21_checked : box34449_1_gram21.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box34449_1_gram21_run (by decide +kernel)

private def box34449_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram20_right.bind (run row34449Orientation.signs 8 0x70646072706276816081803186a58195657480935491945194319031))).map Grid.toRows)
private def box34449_1_gram22_run0 : Option (Grid 11) := box34449_1_gram22_run0Rows.map Grid.ofRows
private theorem box34449_1_gram22_run0_eq : (box34449_1_gram20_right.bind (run row34449Orientation.signs 8 0x70646072706276816081803186a58195657480935491945194319031)) = box34449_1_gram22_run0 := by decide +kernel

private def box34449_1_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram22_run0.bind (run row34449Orientation.signs 6 0x706460727062768160818031))).map Grid.toRows)
private def box34449_1_gram22_run8 : Option (Grid 11) := box34449_1_gram22_run8Rows.map Grid.ofRows
private theorem box34449_1_gram22_run8_eq : (box34449_1_gram22_run0.bind (run row34449Orientation.signs 6 0x706460727062768160818031)) = box34449_1_gram22_run8 := by decide +kernel

private theorem box34449_1_gram22_run : box34449_1_gram20_right.bind (run row34449Orientation.signs 14 0x70646072706276816081803186a58195657480935491945194319031) = box34449_1_gram22_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x70646072706276816081803186a58195657480935491945194319031 box34449_1_gram22_run0_eq (box34449_1_gram22_run8_eq)

def box34449_1_gram22 : Tree 11 := .close 14 0x70646072706276816081803186a58195657480935491945194319031
private theorem box34449_1_gram22_checked : box34449_1_gram22.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box34449_1_gram22_run (by decide +kernel)

def box34449_1_gram20 : Tree 11 := .split 5 0x85736072768187937593 1 9 (114304934286610) box34449_1_gram21 box34449_1_gram22
private theorem box34449_1_gram20_checked : box34449_1_gram20.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box34449_1_gram20_run box34449_1_gram20_left_eq box34449_1_gram20_right_eq box34449_1_gram21_checked box34449_1_gram22_checked

def box34449_1_gram18 : Tree 11 := .split 1 0x9341 3 9 (-119381363862376) box34449_1_gram19 box34449_1_gram20
private theorem box34449_1_gram18_checked : box34449_1_gram18.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box34449_1_gram18_run box34449_1_gram18_left_eq box34449_1_gram18_right_eq box34449_1_gram19_checked box34449_1_gram20_checked

private def box34449_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram17_right.bind (run row34449Orientation.signs 8 0x706276816081714070948793809390439451935190419431))).map Grid.toRows)
private def box34449_1_gram23_run0 : Option (Grid 11) := box34449_1_gram23_run0Rows.map Grid.ofRows
private theorem box34449_1_gram23_run0_eq : (box34449_1_gram17_right.bind (run row34449Orientation.signs 8 0x706276816081714070948793809390439451935190419431)) = box34449_1_gram23_run0 := by decide +kernel

private def box34449_1_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram23_run0.bind (run row34449Orientation.signs 4 0x7062768160817140))).map Grid.toRows)
private def box34449_1_gram23_run8 : Option (Grid 11) := box34449_1_gram23_run8Rows.map Grid.ofRows
private theorem box34449_1_gram23_run8_eq : (box34449_1_gram23_run0.bind (run row34449Orientation.signs 4 0x7062768160817140)) = box34449_1_gram23_run8 := by decide +kernel

private theorem box34449_1_gram23_run : box34449_1_gram17_right.bind (run row34449Orientation.signs 12 0x706276816081714070948793809390439451935190419431) = box34449_1_gram23_run8 :=
  run_from_eq row34449Orientation.signs 8 4 0x706276816081714070948793809390439451935190419431 box34449_1_gram23_run0_eq (box34449_1_gram23_run8_eq)

def box34449_1_gram23 : Tree 11 := .close 12 0x706276816081714070948793809390439451935190419431
private theorem box34449_1_gram23_checked : box34449_1_gram23.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box34449_1_gram23_run (by decide +kernel)

def box34449_1_gram17 : Tree 11 := .split 1 0x9083 1 9 (137204518209807) box34449_1_gram18 box34449_1_gram23
private theorem box34449_1_gram17_checked : box34449_1_gram17.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box34449_1_gram17_run box34449_1_gram17_left_eq box34449_1_gram17_right_eq box34449_1_gram18_checked box34449_1_gram23_checked

private def box34449_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram16_right.bind (run row34449Orientation.signs 4 0x5073715387937593))).map Grid.toRows)
private def box34449_1_gram24_run0 : Option (Grid 11) := box34449_1_gram24_run0Rows.map Grid.ofRows
private theorem box34449_1_gram24_run0_eq : (box34449_1_gram16_right.bind (run row34449Orientation.signs 4 0x5073715387937593)) = box34449_1_gram24_run0 := by decide +kernel

private theorem box34449_1_gram24_run : box34449_1_gram16_right.bind (run row34449Orientation.signs 4 0x5073715387937593) = box34449_1_gram24_run0 :=
  box34449_1_gram24_run0_eq

private def box34449_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram24_run0 0 0 1 9 (143241407212878) false).map Grid.toRows)
private def box34449_1_gram24_left : Option (Grid 11) := box34449_1_gram24_leftRows.map Grid.ofRows
private theorem box34449_1_gram24_left_eq : splitChild? row34449Orientation.signs box34449_1_gram24_run0 0 0 1 9 (143241407212878) false = box34449_1_gram24_left := by decide +kernel

private def box34449_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram24_run0 0 0 1 9 (143241407212878) true).map Grid.toRows)
private def box34449_1_gram24_right : Option (Grid 11) := box34449_1_gram24_rightRows.map Grid.ofRows
private theorem box34449_1_gram24_right_eq : splitChild? row34449Orientation.signs box34449_1_gram24_run0 0 0 1 9 (143241407212878) true = box34449_1_gram24_right := by decide +kernel

private def box34449_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram24_left.bind (run row34449Orientation.signs 2 0x71959051))).map Grid.toRows)
private def box34449_1_gram25_run0 : Option (Grid 11) := box34449_1_gram25_run0Rows.map Grid.ofRows
private theorem box34449_1_gram25_run0_eq : (box34449_1_gram24_left.bind (run row34449Orientation.signs 2 0x71959051)) = box34449_1_gram25_run0 := by decide +kernel

private theorem box34449_1_gram25_run : box34449_1_gram24_left.bind (run row34449Orientation.signs 2 0x71959051) = box34449_1_gram25_run0 :=
  box34449_1_gram25_run0_eq

private def box34449_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram25_run0 0 0 3 9 (-34379599178195) false).map Grid.toRows)
private def box34449_1_gram25_left : Option (Grid 11) := box34449_1_gram25_leftRows.map Grid.ofRows
private theorem box34449_1_gram25_left_eq : splitChild? row34449Orientation.signs box34449_1_gram25_run0 0 0 3 9 (-34379599178195) false = box34449_1_gram25_left := by decide +kernel

private def box34449_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram25_run0 0 0 3 9 (-34379599178195) true).map Grid.toRows)
private def box34449_1_gram25_right : Option (Grid 11) := box34449_1_gram25_rightRows.map Grid.ofRows
private theorem box34449_1_gram25_right_eq : splitChild? row34449Orientation.signs box34449_1_gram25_run0 0 0 3 9 (-34379599178195) true = box34449_1_gram25_right := by decide +kernel

private def box34449_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram25_left.bind (run row34449Orientation.signs 3 0x857376818793))).map Grid.toRows)
private def box34449_1_gram26_run0 : Option (Grid 11) := box34449_1_gram26_run0Rows.map Grid.ofRows
private theorem box34449_1_gram26_run0_eq : (box34449_1_gram25_left.bind (run row34449Orientation.signs 3 0x857376818793)) = box34449_1_gram26_run0 := by decide +kernel

private theorem box34449_1_gram26_run : box34449_1_gram25_left.bind (run row34449Orientation.signs 3 0x857376818793) = box34449_1_gram26_run0 :=
  box34449_1_gram26_run0_eq

private def box34449_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram26_run0 0 0 1 9 (117323378788146) false).map Grid.toRows)
private def box34449_1_gram26_left : Option (Grid 11) := box34449_1_gram26_leftRows.map Grid.ofRows
private theorem box34449_1_gram26_left_eq : splitChild? row34449Orientation.signs box34449_1_gram26_run0 0 0 1 9 (117323378788146) false = box34449_1_gram26_left := by decide +kernel

private def box34449_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram26_run0 0 0 1 9 (117323378788146) true).map Grid.toRows)
private def box34449_1_gram26_right : Option (Grid 11) := box34449_1_gram26_rightRows.map Grid.ofRows
private theorem box34449_1_gram26_right_eq : splitChild? row34449Orientation.signs box34449_1_gram26_run0 0 0 1 9 (117323378788146) true = box34449_1_gram26_right := by decide +kernel

private def box34449_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram26_left.bind (run row34449Orientation.signs 8 0x9640941096a886a5a9859074706490736072706285916591a9817681867196a581957195a98596747093859194319031))).map Grid.toRows)
private def box34449_1_gram27_run0 : Option (Grid 11) := box34449_1_gram27_run0Rows.map Grid.ofRows
private theorem box34449_1_gram27_run0_eq : (box34449_1_gram26_left.bind (run row34449Orientation.signs 8 0x9640941096a886a5a9859074706490736072706285916591a9817681867196a581957195a98596747093859194319031)) = box34449_1_gram27_run0 := by decide +kernel

private def box34449_1_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram27_run0.bind (run row34449Orientation.signs 8 0x9640941096a886a5a9859074706490736072706285916591a9817681867196a5))).map Grid.toRows)
private def box34449_1_gram27_run8 : Option (Grid 11) := box34449_1_gram27_run8Rows.map Grid.ofRows
private theorem box34449_1_gram27_run8_eq : (box34449_1_gram27_run0.bind (run row34449Orientation.signs 8 0x9640941096a886a5a9859074706490736072706285916591a9817681867196a5)) = box34449_1_gram27_run8 := by decide +kernel

private def box34449_1_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram27_run8.bind (run row34449Orientation.signs 8 0x9640941096a886a5a985907470649073))).map Grid.toRows)
private def box34449_1_gram27_run16 : Option (Grid 11) := box34449_1_gram27_run16Rows.map Grid.ofRows
private theorem box34449_1_gram27_run16_eq : (box34449_1_gram27_run8.bind (run row34449Orientation.signs 8 0x9640941096a886a5a985907470649073)) = box34449_1_gram27_run16 := by decide +kernel

private theorem box34449_1_gram27_run : box34449_1_gram26_left.bind (run row34449Orientation.signs 24 0x9640941096a886a5a9859074706490736072706285916591a9817681867196a581957195a98596747093859194319031) = box34449_1_gram27_run16 :=
  run_from_eq row34449Orientation.signs 8 16 0x9640941096a886a5a9859074706490736072706285916591a9817681867196a581957195a98596747093859194319031 box34449_1_gram27_run0_eq (run_from_eq row34449Orientation.signs 8 8 0x9640941096a886a5a9859074706490736072706285916591a9817681867196a5 box34449_1_gram27_run8_eq (box34449_1_gram27_run16_eq))

def box34449_1_gram27 : Tree 11 := .close 24 0x9640941096a886a5a9859074706490736072706285916591a9817681867196a581957195a98596747093859194319031
private theorem box34449_1_gram27_checked : box34449_1_gram27.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box34449_1_gram27_run (by decide +kernel)

private def box34449_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram26_right.bind (run row34449Orientation.signs 8 0x706276816081607286a1a1958195705480935491a9819451905194319031))).map Grid.toRows)
private def box34449_1_gram28_run0 : Option (Grid 11) := box34449_1_gram28_run0Rows.map Grid.ofRows
private theorem box34449_1_gram28_run0_eq : (box34449_1_gram26_right.bind (run row34449Orientation.signs 8 0x706276816081607286a1a1958195705480935491a9819451905194319031)) = box34449_1_gram28_run0 := by decide +kernel

private def box34449_1_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram28_run0.bind (run row34449Orientation.signs 7 0x706276816081607286a1a1958195))).map Grid.toRows)
private def box34449_1_gram28_run8 : Option (Grid 11) := box34449_1_gram28_run8Rows.map Grid.ofRows
private theorem box34449_1_gram28_run8_eq : (box34449_1_gram28_run0.bind (run row34449Orientation.signs 7 0x706276816081607286a1a1958195)) = box34449_1_gram28_run8 := by decide +kernel

private theorem box34449_1_gram28_run : box34449_1_gram26_right.bind (run row34449Orientation.signs 15 0x706276816081607286a1a1958195705480935491a9819451905194319031) = box34449_1_gram28_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0x706276816081607286a1a1958195705480935491a9819451905194319031 box34449_1_gram28_run0_eq (box34449_1_gram28_run8_eq)

def box34449_1_gram28 : Tree 11 := .close 15 0x706276816081607286a1a1958195705480935491a9819451905194319031
private theorem box34449_1_gram28_checked : box34449_1_gram28.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box34449_1_gram28_run (by decide +kernel)

def box34449_1_gram26 : Tree 11 := .split 3 0x857376818793 1 9 (117323378788146) box34449_1_gram27 box34449_1_gram28
private theorem box34449_1_gram26_checked : box34449_1_gram26.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram25_left = true :=
  Tree.checkToFrom_split_eq box34449_1_gram26_run box34449_1_gram26_left_eq box34449_1_gram26_right_eq box34449_1_gram27_checked box34449_1_gram28_checked

private def box34449_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram25_right.bind (run row34449Orientation.signs 8 0x9431947094309130931090747093907394319031))).map Grid.toRows)
private def box34449_1_gram29_run0 : Option (Grid 11) := box34449_1_gram29_run0Rows.map Grid.ofRows
private theorem box34449_1_gram29_run0_eq : (box34449_1_gram25_right.bind (run row34449Orientation.signs 8 0x9431947094309130931090747093907394319031)) = box34449_1_gram29_run0 := by decide +kernel

private def box34449_1_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram29_run0.bind (run row34449Orientation.signs 2 0x94319470))).map Grid.toRows)
private def box34449_1_gram29_run8 : Option (Grid 11) := box34449_1_gram29_run8Rows.map Grid.ofRows
private theorem box34449_1_gram29_run8_eq : (box34449_1_gram29_run0.bind (run row34449Orientation.signs 2 0x94319470)) = box34449_1_gram29_run8 := by decide +kernel

private theorem box34449_1_gram29_run : box34449_1_gram25_right.bind (run row34449Orientation.signs 10 0x9431947094309130931090747093907394319031) = box34449_1_gram29_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x9431947094309130931090747093907394319031 box34449_1_gram29_run0_eq (box34449_1_gram29_run8_eq)

def box34449_1_gram29 : Tree 11 := .close 10 0x9431947094309130931090747093907394319031
private theorem box34449_1_gram29_checked : box34449_1_gram29.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box34449_1_gram29_run (by decide +kernel)

def box34449_1_gram25 : Tree 11 := .split 2 0x71959051 3 9 (-34379599178195) box34449_1_gram26 box34449_1_gram29
private theorem box34449_1_gram25_checked : box34449_1_gram25.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box34449_1_gram25_run box34449_1_gram25_left_eq box34449_1_gram25_right_eq box34449_1_gram26_checked box34449_1_gram29_checked

private def box34449_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram24_right.bind (run row34449Orientation.signs 8 0x6072768186a1a195a981a195a981705454919451))).map Grid.toRows)
private def box34449_1_gram30_run0 : Option (Grid 11) := box34449_1_gram30_run0Rows.map Grid.ofRows
private theorem box34449_1_gram30_run0_eq : (box34449_1_gram24_right.bind (run row34449Orientation.signs 8 0x6072768186a1a195a981a195a981705454919451)) = box34449_1_gram30_run0 := by decide +kernel

private def box34449_1_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram30_run0.bind (run row34449Orientation.signs 2 0x60727681))).map Grid.toRows)
private def box34449_1_gram30_run8 : Option (Grid 11) := box34449_1_gram30_run8Rows.map Grid.ofRows
private theorem box34449_1_gram30_run8_eq : (box34449_1_gram30_run0.bind (run row34449Orientation.signs 2 0x60727681)) = box34449_1_gram30_run8 := by decide +kernel

private theorem box34449_1_gram30_run : box34449_1_gram24_right.bind (run row34449Orientation.signs 10 0x6072768186a1a195a981a195a981705454919451) = box34449_1_gram30_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x6072768186a1a195a981a195a981705454919451 box34449_1_gram30_run0_eq (box34449_1_gram30_run8_eq)

private def box34449_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram30_run8 0 0 3 9 (-34379599178195) false).map Grid.toRows)
private def box34449_1_gram30_left : Option (Grid 11) := box34449_1_gram30_leftRows.map Grid.ofRows
private theorem box34449_1_gram30_left_eq : splitChild? row34449Orientation.signs box34449_1_gram30_run8 0 0 3 9 (-34379599178195) false = box34449_1_gram30_left := by decide +kernel

private def box34449_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_1_gram30_run8 0 0 3 9 (-34379599178195) true).map Grid.toRows)
private def box34449_1_gram30_right : Option (Grid 11) := box34449_1_gram30_rightRows.map Grid.ofRows
private theorem box34449_1_gram30_right_eq : splitChild? row34449Orientation.signs box34449_1_gram30_run8 0 0 3 9 (-34379599178195) true = box34449_1_gram30_right := by decide +kernel

private def box34449_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram30_left.bind (run row34449Orientation.signs 8 0x7062768160817054879380939043549190419431))).map Grid.toRows)
private def box34449_1_gram31_run0 : Option (Grid 11) := box34449_1_gram31_run0Rows.map Grid.ofRows
private theorem box34449_1_gram31_run0_eq : (box34449_1_gram30_left.bind (run row34449Orientation.signs 8 0x7062768160817054879380939043549190419431)) = box34449_1_gram31_run0 := by decide +kernel

private def box34449_1_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram31_run0.bind (run row34449Orientation.signs 2 0x70627681))).map Grid.toRows)
private def box34449_1_gram31_run8 : Option (Grid 11) := box34449_1_gram31_run8Rows.map Grid.ofRows
private theorem box34449_1_gram31_run8_eq : (box34449_1_gram31_run0.bind (run row34449Orientation.signs 2 0x70627681)) = box34449_1_gram31_run8 := by decide +kernel

private theorem box34449_1_gram31_run : box34449_1_gram30_left.bind (run row34449Orientation.signs 10 0x7062768160817054879380939043549190419431) = box34449_1_gram31_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x7062768160817054879380939043549190419431 box34449_1_gram31_run0_eq (box34449_1_gram31_run8_eq)

def box34449_1_gram31 : Tree 11 := .close 10 0x7062768160817054879380939043549190419431
private theorem box34449_1_gram31_checked : box34449_1_gram31.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box34449_1_gram31_run (by decide +kernel)

private def box34449_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_1_gram30_right.bind (run row34449Orientation.signs 8 0x60746072706276817154705487937593))).map Grid.toRows)
private def box34449_1_gram32_run0 : Option (Grid 11) := box34449_1_gram32_run0Rows.map Grid.ofRows
private theorem box34449_1_gram32_run0_eq : (box34449_1_gram30_right.bind (run row34449Orientation.signs 8 0x60746072706276817154705487937593)) = box34449_1_gram32_run0 := by decide +kernel

private theorem box34449_1_gram32_run : box34449_1_gram30_right.bind (run row34449Orientation.signs 8 0x60746072706276817154705487937593) = box34449_1_gram32_run0 :=
  box34449_1_gram32_run0_eq

def box34449_1_gram32 : Tree 11 := .close 8 0x60746072706276817154705487937593
private theorem box34449_1_gram32_checked : box34449_1_gram32.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box34449_1_gram32_run (by decide +kernel)

def box34449_1_gram30 : Tree 11 := .split 10 0x6072768186a1a195a981a195a981705454919451 3 9 (-34379599178195) box34449_1_gram31 box34449_1_gram32
private theorem box34449_1_gram30_checked : box34449_1_gram30.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box34449_1_gram30_run box34449_1_gram30_left_eq box34449_1_gram30_right_eq box34449_1_gram31_checked box34449_1_gram32_checked

def box34449_1_gram24 : Tree 11 := .split 4 0x5073715387937593 1 9 (143241407212878) box34449_1_gram25 box34449_1_gram30
private theorem box34449_1_gram24_checked : box34449_1_gram24.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box34449_1_gram24_run box34449_1_gram24_left_eq box34449_1_gram24_right_eq box34449_1_gram25_checked box34449_1_gram30_checked

def box34449_1_gram16 : Tree 11 := .split 0 0x0 3 9 (-81025961691904) box34449_1_gram17 box34449_1_gram24
private theorem box34449_1_gram16_checked : box34449_1_gram16.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box34449_1_gram16_run box34449_1_gram16_left_eq box34449_1_gram16_right_eq box34449_1_gram17_checked box34449_1_gram24_checked

def box34449_1_gram0 : Tree 11 := .split 7 0x70323210a1657043604121303210 1 9 (91405350363414) box34449_1_gram1 box34449_1_gram16
private theorem box34449_1_gram0_checked : box34449_1_gram0.checkToFrom row34449Orientation.signs (fun _ => false) box34449_1_start = true :=
  Tree.checkToFrom_split_eq box34449_1_gram0_run box34449_1_gram0_left_eq box34449_1_gram0_right_eq box34449_1_gram1_checked box34449_1_gram16_checked

def box34449_1 : CoherenceTree 11 := .box box34449_1_gram0

theorem box34449_1_checked : box34449_1.withAngles row34449Pattern row34449Orientation.signs row34449Cuts
    (fun _ _ => false) (194647598996347, 195077464062342) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34449Pattern) (s := row34449Orientation.signs) (cuts := row34449Cuts)
    (finish := (fun _ _ => false)) (b := (194647598996347, 195077464062342)) (t := box34449_1_gram0)
    box34449_1_start_eq box34449_1_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
