module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

/-! # Gram checks for row 36647 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_1_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram230_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_1_gram231_run0 : Option (Grid 11) := box36647_1_gram231_run0Rows.map Grid.ofRows
private theorem box36647_1_gram231_run0_eq : (box36647_1_gram230_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_1_gram231_run0 := by decide +kernel

private theorem box36647_1_gram231_run : box36647_1_gram230_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_1_gram231_run0 :=
  box36647_1_gram231_run0_eq

private def box36647_1_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram231_run0 0 0 4 6 (-143241407212878) false).map Grid.toRows)
private def box36647_1_gram231_left : Option (Grid 11) := box36647_1_gram231_leftRows.map Grid.ofRows
private theorem box36647_1_gram231_left_eq : splitChild? row36647Orientation.signs box36647_1_gram231_run0 0 0 4 6 (-143241407212878) false = box36647_1_gram231_left := by decide +kernel

private def box36647_1_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram231_run0 0 0 4 6 (-143241407212878) true).map Grid.toRows)
private def box36647_1_gram231_right : Option (Grid 11) := box36647_1_gram231_rightRows.map Grid.ofRows
private theorem box36647_1_gram231_right_eq : splitChild? row36647Orientation.signs box36647_1_gram231_run0 0 0 4 6 (-143241407212878) true = box36647_1_gram231_right := by decide +kernel

private def box36647_1_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram231_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
private def box36647_1_gram232_run0 : Option (Grid 11) := box36647_1_gram232_run0Rows.map Grid.ofRows
private theorem box36647_1_gram232_run0_eq : (box36647_1_gram231_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_1_gram232_run0 := by decide +kernel

private theorem box36647_1_gram232_run : box36647_1_gram231_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_1_gram232_run0 :=
  box36647_1_gram232_run0_eq

private def box36647_1_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram232_run0 0 0 5 6 (39569293513950) false).map Grid.toRows)
private def box36647_1_gram232_left : Option (Grid 11) := box36647_1_gram232_leftRows.map Grid.ofRows
private theorem box36647_1_gram232_left_eq : splitChild? row36647Orientation.signs box36647_1_gram232_run0 0 0 5 6 (39569293513950) false = box36647_1_gram232_left := by decide +kernel

private def box36647_1_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram232_run0 0 0 5 6 (39569293513950) true).map Grid.toRows)
private def box36647_1_gram232_right : Option (Grid 11) := box36647_1_gram232_rightRows.map Grid.ofRows
private theorem box36647_1_gram232_right_eq : splitChild? row36647Orientation.signs box36647_1_gram232_run0 0 0 5 6 (39569293513950) true = box36647_1_gram232_right := by decide +kernel

private def box36647_1_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram232_left.bind (run row36647Orientation.signs 5 0x65a2a26565a261a5a265))).map Grid.toRows)
private def box36647_1_gram233_run0 : Option (Grid 11) := box36647_1_gram233_run0Rows.map Grid.ofRows
private theorem box36647_1_gram233_run0_eq : (box36647_1_gram232_left.bind (run row36647Orientation.signs 5 0x65a2a26565a261a5a265)) = box36647_1_gram233_run0 := by decide +kernel

private theorem box36647_1_gram233_run : box36647_1_gram232_left.bind (run row36647Orientation.signs 5 0x65a2a26565a261a5a265) = box36647_1_gram233_run0 :=
  box36647_1_gram233_run0_eq

private def box36647_1_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram233_run0 0 0 4 5 (117323378788146) false).map Grid.toRows)
private def box36647_1_gram233_left : Option (Grid 11) := box36647_1_gram233_leftRows.map Grid.ofRows
private theorem box36647_1_gram233_left_eq : splitChild? row36647Orientation.signs box36647_1_gram233_run0 0 0 4 5 (117323378788146) false = box36647_1_gram233_left := by decide +kernel

private def box36647_1_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram233_run0 0 0 4 5 (117323378788146) true).map Grid.toRows)
private def box36647_1_gram233_right : Option (Grid 11) := box36647_1_gram233_rightRows.map Grid.ofRows
private theorem box36647_1_gram233_right_eq : splitChild? row36647Orientation.signs box36647_1_gram233_run0 0 0 4 5 (117323378788146) true = box36647_1_gram233_right := by decide +kernel

private def box36647_1_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram233_left.bind (run row36647Orientation.signs 5 0x65416154619491549564))).map Grid.toRows)
private def box36647_1_gram234_run0 : Option (Grid 11) := box36647_1_gram234_run0Rows.map Grid.ofRows
private theorem box36647_1_gram234_run0_eq : (box36647_1_gram233_left.bind (run row36647Orientation.signs 5 0x65416154619491549564)) = box36647_1_gram234_run0 := by decide +kernel

private theorem box36647_1_gram234_run : box36647_1_gram233_left.bind (run row36647Orientation.signs 5 0x65416154619491549564) = box36647_1_gram234_run0 :=
  box36647_1_gram234_run0_eq

def box36647_1_gram234 : Tree 11 := .close 5 0x65416154619491549564
private theorem box36647_1_gram234_checked : box36647_1_gram234.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram233_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram234_run (by decide +kernel)

private def box36647_1_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram233_right.bind (run row36647Orientation.signs 4 0x9154a06260525041))).map Grid.toRows)
private def box36647_1_gram235_run0 : Option (Grid 11) := box36647_1_gram235_run0Rows.map Grid.ofRows
private theorem box36647_1_gram235_run0_eq : (box36647_1_gram233_right.bind (run row36647Orientation.signs 4 0x9154a06260525041)) = box36647_1_gram235_run0 := by decide +kernel

private theorem box36647_1_gram235_run : box36647_1_gram233_right.bind (run row36647Orientation.signs 4 0x9154a06260525041) = box36647_1_gram235_run0 :=
  box36647_1_gram235_run0_eq

private def box36647_1_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram235_run0 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram235_left : Option (Grid 11) := box36647_1_gram235_leftRows.map Grid.ofRows
private theorem box36647_1_gram235_left_eq : splitChild? row36647Orientation.signs box36647_1_gram235_run0 0 0 4 6 (-169159435637610) false = box36647_1_gram235_left := by decide +kernel

private def box36647_1_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram235_run0 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram235_right : Option (Grid 11) := box36647_1_gram235_rightRows.map Grid.ofRows
private theorem box36647_1_gram235_right_eq : splitChild? row36647Orientation.signs box36647_1_gram235_run0 0 0 4 6 (-169159435637610) true = box36647_1_gram235_right := by decide +kernel

private def box36647_1_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram235_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1405174925042425121a992a64265a96482a642a6a496a4658694))).map Grid.toRows)
private def box36647_1_gram236_run0 : Option (Grid 11) := box36647_1_gram236_run0Rows.map Grid.ofRows
private theorem box36647_1_gram236_run0_eq : (box36647_1_gram235_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1405174925042425121a992a64265a96482a642a6a496a4658694)) = box36647_1_gram236_run0 := by decide +kernel

private def box36647_1_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram236_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1405174925042425121a9))).map Grid.toRows)
private def box36647_1_gram236_run8 : Option (Grid 11) := box36647_1_gram236_run8Rows.map Grid.ofRows
private theorem box36647_1_gram236_run8_eq : (box36647_1_gram236_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1405174925042425121a9)) = box36647_1_gram236_run8 := by decide +kernel

private def box36647_1_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram236_run8.bind (run row36647Orientation.signs 4 0x40a8a08480738742))).map Grid.toRows)
private def box36647_1_gram236_run16 : Option (Grid 11) := box36647_1_gram236_run16Rows.map Grid.ofRows
private theorem box36647_1_gram236_run16_eq : (box36647_1_gram236_run8.bind (run row36647Orientation.signs 4 0x40a8a08480738742)) = box36647_1_gram236_run16 := by decide +kernel

private theorem box36647_1_gram236_run : box36647_1_gram235_left.bind (run row36647Orientation.signs 20 0x40a8a08480738742a042704240a1405174925042425121a992a64265a96482a642a6a496a4658694) = box36647_1_gram236_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x40a8a08480738742a042704240a1405174925042425121a992a64265a96482a642a6a496a4658694 box36647_1_gram236_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a08480738742a042704240a1405174925042425121a9 box36647_1_gram236_run8_eq (box36647_1_gram236_run16_eq))

def box36647_1_gram236 : Tree 11 := .close 20 0x40a8a08480738742a042704240a1405174925042425121a992a64265a96482a642a6a496a4658694
private theorem box36647_1_gram236_checked : box36647_1_gram236.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram235_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram236_run (by decide +kernel)

private def box36647_1_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram235_right.bind (run row36647Orientation.signs 2 0x61946154))).map Grid.toRows)
private def box36647_1_gram237_run0 : Option (Grid 11) := box36647_1_gram237_run0Rows.map Grid.ofRows
private theorem box36647_1_gram237_run0_eq : (box36647_1_gram235_right.bind (run row36647Orientation.signs 2 0x61946154)) = box36647_1_gram237_run0 := by decide +kernel

private theorem box36647_1_gram237_run : box36647_1_gram235_right.bind (run row36647Orientation.signs 2 0x61946154) = box36647_1_gram237_run0 :=
  box36647_1_gram237_run0_eq

def box36647_1_gram237 : Tree 11 := .close 2 0x61946154
private theorem box36647_1_gram237_checked : box36647_1_gram237.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram235_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram237_run (by decide +kernel)

def box36647_1_gram235 : Tree 11 := .split 4 0x9154a06260525041 4 6 (-169159435637610) box36647_1_gram236 box36647_1_gram237
private theorem box36647_1_gram235_checked : box36647_1_gram235.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram233_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram235_run box36647_1_gram235_left_eq box36647_1_gram235_right_eq box36647_1_gram236_checked box36647_1_gram237_checked

def box36647_1_gram233 : Tree 11 := .split 5 0x65a2a26565a261a5a265 4 5 (117323378788146) box36647_1_gram234 box36647_1_gram235
private theorem box36647_1_gram233_checked : box36647_1_gram233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram232_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram233_run box36647_1_gram233_left_eq box36647_1_gram233_right_eq box36647_1_gram234_checked box36647_1_gram235_checked

private def box36647_1_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram232_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_1_gram238_run0 : Option (Grid 11) := box36647_1_gram238_run0Rows.map Grid.ofRows
private theorem box36647_1_gram238_run0_eq : (box36647_1_gram232_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_1_gram238_run0 := by decide +kernel

private theorem box36647_1_gram238_run : box36647_1_gram232_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_1_gram238_run0 :=
  box36647_1_gram238_run0_eq

private def box36647_1_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram238_run0 0 0 4 5 (117323378788146) false).map Grid.toRows)
private def box36647_1_gram238_left : Option (Grid 11) := box36647_1_gram238_leftRows.map Grid.ofRows
private theorem box36647_1_gram238_left_eq : splitChild? row36647Orientation.signs box36647_1_gram238_run0 0 0 4 5 (117323378788146) false = box36647_1_gram238_left := by decide +kernel

private def box36647_1_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram238_run0 0 0 4 5 (117323378788146) true).map Grid.toRows)
private def box36647_1_gram238_right : Option (Grid 11) := box36647_1_gram238_rightRows.map Grid.ofRows
private theorem box36647_1_gram238_right_eq : splitChild? row36647Orientation.signs box36647_1_gram238_run0 0 0 4 5 (117323378788146) true = box36647_1_gram238_right := by decide +kernel

private theorem box36647_1_gram239_run : box36647_1_gram238_left.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram238_left :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram238_left

private def box36647_1_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram238_left 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram239_left : Option (Grid 11) := box36647_1_gram239_leftRows.map Grid.ofRows
private theorem box36647_1_gram239_left_eq : splitChild? row36647Orientation.signs box36647_1_gram238_left 0 0 4 6 (-169159435637610) false = box36647_1_gram239_left := by decide +kernel

private def box36647_1_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram238_left 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram239_right : Option (Grid 11) := box36647_1_gram239_rightRows.map Grid.ofRows
private theorem box36647_1_gram239_right_eq : splitChild? row36647Orientation.signs box36647_1_gram238_left 0 0 4 6 (-169159435637610) true = box36647_1_gram239_right := by decide +kernel

private def box36647_1_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram239_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_1_gram240_run0 : Option (Grid 11) := box36647_1_gram240_run0Rows.map Grid.ofRows
private theorem box36647_1_gram240_run0_eq : (box36647_1_gram239_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_1_gram240_run0 := by decide +kernel

private theorem box36647_1_gram240_run : box36647_1_gram239_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_1_gram240_run0 :=
  box36647_1_gram240_run0_eq

private def box36647_1_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram240_run0 0 0 5 6 (65487321938682) false).map Grid.toRows)
private def box36647_1_gram240_left : Option (Grid 11) := box36647_1_gram240_leftRows.map Grid.ofRows
private theorem box36647_1_gram240_left_eq : splitChild? row36647Orientation.signs box36647_1_gram240_run0 0 0 5 6 (65487321938682) false = box36647_1_gram240_left := by decide +kernel

private def box36647_1_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram240_run0 0 0 5 6 (65487321938682) true).map Grid.toRows)
private def box36647_1_gram240_right : Option (Grid 11) := box36647_1_gram240_rightRows.map Grid.ofRows
private theorem box36647_1_gram240_right_eq : splitChild? row36647Orientation.signs box36647_1_gram240_run0 0 0 5 6 (65487321938682) true = box36647_1_gram240_right := by decide +kernel

private def box36647_1_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram240_left.bind (run row36647Orientation.signs 8 0x21a642656194915442a661a5a4659564))).map Grid.toRows)
private def box36647_1_gram241_run0 : Option (Grid 11) := box36647_1_gram241_run0Rows.map Grid.ofRows
private theorem box36647_1_gram241_run0_eq : (box36647_1_gram240_left.bind (run row36647Orientation.signs 8 0x21a642656194915442a661a5a4659564)) = box36647_1_gram241_run0 := by decide +kernel

private theorem box36647_1_gram241_run : box36647_1_gram240_left.bind (run row36647Orientation.signs 8 0x21a642656194915442a661a5a4659564) = box36647_1_gram241_run0 :=
  box36647_1_gram241_run0_eq

private def box36647_1_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram241_run0 0 0 4 5 (104364364575780) false).map Grid.toRows)
private def box36647_1_gram241_left : Option (Grid 11) := box36647_1_gram241_leftRows.map Grid.ofRows
private theorem box36647_1_gram241_left_eq : splitChild? row36647Orientation.signs box36647_1_gram241_run0 0 0 4 5 (104364364575780) false = box36647_1_gram241_left := by decide +kernel

private def box36647_1_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram241_run0 0 0 4 5 (104364364575780) true).map Grid.toRows)
private def box36647_1_gram241_right : Option (Grid 11) := box36647_1_gram241_rightRows.map Grid.ofRows
private theorem box36647_1_gram241_right_eq : splitChild? row36647Orientation.signs box36647_1_gram241_run0 0 0 4 5 (104364364575780) true = box36647_1_gram241_right := by decide +kernel

private def box36647_1_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram241_left.bind (run row36647Orientation.signs 3 0x546265424251))).map Grid.toRows)
private def box36647_1_gram242_run0 : Option (Grid 11) := box36647_1_gram242_run0Rows.map Grid.ofRows
private theorem box36647_1_gram242_run0_eq : (box36647_1_gram241_left.bind (run row36647Orientation.signs 3 0x546265424251)) = box36647_1_gram242_run0 := by decide +kernel

private theorem box36647_1_gram242_run : box36647_1_gram241_left.bind (run row36647Orientation.signs 3 0x546265424251) = box36647_1_gram242_run0 :=
  box36647_1_gram242_run0_eq

def box36647_1_gram242 : Tree 11 := .close 3 0x546265424251
private theorem box36647_1_gram242_checked : box36647_1_gram242.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram241_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram242_run (by decide +kernel)

private def box36647_1_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram241_right.bind (run row36647Orientation.signs 4 0x5462654242654251))).map Grid.toRows)
private def box36647_1_gram243_run0 : Option (Grid 11) := box36647_1_gram243_run0Rows.map Grid.ofRows
private theorem box36647_1_gram243_run0_eq : (box36647_1_gram241_right.bind (run row36647Orientation.signs 4 0x5462654242654251)) = box36647_1_gram243_run0 := by decide +kernel

private theorem box36647_1_gram243_run : box36647_1_gram241_right.bind (run row36647Orientation.signs 4 0x5462654242654251) = box36647_1_gram243_run0 :=
  box36647_1_gram243_run0_eq

def box36647_1_gram243 : Tree 11 := .close 4 0x5462654242654251
private theorem box36647_1_gram243_checked : box36647_1_gram243.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram241_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram243_run (by decide +kernel)

def box36647_1_gram241 : Tree 11 := .split 8 0x21a642656194915442a661a5a4659564 4 5 (104364364575780) box36647_1_gram242 box36647_1_gram243
private theorem box36647_1_gram241_checked : box36647_1_gram241.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram240_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram241_run box36647_1_gram241_left_eq box36647_1_gram241_right_eq box36647_1_gram242_checked box36647_1_gram243_checked

private def box36647_1_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram240_right.bind (run row36647Orientation.signs 3 0x92a642a6a265))).map Grid.toRows)
private def box36647_1_gram244_run0 : Option (Grid 11) := box36647_1_gram244_run0Rows.map Grid.ofRows
private theorem box36647_1_gram244_run0_eq : (box36647_1_gram240_right.bind (run row36647Orientation.signs 3 0x92a642a6a265)) = box36647_1_gram244_run0 := by decide +kernel

private theorem box36647_1_gram244_run : box36647_1_gram240_right.bind (run row36647Orientation.signs 3 0x92a642a6a265) = box36647_1_gram244_run0 :=
  box36647_1_gram244_run0_eq

private def box36647_1_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram244_run0 0 0 4 5 (104364364575780) false).map Grid.toRows)
private def box36647_1_gram244_left : Option (Grid 11) := box36647_1_gram244_leftRows.map Grid.ofRows
private theorem box36647_1_gram244_left_eq : splitChild? row36647Orientation.signs box36647_1_gram244_run0 0 0 4 5 (104364364575780) false = box36647_1_gram244_left := by decide +kernel

private def box36647_1_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram244_run0 0 0 4 5 (104364364575780) true).map Grid.toRows)
private def box36647_1_gram244_right : Option (Grid 11) := box36647_1_gram244_rightRows.map Grid.ofRows
private theorem box36647_1_gram244_right_eq : splitChild? row36647Orientation.signs box36647_1_gram244_run0 0 0 4 5 (104364364575780) true = box36647_1_gram244_right := by decide +kernel

private def box36647_1_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram244_left.bind (run row36647Orientation.signs 8 0x51646154645261526542425142a621a661949154a4659564))).map Grid.toRows)
private def box36647_1_gram245_run0 : Option (Grid 11) := box36647_1_gram245_run0Rows.map Grid.ofRows
private theorem box36647_1_gram245_run0_eq : (box36647_1_gram244_left.bind (run row36647Orientation.signs 8 0x51646154645261526542425142a621a661949154a4659564)) = box36647_1_gram245_run0 := by decide +kernel

private def box36647_1_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram245_run0.bind (run row36647Orientation.signs 4 0x5164615464526152))).map Grid.toRows)
private def box36647_1_gram245_run8 : Option (Grid 11) := box36647_1_gram245_run8Rows.map Grid.ofRows
private theorem box36647_1_gram245_run8_eq : (box36647_1_gram245_run0.bind (run row36647Orientation.signs 4 0x5164615464526152)) = box36647_1_gram245_run8 := by decide +kernel

private theorem box36647_1_gram245_run : box36647_1_gram244_left.bind (run row36647Orientation.signs 12 0x51646154645261526542425142a621a661949154a4659564) = box36647_1_gram245_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x51646154645261526542425142a621a661949154a4659564 box36647_1_gram245_run0_eq (box36647_1_gram245_run8_eq)

def box36647_1_gram245 : Tree 11 := .close 12 0x51646154645261526542425142a621a661949154a4659564
private theorem box36647_1_gram245_checked : box36647_1_gram245.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram244_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram245_run (by decide +kernel)

private def box36647_1_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram244_right.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a961956140515021312032102165986491546154956161843120321081a986a58542a9613120321082a6618482546152425185413120321081a9a9642154a452425121a6618481a9a4654265a96491547154a4517451))).map Grid.toRows)
private def box36647_1_gram246_run0 : Option (Grid 11) := box36647_1_gram246_run0Rows.map Grid.ofRows
private theorem box36647_1_gram246_run0_eq : (box36647_1_gram244_right.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a961956140515021312032102165986491546154956161843120321081a986a58542a9613120321082a6618482546152425185413120321081a9a9642154a452425121a6618481a9a4654265a96491547154a4517451)) = box36647_1_gram246_run0 := by decide +kernel

private def box36647_1_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram246_run0.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a961956140515021312032102165986491546154956161843120321081a986a58542a9613120321082a6618482546152425185413120321081a9a9642154a452425121a66184))).map Grid.toRows)
private def box36647_1_gram246_run8 : Option (Grid 11) := box36647_1_gram246_run8Rows.map Grid.ofRows
private theorem box36647_1_gram246_run8_eq : (box36647_1_gram246_run0.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a961956140515021312032102165986491546154956161843120321081a986a58542a9613120321082a6618482546152425185413120321081a9a9642154a452425121a66184)) = box36647_1_gram246_run8 := by decide +kernel

private def box36647_1_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram246_run8.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a961956140515021312032102165986491546154956161843120321081a986a58542a9613120321082a6618482546152425185413120))).map Grid.toRows)
private def box36647_1_gram246_run16 : Option (Grid 11) := box36647_1_gram246_run16Rows.map Grid.ofRows
private theorem box36647_1_gram246_run16_eq : (box36647_1_gram246_run8.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a961956140515021312032102165986491546154956161843120321081a986a58542a9613120321082a6618482546152425185413120)) = box36647_1_gram246_run16 := by decide +kernel

private def box36647_1_gram246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram246_run16.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a961956140515021312032102165986491546154956161843120321081a986a58542a9613120))).map Grid.toRows)
private def box36647_1_gram246_run24 : Option (Grid 11) := box36647_1_gram246_run24Rows.map Grid.ofRows
private theorem box36647_1_gram246_run24_eq : (box36647_1_gram246_run16.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a961956140515021312032102165986491546154956161843120321081a986a58542a9613120)) = box36647_1_gram246_run24 := by decide +kernel

private def box36647_1_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram246_run24.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a9619561405150213120321021659864915461549561))).map Grid.toRows)
private def box36647_1_gram246_run32 : Option (Grid 11) := box36647_1_gram246_run32Rows.map Grid.ofRows
private theorem box36647_1_gram246_run32_eq : (box36647_1_gram246_run24.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a9619561405150213120321021659864915461549561)) = box36647_1_gram246_run32 := by decide +kernel

private def box36647_1_gram246_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram246_run32.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a96195614051))).map Grid.toRows)
private def box36647_1_gram246_run40 : Option (Grid 11) := box36647_1_gram246_run40Rows.map Grid.ofRows
private theorem box36647_1_gram246_run40_eq : (box36647_1_gram246_run32.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a96195614051)) = box36647_1_gram246_run40 := by decide +kernel

private def box36647_1_gram246_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram246_run40.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120))).map Grid.toRows)
private def box36647_1_gram246_run48 : Option (Grid 11) := box36647_1_gram246_run48Rows.map Grid.ofRows
private theorem box36647_1_gram246_run48_eq : (box36647_1_gram246_run40.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120)) = box36647_1_gram246_run48 := by decide +kernel

private def box36647_1_gram246_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram246_run48.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1))).map Grid.toRows)
private def box36647_1_gram246_run56 : Option (Grid 11) := box36647_1_gram246_run56Rows.map Grid.ofRows
private theorem box36647_1_gram246_run56_eq : (box36647_1_gram246_run48.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1)) = box36647_1_gram246_run56 := by decide +kernel

private def box36647_1_gram246_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram246_run56.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a86397))).map Grid.toRows)
private def box36647_1_gram246_run64 : Option (Grid 11) := box36647_1_gram246_run64Rows.map Grid.ofRows
private theorem box36647_1_gram246_run64_eq : (box36647_1_gram246_run56.bind (run row36647Orientation.signs 8 0x9154916395434382937263727691635153413240312043a86397)) = box36647_1_gram246_run64 := by decide +kernel

private def box36647_1_gram246_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram246_run64.bind (run row36647Orientation.signs 5 0x91549163954343829372))).map Grid.toRows)
private def box36647_1_gram246_run72 : Option (Grid 11) := box36647_1_gram246_run72Rows.map Grid.ofRows
private theorem box36647_1_gram246_run72_eq : (box36647_1_gram246_run64.bind (run row36647Orientation.signs 5 0x91549163954343829372)) = box36647_1_gram246_run72 := by decide +kernel

private theorem box36647_1_gram246_run : box36647_1_gram244_right.bind (run row36647Orientation.signs 77 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a961956140515021312032102165986491546154956161843120321081a986a58542a9613120321082a6618482546152425185413120321081a9a9642154a452425121a6618481a9a4654265a96491547154a4517451) = box36647_1_gram246_run72 :=
  run_from_eq row36647Orientation.signs 8 69 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a961956140515021312032102165986491546154956161843120321081a986a58542a9613120321082a6618482546152425185413120321081a9a9642154a452425121a6618481a9a4654265a96491547154a4517451 box36647_1_gram246_run0_eq (run_from_eq row36647Orientation.signs 8 61 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a961956140515021312032102165986491546154956161843120321081a986a58542a9613120321082a6618482546152425185413120321081a9a9642154a452425121a66184 box36647_1_gram246_run8_eq (run_from_eq row36647Orientation.signs 8 53 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a961956140515021312032102165986491546154956161843120321081a986a58542a9613120321082a6618482546152425185413120 box36647_1_gram246_run16_eq (run_from_eq row36647Orientation.signs 8 45 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a961956140515021312032102165986491546154956161843120321081a986a58542a9613120 box36647_1_gram246_run24_eq (run_from_eq row36647Orientation.signs 8 37 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a9619561405150213120321021659864915461549561 box36647_1_gram246_run32_eq (run_from_eq row36647Orientation.signs 8 29 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a96195614051 box36647_1_gram246_run40_eq (run_from_eq row36647Orientation.signs 8 21 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120 box36647_1_gram246_run48_eq (run_from_eq row36647Orientation.signs 8 13 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1 box36647_1_gram246_run56_eq (run_from_eq row36647Orientation.signs 8 5 0x9154916395434382937263727691635153413240312043a86397 box36647_1_gram246_run64_eq (box36647_1_gram246_run72_eq)))))))))

def box36647_1_gram246 : Tree 11 := .close 77 0x9154916395434382937263727691635153413240312043a863975397329795a682a686a576a572a593a1a7918691a391a9619561405185413120321081a9916491545042a961956140515021312032102165986491546154956161843120321081a986a58542a9613120321082a6618482546152425185413120321081a9a9642154a452425121a6618481a9a4654265a96491547154a4517451
private theorem box36647_1_gram246_checked : box36647_1_gram246.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram244_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram246_run (by decide +kernel)

def box36647_1_gram244 : Tree 11 := .split 3 0x92a642a6a265 4 5 (104364364575780) box36647_1_gram245 box36647_1_gram246
private theorem box36647_1_gram244_checked : box36647_1_gram244.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram240_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram244_run box36647_1_gram244_left_eq box36647_1_gram244_right_eq box36647_1_gram245_checked box36647_1_gram246_checked

def box36647_1_gram240 : Tree 11 := .split 3 0x9864a4968694 5 6 (65487321938682) box36647_1_gram241 box36647_1_gram244
private theorem box36647_1_gram240_checked : box36647_1_gram240.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram239_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram240_run box36647_1_gram240_left_eq box36647_1_gram240_right_eq box36647_1_gram241_checked box36647_1_gram244_checked

private def box36647_1_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram239_right.bind (run row36647Orientation.signs 8 0x546264526542425121a661949154615242a69564))).map Grid.toRows)
private def box36647_1_gram247_run0 : Option (Grid 11) := box36647_1_gram247_run0Rows.map Grid.ofRows
private theorem box36647_1_gram247_run0_eq : (box36647_1_gram239_right.bind (run row36647Orientation.signs 8 0x546264526542425121a661949154615242a69564)) = box36647_1_gram247_run0 := by decide +kernel

private def box36647_1_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram247_run0.bind (run row36647Orientation.signs 2 0x54626452))).map Grid.toRows)
private def box36647_1_gram247_run8 : Option (Grid 11) := box36647_1_gram247_run8Rows.map Grid.ofRows
private theorem box36647_1_gram247_run8_eq : (box36647_1_gram247_run0.bind (run row36647Orientation.signs 2 0x54626452)) = box36647_1_gram247_run8 := by decide +kernel

private theorem box36647_1_gram247_run : box36647_1_gram239_right.bind (run row36647Orientation.signs 10 0x546264526542425121a661949154615242a69564) = box36647_1_gram247_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x546264526542425121a661949154615242a69564 box36647_1_gram247_run0_eq (box36647_1_gram247_run8_eq)

def box36647_1_gram247 : Tree 11 := .close 10 0x546264526542425121a661949154615242a69564
private theorem box36647_1_gram247_checked : box36647_1_gram247.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram239_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram247_run (by decide +kernel)

def box36647_1_gram239 : Tree 11 := .split 0 0x0 4 6 (-169159435637610) box36647_1_gram240 box36647_1_gram247
private theorem box36647_1_gram239_checked : box36647_1_gram239.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram238_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram239_run box36647_1_gram239_left_eq box36647_1_gram239_right_eq box36647_1_gram240_checked box36647_1_gram247_checked

private def box36647_1_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram238_right.bind (run row36647Orientation.signs 6 0x6152217591547154a4517451))).map Grid.toRows)
private def box36647_1_gram248_run0 : Option (Grid 11) := box36647_1_gram248_run0Rows.map Grid.ofRows
private theorem box36647_1_gram248_run0_eq : (box36647_1_gram238_right.bind (run row36647Orientation.signs 6 0x6152217591547154a4517451)) = box36647_1_gram248_run0 := by decide +kernel

private theorem box36647_1_gram248_run : box36647_1_gram238_right.bind (run row36647Orientation.signs 6 0x6152217591547154a4517451) = box36647_1_gram248_run0 :=
  box36647_1_gram248_run0_eq

private def box36647_1_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram248_run0 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram248_left : Option (Grid 11) := box36647_1_gram248_leftRows.map Grid.ofRows
private theorem box36647_1_gram248_left_eq : splitChild? row36647Orientation.signs box36647_1_gram248_run0 0 0 4 6 (-169159435637610) false = box36647_1_gram248_left := by decide +kernel

private def box36647_1_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram248_run0 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram248_right : Option (Grid 11) := box36647_1_gram248_rightRows.map Grid.ofRows
private theorem box36647_1_gram248_right_eq : splitChild? row36647Orientation.signs box36647_1_gram248_run0 0 0 4 6 (-169159435637610) true = box36647_1_gram248_right := by decide +kernel

private def box36647_1_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram248_left.bind (run row36647Orientation.signs 8 0x618481a9a96121a6615221a6618481a9a964986482a6a49686947694))).map Grid.toRows)
private def box36647_1_gram249_run0 : Option (Grid 11) := box36647_1_gram249_run0Rows.map Grid.ofRows
private theorem box36647_1_gram249_run0_eq : (box36647_1_gram248_left.bind (run row36647Orientation.signs 8 0x618481a9a96121a6615221a6618481a9a964986482a6a49686947694)) = box36647_1_gram249_run0 := by decide +kernel

private def box36647_1_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram249_run0.bind (run row36647Orientation.signs 6 0x618481a9a96121a6615221a6))).map Grid.toRows)
private def box36647_1_gram249_run8 : Option (Grid 11) := box36647_1_gram249_run8Rows.map Grid.ofRows
private theorem box36647_1_gram249_run8_eq : (box36647_1_gram249_run0.bind (run row36647Orientation.signs 6 0x618481a9a96121a6615221a6)) = box36647_1_gram249_run8 := by decide +kernel

private theorem box36647_1_gram249_run : box36647_1_gram248_left.bind (run row36647Orientation.signs 14 0x618481a9a96121a6615221a6618481a9a964986482a6a49686947694) = box36647_1_gram249_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x618481a9a96121a6615221a6618481a9a964986482a6a49686947694 box36647_1_gram249_run0_eq (box36647_1_gram249_run8_eq)

private def box36647_1_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram249_run8 0 0 5 6 (65487321938682) false).map Grid.toRows)
private def box36647_1_gram249_left : Option (Grid 11) := box36647_1_gram249_leftRows.map Grid.ofRows
private theorem box36647_1_gram249_left_eq : splitChild? row36647Orientation.signs box36647_1_gram249_run8 0 0 5 6 (65487321938682) false = box36647_1_gram249_left := by decide +kernel

private def box36647_1_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram249_run8 0 0 5 6 (65487321938682) true).map Grid.toRows)
private def box36647_1_gram249_right : Option (Grid 11) := box36647_1_gram249_rightRows.map Grid.ofRows
private theorem box36647_1_gram249_right_eq : splitChild? row36647Orientation.signs box36647_1_gram249_run8 0 0 5 6 (65487321938682) true = box36647_1_gram249_right := by decide +kernel

private def box36647_1_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram249_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_1_gram250_run0 : Option (Grid 11) := box36647_1_gram250_run0Rows.map Grid.ofRows
private theorem box36647_1_gram250_run0_eq : (box36647_1_gram249_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_1_gram250_run0 := by decide +kernel

private theorem box36647_1_gram250_run : box36647_1_gram249_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_1_gram250_run0 :=
  box36647_1_gram250_run0_eq

private def box36647_1_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram250_run0 0 0 4 5 (130282393000512) false).map Grid.toRows)
private def box36647_1_gram250_left : Option (Grid 11) := box36647_1_gram250_leftRows.map Grid.ofRows
private theorem box36647_1_gram250_left_eq : splitChild? row36647Orientation.signs box36647_1_gram250_run0 0 0 4 5 (130282393000512) false = box36647_1_gram250_left := by decide +kernel

private def box36647_1_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram250_run0 0 0 4 5 (130282393000512) true).map Grid.toRows)
private def box36647_1_gram250_right : Option (Grid 11) := box36647_1_gram250_rightRows.map Grid.ofRows
private theorem box36647_1_gram250_right_eq : splitChild? row36647Orientation.signs box36647_1_gram250_run0 0 0 4 5 (130282393000512) true = box36647_1_gram250_right := by decide +kernel

private def box36647_1_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram250_left.bind (run row36647Orientation.signs 8 0x21707120721071657083879298428042704276914051804182a981a99154984250424051502182a992a642652165769498649564a961645142a6825491547154615442518541))).map Grid.toRows)
private def box36647_1_gram251_run0 : Option (Grid 11) := box36647_1_gram251_run0Rows.map Grid.ofRows
private theorem box36647_1_gram251_run0_eq : (box36647_1_gram250_left.bind (run row36647Orientation.signs 8 0x21707120721071657083879298428042704276914051804182a981a99154984250424051502182a992a642652165769498649564a961645142a6825491547154615442518541)) = box36647_1_gram251_run0 := by decide +kernel

private def box36647_1_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram251_run0.bind (run row36647Orientation.signs 8 0x21707120721071657083879298428042704276914051804182a981a99154984250424051502182a992a642652165769498649564a961))).map Grid.toRows)
private def box36647_1_gram251_run8 : Option (Grid 11) := box36647_1_gram251_run8Rows.map Grid.ofRows
private theorem box36647_1_gram251_run8_eq : (box36647_1_gram251_run0.bind (run row36647Orientation.signs 8 0x21707120721071657083879298428042704276914051804182a981a99154984250424051502182a992a642652165769498649564a961)) = box36647_1_gram251_run8 := by decide +kernel

private def box36647_1_gram251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram251_run8.bind (run row36647Orientation.signs 8 0x21707120721071657083879298428042704276914051804182a981a991549842504240515021))).map Grid.toRows)
private def box36647_1_gram251_run16 : Option (Grid 11) := box36647_1_gram251_run16Rows.map Grid.ofRows
private theorem box36647_1_gram251_run16_eq : (box36647_1_gram251_run8.bind (run row36647Orientation.signs 8 0x21707120721071657083879298428042704276914051804182a981a991549842504240515021)) = box36647_1_gram251_run16 := by decide +kernel

private def box36647_1_gram251_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram251_run16.bind (run row36647Orientation.signs 8 0x21707120721071657083879298428042704276914051))).map Grid.toRows)
private def box36647_1_gram251_run24 : Option (Grid 11) := box36647_1_gram251_run24Rows.map Grid.ofRows
private theorem box36647_1_gram251_run24_eq : (box36647_1_gram251_run16.bind (run row36647Orientation.signs 8 0x21707120721071657083879298428042704276914051)) = box36647_1_gram251_run24 := by decide +kernel

private def box36647_1_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram251_run24.bind (run row36647Orientation.signs 3 0x217071207210))).map Grid.toRows)
private def box36647_1_gram251_run32 : Option (Grid 11) := box36647_1_gram251_run32Rows.map Grid.ofRows
private theorem box36647_1_gram251_run32_eq : (box36647_1_gram251_run24.bind (run row36647Orientation.signs 3 0x217071207210)) = box36647_1_gram251_run32 := by decide +kernel

private theorem box36647_1_gram251_run : box36647_1_gram250_left.bind (run row36647Orientation.signs 35 0x21707120721071657083879298428042704276914051804182a981a99154984250424051502182a992a642652165769498649564a961645142a6825491547154615442518541) = box36647_1_gram251_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x21707120721071657083879298428042704276914051804182a981a99154984250424051502182a992a642652165769498649564a961645142a6825491547154615442518541 box36647_1_gram251_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x21707120721071657083879298428042704276914051804182a981a99154984250424051502182a992a642652165769498649564a961 box36647_1_gram251_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x21707120721071657083879298428042704276914051804182a981a991549842504240515021 box36647_1_gram251_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x21707120721071657083879298428042704276914051 box36647_1_gram251_run24_eq (box36647_1_gram251_run32_eq))))

def box36647_1_gram251 : Tree 11 := .close 35 0x21707120721071657083879298428042704276914051804182a981a99154984250424051502182a992a642652165769498649564a961645142a6825491547154615442518541
private theorem box36647_1_gram251_checked : box36647_1_gram251.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram250_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram251_run (by decide +kernel)

private def box36647_1_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram250_right.bind (run row36647Orientation.signs 8 0x87328741321082a981a93197715474929372984293a1a9613120321082a992a642a67496825491547691a96195614251312032102165915471546154a4517451))).map Grid.toRows)
private def box36647_1_gram252_run0 : Option (Grid 11) := box36647_1_gram252_run0Rows.map Grid.ofRows
private theorem box36647_1_gram252_run0_eq : (box36647_1_gram250_right.bind (run row36647Orientation.signs 8 0x87328741321082a981a93197715474929372984293a1a9613120321082a992a642a67496825491547691a96195614251312032102165915471546154a4517451)) = box36647_1_gram252_run0 := by decide +kernel

private def box36647_1_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram252_run0.bind (run row36647Orientation.signs 8 0x87328741321082a981a93197715474929372984293a1a9613120321082a992a642a67496825491547691a96195614251))).map Grid.toRows)
private def box36647_1_gram252_run8 : Option (Grid 11) := box36647_1_gram252_run8Rows.map Grid.ofRows
private theorem box36647_1_gram252_run8_eq : (box36647_1_gram252_run0.bind (run row36647Orientation.signs 8 0x87328741321082a981a93197715474929372984293a1a9613120321082a992a642a67496825491547691a96195614251)) = box36647_1_gram252_run8 := by decide +kernel

private def box36647_1_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram252_run8.bind (run row36647Orientation.signs 8 0x87328741321082a981a93197715474929372984293a1a9613120321082a992a6))).map Grid.toRows)
private def box36647_1_gram252_run16 : Option (Grid 11) := box36647_1_gram252_run16Rows.map Grid.ofRows
private theorem box36647_1_gram252_run16_eq : (box36647_1_gram252_run8.bind (run row36647Orientation.signs 8 0x87328741321082a981a93197715474929372984293a1a9613120321082a992a6)) = box36647_1_gram252_run16 := by decide +kernel

private def box36647_1_gram252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram252_run16.bind (run row36647Orientation.signs 8 0x87328741321082a981a9319771547492))).map Grid.toRows)
private def box36647_1_gram252_run24 : Option (Grid 11) := box36647_1_gram252_run24Rows.map Grid.ofRows
private theorem box36647_1_gram252_run24_eq : (box36647_1_gram252_run16.bind (run row36647Orientation.signs 8 0x87328741321082a981a9319771547492)) = box36647_1_gram252_run24 := by decide +kernel

private theorem box36647_1_gram252_run : box36647_1_gram250_right.bind (run row36647Orientation.signs 32 0x87328741321082a981a93197715474929372984293a1a9613120321082a992a642a67496825491547691a96195614251312032102165915471546154a4517451) = box36647_1_gram252_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x87328741321082a981a93197715474929372984293a1a9613120321082a992a642a67496825491547691a96195614251312032102165915471546154a4517451 box36647_1_gram252_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x87328741321082a981a93197715474929372984293a1a9613120321082a992a642a67496825491547691a96195614251 box36647_1_gram252_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x87328741321082a981a93197715474929372984293a1a9613120321082a992a6 box36647_1_gram252_run16_eq (box36647_1_gram252_run24_eq)))

def box36647_1_gram252 : Tree 11 := .close 32 0x87328741321082a981a93197715474929372984293a1a9613120321082a992a642a67496825491547691a96195614251312032102165915471546154a4517451
private theorem box36647_1_gram252_checked : box36647_1_gram252.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram250_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram252_run (by decide +kernel)

def box36647_1_gram250 : Tree 11 := .split 2 0xa2656152 4 5 (130282393000512) box36647_1_gram251 box36647_1_gram252
private theorem box36647_1_gram250_checked : box36647_1_gram250.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram249_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram250_run box36647_1_gram250_left_eq box36647_1_gram250_right_eq box36647_1_gram251_checked box36647_1_gram252_checked

private def box36647_1_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram249_right.bind (run row36647Orientation.signs 8 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372745250423120321072a561849864a7918691a961425185413120321081a921656184869191649154956195a69154a96195613120321092a642a6a26521656152))).map Grid.toRows)
private def box36647_1_gram253_run0 : Option (Grid 11) := box36647_1_gram253_run0Rows.map Grid.ofRows
private theorem box36647_1_gram253_run0_eq : (box36647_1_gram249_right.bind (run row36647Orientation.signs 8 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372745250423120321072a561849864a7918691a961425185413120321081a921656184869191649154956195a69154a96195613120321092a642a6a26521656152)) = box36647_1_gram253_run0 := by decide +kernel

private def box36647_1_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram253_run0.bind (run row36647Orientation.signs 8 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372745250423120321072a561849864a7918691a961425185413120321081a921656184869191649154956195a69154a961))).map Grid.toRows)
private def box36647_1_gram253_run8 : Option (Grid 11) := box36647_1_gram253_run8Rows.map Grid.ofRows
private theorem box36647_1_gram253_run8_eq : (box36647_1_gram253_run0.bind (run row36647Orientation.signs 8 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372745250423120321072a561849864a7918691a961425185413120321081a921656184869191649154956195a69154a961)) = box36647_1_gram253_run8 := by decide +kernel

private def box36647_1_gram253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram253_run8.bind (run row36647Orientation.signs 8 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372745250423120321072a561849864a7918691a961425185413120321081a92165))).map Grid.toRows)
private def box36647_1_gram253_run16 : Option (Grid 11) := box36647_1_gram253_run16Rows.map Grid.ofRows
private theorem box36647_1_gram253_run16_eq : (box36647_1_gram253_run8.bind (run row36647Orientation.signs 8 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372745250423120321072a561849864a7918691a961425185413120321081a92165)) = box36647_1_gram253_run16 := by decide +kernel

private def box36647_1_gram253_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram253_run16.bind (run row36647Orientation.signs 8 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372745250423120321072a561849864a791))).map Grid.toRows)
private def box36647_1_gram253_run24 : Option (Grid 11) := box36647_1_gram253_run24Rows.map Grid.ofRows
private theorem box36647_1_gram253_run24_eq : (box36647_1_gram253_run16.bind (run row36647Orientation.signs 8 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372745250423120321072a561849864a791)) = box36647_1_gram253_run24 := by decide +kernel

private def box36647_1_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram253_run24.bind (run row36647Orientation.signs 8 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372))).map Grid.toRows)
private def box36647_1_gram253_run32 : Option (Grid 11) := box36647_1_gram253_run32Rows.map Grid.ofRows
private theorem box36647_1_gram253_run32_eq : (box36647_1_gram253_run24.bind (run row36647Orientation.signs 8 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372)) = box36647_1_gram253_run32 := by decide +kernel

private def box36647_1_gram253_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram253_run32.bind (run row36647Orientation.signs 8 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a7918691))).map Grid.toRows)
private def box36647_1_gram253_run40 : Option (Grid 11) := box36647_1_gram253_run40Rows.map Grid.ofRows
private theorem box36647_1_gram253_run40_eq : (box36647_1_gram253_run32.bind (run row36647Orientation.signs 8 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a7918691)) = box36647_1_gram253_run40 := by decide +kernel

private def box36647_1_gram253_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram253_run40.bind (run row36647Orientation.signs 8 0x429742877496927676a572a5a785a7657694748287328541))).map Grid.toRows)
private def box36647_1_gram253_run48 : Option (Grid 11) := box36647_1_gram253_run48Rows.map Grid.ofRows
private theorem box36647_1_gram253_run48_eq : (box36647_1_gram253_run40.bind (run row36647Orientation.signs 8 0x429742877496927676a572a5a785a7657694748287328541)) = box36647_1_gram253_run48 := by decide +kernel

private def box36647_1_gram253_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram253_run48.bind (run row36647Orientation.signs 4 0x4297428774969276))).map Grid.toRows)
private def box36647_1_gram253_run56 : Option (Grid 11) := box36647_1_gram253_run56Rows.map Grid.ofRows
private theorem box36647_1_gram253_run56_eq : (box36647_1_gram253_run48.bind (run row36647Orientation.signs 4 0x4297428774969276)) = box36647_1_gram253_run56 := by decide +kernel

private theorem box36647_1_gram253_run : box36647_1_gram249_right.bind (run row36647Orientation.signs 60 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372745250423120321072a561849864a7918691a961425185413120321081a921656184869191649154956195a69154a96195613120321092a642a6a26521656152) = box36647_1_gram253_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372745250423120321072a561849864a7918691a961425185413120321081a921656184869191649154956195a69154a96195613120321092a642a6a26521656152 box36647_1_gram253_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372745250423120321072a561849864a7918691a961425185413120321081a921656184869191649154956195a69154a961 box36647_1_gram253_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372745250423120321072a561849864a7918691a961425185413120321081a92165 box36647_1_gram253_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372745250423120321072a561849864a791 box36647_1_gram253_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372 box36647_1_gram253_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a7918691 box36647_1_gram253_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x429742877496927676a572a5a785a7657694748287328541 box36647_1_gram253_run48_eq (box36647_1_gram253_run56_eq)))))))

def box36647_1_gram253 : Tree 11 := .close 60 0x429742877496927676a572a5a785a7657694748287328541324081a943a882a6749672a5a79186917691a391a96140519164825471549372745250423120321072a561849864a7918691a961425185413120321081a921656184869191649154956195a69154a96195613120321092a642a6a26521656152
private theorem box36647_1_gram253_checked : box36647_1_gram253.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram249_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram253_run (by decide +kernel)

def box36647_1_gram249 : Tree 11 := .split 14 0x618481a9a96121a6615221a6618481a9a964986482a6a49686947694 5 6 (65487321938682) box36647_1_gram250 box36647_1_gram253
private theorem box36647_1_gram249_checked : box36647_1_gram249.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram248_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram249_run box36647_1_gram249_left_eq box36647_1_gram249_right_eq box36647_1_gram250_checked box36647_1_gram253_checked

private def box36647_1_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram248_right.bind (run row36647Orientation.signs 8 0x6197719676a571659164615461526542a79176916451425165417165615476916184916486a981a96184a96181a9618491642154615281a921a66184a96181a96152a961425121a66184615281a942a621a676946194a9649864))).map Grid.toRows)
private def box36647_1_gram254_run0 : Option (Grid 11) := box36647_1_gram254_run0Rows.map Grid.ofRows
private theorem box36647_1_gram254_run0_eq : (box36647_1_gram248_right.bind (run row36647Orientation.signs 8 0x6197719676a571659164615461526542a79176916451425165417165615476916184916486a981a96184a96181a9618491642154615281a921a66184a96181a96152a961425121a66184615281a942a621a676946194a9649864)) = box36647_1_gram254_run0 := by decide +kernel

private def box36647_1_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram254_run0.bind (run row36647Orientation.signs 8 0x6197719676a571659164615461526542a79176916451425165417165615476916184916486a981a96184a96181a9618491642154615281a921a66184a96181a96152a961425121a66184))).map Grid.toRows)
private def box36647_1_gram254_run8 : Option (Grid 11) := box36647_1_gram254_run8Rows.map Grid.ofRows
private theorem box36647_1_gram254_run8_eq : (box36647_1_gram254_run0.bind (run row36647Orientation.signs 8 0x6197719676a571659164615461526542a79176916451425165417165615476916184916486a981a96184a96181a9618491642154615281a921a66184a96181a96152a961425121a66184)) = box36647_1_gram254_run8 := by decide +kernel

private def box36647_1_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram254_run8.bind (run row36647Orientation.signs 8 0x6197719676a571659164615461526542a79176916451425165417165615476916184916486a981a96184a96181a9618491642154615281a921a6))).map Grid.toRows)
private def box36647_1_gram254_run16 : Option (Grid 11) := box36647_1_gram254_run16Rows.map Grid.ofRows
private theorem box36647_1_gram254_run16_eq : (box36647_1_gram254_run8.bind (run row36647Orientation.signs 8 0x6197719676a571659164615461526542a79176916451425165417165615476916184916486a981a96184a96181a9618491642154615281a921a6)) = box36647_1_gram254_run16 := by decide +kernel

private def box36647_1_gram254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram254_run16.bind (run row36647Orientation.signs 8 0x6197719676a571659164615461526542a79176916451425165417165615476916184916486a981a96184))).map Grid.toRows)
private def box36647_1_gram254_run24 : Option (Grid 11) := box36647_1_gram254_run24Rows.map Grid.ofRows
private theorem box36647_1_gram254_run24_eq : (box36647_1_gram254_run16.bind (run row36647Orientation.signs 8 0x6197719676a571659164615461526542a79176916451425165417165615476916184916486a981a96184)) = box36647_1_gram254_run24 := by decide +kernel

private def box36647_1_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram254_run24.bind (run row36647Orientation.signs 8 0x6197719676a571659164615461526542a7917691645142516541))).map Grid.toRows)
private def box36647_1_gram254_run32 : Option (Grid 11) := box36647_1_gram254_run32Rows.map Grid.ofRows
private theorem box36647_1_gram254_run32_eq : (box36647_1_gram254_run24.bind (run row36647Orientation.signs 8 0x6197719676a571659164615461526542a7917691645142516541)) = box36647_1_gram254_run32 := by decide +kernel

private def box36647_1_gram254_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram254_run32.bind (run row36647Orientation.signs 5 0x6197719676a571659164))).map Grid.toRows)
private def box36647_1_gram254_run40 : Option (Grid 11) := box36647_1_gram254_run40Rows.map Grid.ofRows
private theorem box36647_1_gram254_run40_eq : (box36647_1_gram254_run32.bind (run row36647Orientation.signs 5 0x6197719676a571659164)) = box36647_1_gram254_run40 := by decide +kernel

private theorem box36647_1_gram254_run : box36647_1_gram248_right.bind (run row36647Orientation.signs 45 0x6197719676a571659164615461526542a79176916451425165417165615476916184916486a981a96184a96181a9618491642154615281a921a66184a96181a96152a961425121a66184615281a942a621a676946194a9649864) = box36647_1_gram254_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x6197719676a571659164615461526542a79176916451425165417165615476916184916486a981a96184a96181a9618491642154615281a921a66184a96181a96152a961425121a66184615281a942a621a676946194a9649864 box36647_1_gram254_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x6197719676a571659164615461526542a79176916451425165417165615476916184916486a981a96184a96181a9618491642154615281a921a66184a96181a96152a961425121a66184 box36647_1_gram254_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x6197719676a571659164615461526542a79176916451425165417165615476916184916486a981a96184a96181a9618491642154615281a921a6 box36647_1_gram254_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x6197719676a571659164615461526542a79176916451425165417165615476916184916486a981a96184 box36647_1_gram254_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x6197719676a571659164615461526542a7917691645142516541 box36647_1_gram254_run32_eq (box36647_1_gram254_run40_eq)))))

def box36647_1_gram254 : Tree 11 := .close 45 0x6197719676a571659164615461526542a79176916451425165417165615476916184916486a981a96184a96181a9618491642154615281a921a66184a96181a96152a961425121a66184615281a942a621a676946194a9649864
private theorem box36647_1_gram254_checked : box36647_1_gram254.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram248_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram254_run (by decide +kernel)

def box36647_1_gram248 : Tree 11 := .split 6 0x6152217591547154a4517451 4 6 (-169159435637610) box36647_1_gram249 box36647_1_gram254
private theorem box36647_1_gram248_checked : box36647_1_gram248.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram238_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram248_run box36647_1_gram248_left_eq box36647_1_gram248_right_eq box36647_1_gram249_checked box36647_1_gram254_checked

def box36647_1_gram238 : Tree 11 := .split 1 0xa265 4 5 (117323378788146) box36647_1_gram239 box36647_1_gram248
private theorem box36647_1_gram238_checked : box36647_1_gram238.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram232_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram238_run box36647_1_gram238_left_eq box36647_1_gram238_right_eq box36647_1_gram239_checked box36647_1_gram248_checked

def box36647_1_gram232 : Tree 11 := .split 2 0xa4968694 5 6 (39569293513950) box36647_1_gram233 box36647_1_gram238
private theorem box36647_1_gram232_checked : box36647_1_gram232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram231_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram232_run box36647_1_gram232_left_eq box36647_1_gram232_right_eq box36647_1_gram233_checked box36647_1_gram238_checked

private def box36647_1_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram231_right.bind (run row36647Orientation.signs 2 0x42a66194))).map Grid.toRows)
private def box36647_1_gram255_run0 : Option (Grid 11) := box36647_1_gram255_run0Rows.map Grid.ofRows
private theorem box36647_1_gram255_run0_eq : (box36647_1_gram231_right.bind (run row36647Orientation.signs 2 0x42a66194)) = box36647_1_gram255_run0 := by decide +kernel

private theorem box36647_1_gram255_run : box36647_1_gram231_right.bind (run row36647Orientation.signs 2 0x42a66194) = box36647_1_gram255_run0 :=
  box36647_1_gram255_run0_eq

private def box36647_1_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram255_run0 0 0 5 6 (39569293513950) false).map Grid.toRows)
private def box36647_1_gram255_left : Option (Grid 11) := box36647_1_gram255_leftRows.map Grid.ofRows
private theorem box36647_1_gram255_left_eq : splitChild? row36647Orientation.signs box36647_1_gram255_run0 0 0 5 6 (39569293513950) false = box36647_1_gram255_left := by decide +kernel

private def box36647_1_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram255_run0 0 0 5 6 (39569293513950) true).map Grid.toRows)
private def box36647_1_gram255_right : Option (Grid 11) := box36647_1_gram255_rightRows.map Grid.ofRows
private theorem box36647_1_gram255_right_eq : splitChild? row36647Orientation.signs box36647_1_gram255_run0 0 0 5 6 (39569293513950) true = box36647_1_gram255_right := by decide +kernel

private def box36647_1_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram255_left.bind (run row36647Orientation.signs 2 0x654161a5))).map Grid.toRows)
private def box36647_1_gram256_run0 : Option (Grid 11) := box36647_1_gram256_run0Rows.map Grid.ofRows
private theorem box36647_1_gram256_run0_eq : (box36647_1_gram255_left.bind (run row36647Orientation.signs 2 0x654161a5)) = box36647_1_gram256_run0 := by decide +kernel

private theorem box36647_1_gram256_run : box36647_1_gram255_left.bind (run row36647Orientation.signs 2 0x654161a5) = box36647_1_gram256_run0 :=
  box36647_1_gram256_run0_eq

def box36647_1_gram256 : Tree 11 := .close 2 0x654161a5
private theorem box36647_1_gram256_checked : box36647_1_gram256.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram255_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram256_run (by decide +kernel)

private def box36647_1_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram255_right.bind (run row36647Orientation.signs 5 0x21a6615221a6a2656152))).map Grid.toRows)
private def box36647_1_gram257_run0 : Option (Grid 11) := box36647_1_gram257_run0Rows.map Grid.ofRows
private theorem box36647_1_gram257_run0_eq : (box36647_1_gram255_right.bind (run row36647Orientation.signs 5 0x21a6615221a6a2656152)) = box36647_1_gram257_run0 := by decide +kernel

private theorem box36647_1_gram257_run : box36647_1_gram255_right.bind (run row36647Orientation.signs 5 0x21a6615221a6a2656152) = box36647_1_gram257_run0 :=
  box36647_1_gram257_run0_eq

private def box36647_1_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram257_run0 0 0 4 5 (117323378788146) false).map Grid.toRows)
private def box36647_1_gram257_left : Option (Grid 11) := box36647_1_gram257_leftRows.map Grid.ofRows
private theorem box36647_1_gram257_left_eq : splitChild? row36647Orientation.signs box36647_1_gram257_run0 0 0 4 5 (117323378788146) false = box36647_1_gram257_left := by decide +kernel

private def box36647_1_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram257_run0 0 0 4 5 (117323378788146) true).map Grid.toRows)
private def box36647_1_gram257_right : Option (Grid 11) := box36647_1_gram257_rightRows.map Grid.ofRows
private theorem box36647_1_gram257_right_eq : splitChild? row36647Orientation.signs box36647_1_gram257_run0 0 0 4 5 (117323378788146) true = box36647_1_gram257_right := by decide +kernel

private def box36647_1_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram257_left.bind (run row36647Orientation.signs 6 0x615454626452615265424251))).map Grid.toRows)
private def box36647_1_gram258_run0 : Option (Grid 11) := box36647_1_gram258_run0Rows.map Grid.ofRows
private theorem box36647_1_gram258_run0_eq : (box36647_1_gram257_left.bind (run row36647Orientation.signs 6 0x615454626452615265424251)) = box36647_1_gram258_run0 := by decide +kernel

private theorem box36647_1_gram258_run : box36647_1_gram257_left.bind (run row36647Orientation.signs 6 0x615454626452615265424251) = box36647_1_gram258_run0 :=
  box36647_1_gram258_run0_eq

def box36647_1_gram258 : Tree 11 := .close 6 0x615454626452615265424251
private theorem box36647_1_gram258_checked : box36647_1_gram258.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram257_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram258_run (by decide +kernel)

private def box36647_1_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram257_right.bind (run row36647Orientation.signs 7 0x6542425142a621a661949154a451))).map Grid.toRows)
private def box36647_1_gram259_run0 : Option (Grid 11) := box36647_1_gram259_run0Rows.map Grid.ofRows
private theorem box36647_1_gram259_run0_eq : (box36647_1_gram257_right.bind (run row36647Orientation.signs 7 0x6542425142a621a661949154a451)) = box36647_1_gram259_run0 := by decide +kernel

private theorem box36647_1_gram259_run : box36647_1_gram257_right.bind (run row36647Orientation.signs 7 0x6542425142a621a661949154a451) = box36647_1_gram259_run0 :=
  box36647_1_gram259_run0_eq

def box36647_1_gram259 : Tree 11 := .close 7 0x6542425142a621a661949154a451
private theorem box36647_1_gram259_checked : box36647_1_gram259.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram257_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram259_run (by decide +kernel)

def box36647_1_gram257 : Tree 11 := .split 5 0x21a6615221a6a2656152 4 5 (117323378788146) box36647_1_gram258 box36647_1_gram259
private theorem box36647_1_gram257_checked : box36647_1_gram257.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram255_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram257_run box36647_1_gram257_left_eq box36647_1_gram257_right_eq box36647_1_gram258_checked box36647_1_gram259_checked

def box36647_1_gram255 : Tree 11 := .split 2 0x42a66194 5 6 (39569293513950) box36647_1_gram256 box36647_1_gram257
private theorem box36647_1_gram255_checked : box36647_1_gram255.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram231_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram255_run box36647_1_gram255_left_eq box36647_1_gram255_right_eq box36647_1_gram256_checked box36647_1_gram257_checked

def box36647_1_gram231 : Tree 11 := .split 1 0x9154 4 6 (-143241407212878) box36647_1_gram232 box36647_1_gram255
theorem box36647_1_gram231_checked : box36647_1_gram231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram230_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram231_run box36647_1_gram231_left_eq box36647_1_gram231_right_eq box36647_1_gram232_checked box36647_1_gram255_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
