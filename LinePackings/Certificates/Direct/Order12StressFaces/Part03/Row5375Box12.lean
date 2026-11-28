module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box5375_12_start : Option (Grid 12) := box5375_12_startRows.map Grid.ofRows
private theorem box5375_12_start_eq : (some (angleStart row5375Pattern row5375Cuts (208221114021707, 208590549928640))) = box5375_12_start := by decide +kernel

private def box5375_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_start.bind (run row5375Orientation.signs 8 0x326121307163326121303210b4a874a8ba8776b3b073516365723261403121303210))).map Grid.toRows)
private def box5375_12_gram0_run0 : Option (Grid 12) := box5375_12_gram0_run0Rows.map Grid.ofRows
private theorem box5375_12_gram0_run0_eq : (box5375_12_start.bind (run row5375Orientation.signs 8 0x326121307163326121303210b4a874a8ba8776b3b073516365723261403121303210)) = box5375_12_gram0_run0 := by decide +kernel

private def box5375_12_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram0_run0.bind (run row5375Orientation.signs 8 0x326121307163326121303210b4a874a8ba87))).map Grid.toRows)
private def box5375_12_gram0_run8 : Option (Grid 12) := box5375_12_gram0_run8Rows.map Grid.ofRows
private theorem box5375_12_gram0_run8_eq : (box5375_12_gram0_run0.bind (run row5375Orientation.signs 8 0x326121307163326121303210b4a874a8ba87)) = box5375_12_gram0_run8 := by decide +kernel

private def box5375_12_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram0_run8.bind (run row5375Orientation.signs 1 0x3261))).map Grid.toRows)
private def box5375_12_gram0_run16 : Option (Grid 12) := box5375_12_gram0_run16Rows.map Grid.ofRows
private theorem box5375_12_gram0_run16_eq : (box5375_12_gram0_run8.bind (run row5375Orientation.signs 1 0x3261)) = box5375_12_gram0_run16 := by decide +kernel

private theorem box5375_12_gram0_run : box5375_12_start.bind (run row5375Orientation.signs 17 0x326121307163326121303210b4a874a8ba8776b3b073516365723261403121303210) = box5375_12_gram0_run16 :=
  run_from_eq row5375Orientation.signs 8 9 0x326121307163326121303210b4a874a8ba8776b3b073516365723261403121303210 box5375_12_gram0_run0_eq (run_from_eq row5375Orientation.signs 8 1 0x326121307163326121303210b4a874a8ba87 box5375_12_gram0_run8_eq (box5375_12_gram0_run16_eq))

private def box5375_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram0_run16 0 0 6 8 (-117589355706549) false).map Grid.toRows)
private def box5375_12_gram0_left : Option (Grid 12) := box5375_12_gram0_leftRows.map Grid.ofRows
private theorem box5375_12_gram0_left_eq : splitChild? row5375Orientation.signs box5375_12_gram0_run16 0 0 6 8 (-117589355706549) false = box5375_12_gram0_left := by decide +kernel

private def box5375_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram0_run16 0 0 6 8 (-117589355706549) true).map Grid.toRows)
private def box5375_12_gram0_right : Option (Grid 12) := box5375_12_gram0_rightRows.map Grid.ofRows
private theorem box5375_12_gram0_right_eq : splitChild? row5375Orientation.signs box5375_12_gram0_run16 0 0 6 8 (-117589355706549) true = box5375_12_gram0_right := by decide +kernel

private def box5375_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram0_left.bind (run row5375Orientation.signs 8 0x60322130321032612130321032612130321032612130321065a732612130321076b8a687326121303210))).map Grid.toRows)
private def box5375_12_gram1_run0 : Option (Grid 12) := box5375_12_gram1_run0Rows.map Grid.ofRows
private theorem box5375_12_gram1_run0_eq : (box5375_12_gram0_left.bind (run row5375Orientation.signs 8 0x60322130321032612130321032612130321032612130321065a732612130321076b8a687326121303210)) = box5375_12_gram1_run0 := by decide +kernel

private def box5375_12_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram1_run0.bind (run row5375Orientation.signs 8 0x60322130321032612130321032612130321032612130321065a7))).map Grid.toRows)
private def box5375_12_gram1_run8 : Option (Grid 12) := box5375_12_gram1_run8Rows.map Grid.ofRows
private theorem box5375_12_gram1_run8_eq : (box5375_12_gram1_run0.bind (run row5375Orientation.signs 8 0x60322130321032612130321032612130321032612130321065a7)) = box5375_12_gram1_run8 := by decide +kernel

private def box5375_12_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram1_run8.bind (run row5375Orientation.signs 5 0x60322130321032612130))).map Grid.toRows)
private def box5375_12_gram1_run16 : Option (Grid 12) := box5375_12_gram1_run16Rows.map Grid.ofRows
private theorem box5375_12_gram1_run16_eq : (box5375_12_gram1_run8.bind (run row5375Orientation.signs 5 0x60322130321032612130)) = box5375_12_gram1_run16 := by decide +kernel

private theorem box5375_12_gram1_run : box5375_12_gram0_left.bind (run row5375Orientation.signs 21 0x60322130321032612130321032612130321032612130321065a732612130321076b8a687326121303210) = box5375_12_gram1_run16 :=
  run_from_eq row5375Orientation.signs 8 13 0x60322130321032612130321032612130321032612130321065a732612130321076b8a687326121303210 box5375_12_gram1_run0_eq (run_from_eq row5375Orientation.signs 8 5 0x60322130321032612130321032612130321032612130321065a7 box5375_12_gram1_run8_eq (box5375_12_gram1_run16_eq))

private def box5375_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram1_run16 0 0 10 11 (-102976096674522) false).map Grid.toRows)
private def box5375_12_gram1_left : Option (Grid 12) := box5375_12_gram1_leftRows.map Grid.ofRows
private theorem box5375_12_gram1_left_eq : splitChild? row5375Orientation.signs box5375_12_gram1_run16 0 0 10 11 (-102976096674522) false = box5375_12_gram1_left := by decide +kernel

private def box5375_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram1_run16 0 0 10 11 (-102976096674522) true).map Grid.toRows)
private def box5375_12_gram1_right : Option (Grid 12) := box5375_12_gram1_rightRows.map Grid.ofRows
private theorem box5375_12_gram1_right_eq : splitChild? row5375Orientation.signs box5375_12_gram1_run16 0 0 10 11 (-102976096674522) true = box5375_12_gram1_right := by decide +kernel

private def box5375_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram1_left.bind (run row5375Orientation.signs 8 0x654265b14271b56164514251652151b771b5b1845164b1548154516251424251654154a842755184817451424251a4b964b874a854a886b765b7ba9742a597a451848174a4b976b874a854a8ba8774a5a4b9b7a9b4a9b5a8b4a8))).map Grid.toRows)
private def box5375_12_gram2_run0 : Option (Grid 12) := box5375_12_gram2_run0Rows.map Grid.ofRows
private theorem box5375_12_gram2_run0_eq : (box5375_12_gram1_left.bind (run row5375Orientation.signs 8 0x654265b14271b56164514251652151b771b5b1845164b1548154516251424251654154a842755184817451424251a4b964b874a854a886b765b7ba9742a597a451848174a4b976b874a854a8ba8774a5a4b9b7a9b4a9b5a8b4a8)) = box5375_12_gram2_run0 := by decide +kernel

private def box5375_12_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram2_run0.bind (run row5375Orientation.signs 8 0x654265b14271b56164514251652151b771b5b1845164b1548154516251424251654154a842755184817451424251a4b964b874a854a886b765b7ba9742a597a451848174a4b976b874a8))).map Grid.toRows)
private def box5375_12_gram2_run8 : Option (Grid 12) := box5375_12_gram2_run8Rows.map Grid.ofRows
private theorem box5375_12_gram2_run8_eq : (box5375_12_gram2_run0.bind (run row5375Orientation.signs 8 0x654265b14271b56164514251652151b771b5b1845164b1548154516251424251654154a842755184817451424251a4b964b874a854a886b765b7ba9742a597a451848174a4b976b874a8)) = box5375_12_gram2_run8 := by decide +kernel

private def box5375_12_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram2_run8.bind (run row5375Orientation.signs 8 0x654265b14271b56164514251652151b771b5b1845164b1548154516251424251654154a842755184817451424251a4b964b874a854a886b765b7))).map Grid.toRows)
private def box5375_12_gram2_run16 : Option (Grid 12) := box5375_12_gram2_run16Rows.map Grid.ofRows
private theorem box5375_12_gram2_run16_eq : (box5375_12_gram2_run8.bind (run row5375Orientation.signs 8 0x654265b14271b56164514251652151b771b5b1845164b1548154516251424251654154a842755184817451424251a4b964b874a854a886b765b7)) = box5375_12_gram2_run16 := by decide +kernel

private def box5375_12_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram2_run16.bind (run row5375Orientation.signs 8 0x654265b14271b56164514251652151b771b5b1845164b1548154516251424251654154a8427551848174))).map Grid.toRows)
private def box5375_12_gram2_run24 : Option (Grid 12) := box5375_12_gram2_run24Rows.map Grid.ofRows
private theorem box5375_12_gram2_run24_eq : (box5375_12_gram2_run16.bind (run row5375Orientation.signs 8 0x654265b14271b56164514251652151b771b5b1845164b1548154516251424251654154a8427551848174)) = box5375_12_gram2_run24 := by decide +kernel

private def box5375_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram2_run24.bind (run row5375Orientation.signs 8 0x654265b14271b56164514251652151b771b5b1845164b1548154))).map Grid.toRows)
private def box5375_12_gram2_run32 : Option (Grid 12) := box5375_12_gram2_run32Rows.map Grid.ofRows
private theorem box5375_12_gram2_run32_eq : (box5375_12_gram2_run24.bind (run row5375Orientation.signs 8 0x654265b14271b56164514251652151b771b5b1845164b1548154)) = box5375_12_gram2_run32 := by decide +kernel

private def box5375_12_gram2_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram2_run32.bind (run row5375Orientation.signs 5 0x654265b14271b5616451))).map Grid.toRows)
private def box5375_12_gram2_run40 : Option (Grid 12) := box5375_12_gram2_run40Rows.map Grid.ofRows
private theorem box5375_12_gram2_run40_eq : (box5375_12_gram2_run32.bind (run row5375Orientation.signs 5 0x654265b14271b5616451)) = box5375_12_gram2_run40 := by decide +kernel

private theorem box5375_12_gram2_run : box5375_12_gram1_left.bind (run row5375Orientation.signs 45 0x654265b14271b56164514251652151b771b5b1845164b1548154516251424251654154a842755184817451424251a4b964b874a854a886b765b7ba9742a597a451848174a4b976b874a854a8ba8774a5a4b9b7a9b4a9b5a8b4a8) = box5375_12_gram2_run40 :=
  run_from_eq row5375Orientation.signs 8 37 0x654265b14271b56164514251652151b771b5b1845164b1548154516251424251654154a842755184817451424251a4b964b874a854a886b765b7ba9742a597a451848174a4b976b874a854a8ba8774a5a4b9b7a9b4a9b5a8b4a8 box5375_12_gram2_run0_eq (run_from_eq row5375Orientation.signs 8 29 0x654265b14271b56164514251652151b771b5b1845164b1548154516251424251654154a842755184817451424251a4b964b874a854a886b765b7ba9742a597a451848174a4b976b874a8 box5375_12_gram2_run8_eq (run_from_eq row5375Orientation.signs 8 21 0x654265b14271b56164514251652151b771b5b1845164b1548154516251424251654154a842755184817451424251a4b964b874a854a886b765b7 box5375_12_gram2_run16_eq (run_from_eq row5375Orientation.signs 8 13 0x654265b14271b56164514251652151b771b5b1845164b1548154516251424251654154a8427551848174 box5375_12_gram2_run24_eq (run_from_eq row5375Orientation.signs 8 5 0x654265b14271b56164514251652151b771b5b1845164b1548154 box5375_12_gram2_run32_eq (box5375_12_gram2_run40_eq)))))

def box5375_12_gram2 : Tree 12 := .close 45 0x654265b14271b56164514251652151b771b5b1845164b1548154516251424251654154a842755184817451424251a4b964b874a854a886b765b7ba9742a597a451848174a4b976b874a854a8ba8774a5a4b9b7a9b4a9b5a8b4a8
private theorem box5375_12_gram2_checked : box5375_12_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_12_gram2_run (by decide +kernel)

private theorem box5375_12_gram3_run : box5375_12_gram1_right.bind (run row5375Orientation.signs 0 0x0) = box5375_12_gram1_right :=
  run_from_zero row5375Orientation.signs 0 box5375_12_gram1_right

private def box5375_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram1_right 0 0 6 8 (-163089952817595) false).map Grid.toRows)
private def box5375_12_gram3_left : Option (Grid 12) := box5375_12_gram3_leftRows.map Grid.ofRows
private theorem box5375_12_gram3_left_eq : splitChild? row5375Orientation.signs box5375_12_gram1_right 0 0 6 8 (-163089952817595) false = box5375_12_gram3_left := by decide +kernel

private def box5375_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram1_right 0 0 6 8 (-163089952817595) true).map Grid.toRows)
private def box5375_12_gram3_right : Option (Grid 12) := box5375_12_gram3_rightRows.map Grid.ofRows
private theorem box5375_12_gram3_right_eq : splitChild? row5375Orientation.signs box5375_12_gram1_right 0 0 6 8 (-163089952817595) true = box5375_12_gram3_right := by decide +kernel

private def box5375_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram3_left.bind (run row5375Orientation.signs 8 0x8075806370636072506276b865b8807676838362))).map Grid.toRows)
private def box5375_12_gram4_run0 : Option (Grid 12) := box5375_12_gram4_run0Rows.map Grid.ofRows
private theorem box5375_12_gram4_run0_eq : (box5375_12_gram3_left.bind (run row5375Orientation.signs 8 0x8075806370636072506276b865b8807676838362)) = box5375_12_gram4_run0 := by decide +kernel

private def box5375_12_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram4_run0.bind (run row5375Orientation.signs 2 0x80758063))).map Grid.toRows)
private def box5375_12_gram4_run8 : Option (Grid 12) := box5375_12_gram4_run8Rows.map Grid.ofRows
private theorem box5375_12_gram4_run8_eq : (box5375_12_gram4_run0.bind (run row5375Orientation.signs 2 0x80758063)) = box5375_12_gram4_run8 := by decide +kernel

private theorem box5375_12_gram4_run : box5375_12_gram3_left.bind (run row5375Orientation.signs 10 0x8075806370636072506276b865b8807676838362) = box5375_12_gram4_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0x8075806370636072506276b865b8807676838362 box5375_12_gram4_run0_eq (box5375_12_gram4_run8_eq)

def box5375_12_gram4 : Tree 12 := .close 10 0x8075806370636072506276b865b8807676838362
private theorem box5375_12_gram4_checked : box5375_12_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box5375_12_gram4_run (by decide +kernel)

private theorem box5375_12_gram5_run : box5375_12_gram3_right.bind (run row5375Orientation.signs 0 0x0) = box5375_12_gram3_right :=
  run_from_zero row5375Orientation.signs 0 box5375_12_gram3_right

private def box5375_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram3_right 0 0 10 11 (-64782129079490) false).map Grid.toRows)
private def box5375_12_gram5_left : Option (Grid 12) := box5375_12_gram5_leftRows.map Grid.ofRows
private theorem box5375_12_gram5_left_eq : splitChild? row5375Orientation.signs box5375_12_gram3_right 0 0 10 11 (-64782129079490) false = box5375_12_gram5_left := by decide +kernel

private def box5375_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram3_right 0 0 10 11 (-64782129079490) true).map Grid.toRows)
private def box5375_12_gram5_right : Option (Grid 12) := box5375_12_gram5_rightRows.map Grid.ofRows
private theorem box5375_12_gram5_right_eq : splitChild? row5375Orientation.signs box5375_12_gram3_right 0 0 10 11 (-64782129079490) true = box5375_12_gram5_right := by decide +kernel

private def box5375_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0625062605265b8b5a8b5a7b7a8))).map Grid.toRows)
private def box5375_12_gram6_run0 : Option (Grid 12) := box5375_12_gram6_run0Rows.map Grid.ofRows
private theorem box5375_12_gram6_run0_eq : (box5375_12_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0625062605265b8b5a8b5a7b7a8)) = box5375_12_gram6_run0 := by decide +kernel

private theorem box5375_12_gram6_run : box5375_12_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0625062605265b8b5a8b5a7b7a8) = box5375_12_gram6_run0 :=
  box5375_12_gram6_run0_eq

def box5375_12_gram6 : Tree 12 := .close 8 0xb075b0625062605265b8b5a8b5a7b7a8
private theorem box5375_12_gram6_checked : box5375_12_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box5375_12_gram6_run (by decide +kernel)

private def box5375_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7))).map Grid.toRows)
private def box5375_12_gram7_run0 : Option (Grid 12) := box5375_12_gram7_run0Rows.map Grid.ofRows
private theorem box5375_12_gram7_run0_eq : (box5375_12_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7)) = box5375_12_gram7_run0 := by decide +kernel

private theorem box5375_12_gram7_run : box5375_12_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7) = box5375_12_gram7_run0 :=
  box5375_12_gram7_run0_eq

def box5375_12_gram7 : Tree 12 := .close 3 0x65b8b5a8b5a7
private theorem box5375_12_gram7_checked : box5375_12_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box5375_12_gram7_run (by decide +kernel)

def box5375_12_gram5 : Tree 12 := .split 0 0x0 10 11 (-64782129079490) box5375_12_gram6 box5375_12_gram7
private theorem box5375_12_gram5_checked : box5375_12_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box5375_12_gram5_run box5375_12_gram5_left_eq box5375_12_gram5_right_eq box5375_12_gram6_checked box5375_12_gram7_checked

def box5375_12_gram3 : Tree 12 := .split 0 0x0 6 8 (-163089952817595) box5375_12_gram4 box5375_12_gram5
private theorem box5375_12_gram3_checked : box5375_12_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box5375_12_gram3_run box5375_12_gram3_left_eq box5375_12_gram3_right_eq box5375_12_gram4_checked box5375_12_gram5_checked

def box5375_12_gram1 : Tree 12 := .split 21 0x60322130321032612130321032612130321032612130321065a732612130321076b8a687326121303210 10 11 (-102976096674522) box5375_12_gram2 box5375_12_gram3
private theorem box5375_12_gram1_checked : box5375_12_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_12_gram1_run box5375_12_gram1_left_eq box5375_12_gram1_right_eq box5375_12_gram2_checked box5375_12_gram3_checked

private def box5375_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram0_right.bind (run row5375Orientation.signs 8 0x603221303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5375_12_gram8_run0 : Option (Grid 12) := box5375_12_gram8_run0Rows.map Grid.ofRows
private theorem box5375_12_gram8_run0_eq : (box5375_12_gram0_right.bind (run row5375Orientation.signs 8 0x603221303210326121303210326121303210326121303210326121303210)) = box5375_12_gram8_run0 := by decide +kernel

private def box5375_12_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram8_run0.bind (run row5375Orientation.signs 7 0x6032213032103261213032103261))).map Grid.toRows)
private def box5375_12_gram8_run8 : Option (Grid 12) := box5375_12_gram8_run8Rows.map Grid.ofRows
private theorem box5375_12_gram8_run8_eq : (box5375_12_gram8_run0.bind (run row5375Orientation.signs 7 0x6032213032103261213032103261)) = box5375_12_gram8_run8 := by decide +kernel

private theorem box5375_12_gram8_run : box5375_12_gram0_right.bind (run row5375Orientation.signs 15 0x603221303210326121303210326121303210326121303210326121303210) = box5375_12_gram8_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0x603221303210326121303210326121303210326121303210326121303210 box5375_12_gram8_run0_eq (box5375_12_gram8_run8_eq)

private def box5375_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram8_run8 0 0 10 11 (-102976096674522) false).map Grid.toRows)
private def box5375_12_gram8_left : Option (Grid 12) := box5375_12_gram8_leftRows.map Grid.ofRows
private theorem box5375_12_gram8_left_eq : splitChild? row5375Orientation.signs box5375_12_gram8_run8 0 0 10 11 (-102976096674522) false = box5375_12_gram8_left := by decide +kernel

private def box5375_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram8_run8 0 0 10 11 (-102976096674522) true).map Grid.toRows)
private def box5375_12_gram8_right : Option (Grid 12) := box5375_12_gram8_rightRows.map Grid.ofRows
private theorem box5375_12_gram8_right_eq : splitChild? row5375Orientation.signs box5375_12_gram8_run8 0 0 10 11 (-102976096674522) true = box5375_12_gram8_right := by decide +kernel

private def box5375_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram8_left.bind (run row5375Orientation.signs 8 0x407340535062605265b14351503151b7438751b671b5b1545142425142a8a285427551848174a2548261425174a854a842a5b18451848174a4b974a854a8ba8774a5a4b9b7a9b4a965b8b5a8b4a8))).map Grid.toRows)
private def box5375_12_gram9_run0 : Option (Grid 12) := box5375_12_gram9_run0Rows.map Grid.ofRows
private theorem box5375_12_gram9_run0_eq : (box5375_12_gram8_left.bind (run row5375Orientation.signs 8 0x407340535062605265b14351503151b7438751b671b5b1545142425142a8a285427551848174a2548261425174a854a842a5b18451848174a4b974a854a8ba8774a5a4b9b7a9b4a965b8b5a8b4a8)) = box5375_12_gram9_run0 := by decide +kernel

private def box5375_12_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram9_run0.bind (run row5375Orientation.signs 8 0x407340535062605265b14351503151b7438751b671b5b1545142425142a8a285427551848174a2548261425174a854a842a5b18451848174a4b974a854a8))).map Grid.toRows)
private def box5375_12_gram9_run8 : Option (Grid 12) := box5375_12_gram9_run8Rows.map Grid.ofRows
private theorem box5375_12_gram9_run8_eq : (box5375_12_gram9_run0.bind (run row5375Orientation.signs 8 0x407340535062605265b14351503151b7438751b671b5b1545142425142a8a285427551848174a2548261425174a854a842a5b18451848174a4b974a854a8)) = box5375_12_gram9_run8 := by decide +kernel

private def box5375_12_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram9_run8.bind (run row5375Orientation.signs 8 0x407340535062605265b14351503151b7438751b671b5b1545142425142a8a285427551848174a2548261425174a8))).map Grid.toRows)
private def box5375_12_gram9_run16 : Option (Grid 12) := box5375_12_gram9_run16Rows.map Grid.ofRows
private theorem box5375_12_gram9_run16_eq : (box5375_12_gram9_run8.bind (run row5375Orientation.signs 8 0x407340535062605265b14351503151b7438751b671b5b1545142425142a8a285427551848174a2548261425174a8)) = box5375_12_gram9_run16 := by decide +kernel

private def box5375_12_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram9_run16.bind (run row5375Orientation.signs 8 0x407340535062605265b14351503151b7438751b671b5b1545142425142a8))).map Grid.toRows)
private def box5375_12_gram9_run24 : Option (Grid 12) := box5375_12_gram9_run24Rows.map Grid.ofRows
private theorem box5375_12_gram9_run24_eq : (box5375_12_gram9_run16.bind (run row5375Orientation.signs 8 0x407340535062605265b14351503151b7438751b671b5b1545142425142a8)) = box5375_12_gram9_run24 := by decide +kernel

private def box5375_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram9_run24.bind (run row5375Orientation.signs 7 0x407340535062605265b143515031))).map Grid.toRows)
private def box5375_12_gram9_run32 : Option (Grid 12) := box5375_12_gram9_run32Rows.map Grid.ofRows
private theorem box5375_12_gram9_run32_eq : (box5375_12_gram9_run24.bind (run row5375Orientation.signs 7 0x407340535062605265b143515031)) = box5375_12_gram9_run32 := by decide +kernel

private theorem box5375_12_gram9_run : box5375_12_gram8_left.bind (run row5375Orientation.signs 39 0x407340535062605265b14351503151b7438751b671b5b1545142425142a8a285427551848174a2548261425174a854a842a5b18451848174a4b974a854a8ba8774a5a4b9b7a9b4a965b8b5a8b4a8) = box5375_12_gram9_run32 :=
  run_from_eq row5375Orientation.signs 8 31 0x407340535062605265b14351503151b7438751b671b5b1545142425142a8a285427551848174a2548261425174a854a842a5b18451848174a4b974a854a8ba8774a5a4b9b7a9b4a965b8b5a8b4a8 box5375_12_gram9_run0_eq (run_from_eq row5375Orientation.signs 8 23 0x407340535062605265b14351503151b7438751b671b5b1545142425142a8a285427551848174a2548261425174a854a842a5b18451848174a4b974a854a8 box5375_12_gram9_run8_eq (run_from_eq row5375Orientation.signs 8 15 0x407340535062605265b14351503151b7438751b671b5b1545142425142a8a285427551848174a2548261425174a8 box5375_12_gram9_run16_eq (run_from_eq row5375Orientation.signs 8 7 0x407340535062605265b14351503151b7438751b671b5b1545142425142a8 box5375_12_gram9_run24_eq (box5375_12_gram9_run32_eq))))

def box5375_12_gram9 : Tree 12 := .close 39 0x407340535062605265b14351503151b7438751b671b5b1545142425142a8a285427551848174a2548261425174a854a842a5b18451848174a4b974a854a8ba8774a5a4b9b7a9b4a965b8b5a8b4a8
private theorem box5375_12_gram9_checked : box5375_12_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box5375_12_gram9_run (by decide +kernel)

private theorem box5375_12_gram10_run : box5375_12_gram8_right.bind (run row5375Orientation.signs 0 0x0) = box5375_12_gram8_right :=
  run_from_zero row5375Orientation.signs 0 box5375_12_gram8_right

private def box5375_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram8_right 0 0 6 8 (-72088758595504) false).map Grid.toRows)
private def box5375_12_gram10_left : Option (Grid 12) := box5375_12_gram10_leftRows.map Grid.ofRows
private theorem box5375_12_gram10_left_eq : splitChild? row5375Orientation.signs box5375_12_gram8_right 0 0 6 8 (-72088758595504) false = box5375_12_gram10_left := by decide +kernel

private def box5375_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram8_right 0 0 6 8 (-72088758595504) true).map Grid.toRows)
private def box5375_12_gram10_right : Option (Grid 12) := box5375_12_gram10_rightRows.map Grid.ofRows
private theorem box5375_12_gram10_right_eq : splitChild? row5375Orientation.signs box5375_12_gram8_right 0 0 6 8 (-72088758595504) true = box5375_12_gram10_right := by decide +kernel

private theorem box5375_12_gram11_run : box5375_12_gram10_left.bind (run row5375Orientation.signs 0 0x0) = box5375_12_gram10_left :=
  run_from_zero row5375Orientation.signs 0 box5375_12_gram10_left

private def box5375_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram10_left 0 0 10 11 (-64782129079490) false).map Grid.toRows)
private def box5375_12_gram11_left : Option (Grid 12) := box5375_12_gram11_leftRows.map Grid.ofRows
private theorem box5375_12_gram11_left_eq : splitChild? row5375Orientation.signs box5375_12_gram10_left 0 0 10 11 (-64782129079490) false = box5375_12_gram11_left := by decide +kernel

private def box5375_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram10_left 0 0 10 11 (-64782129079490) true).map Grid.toRows)
private def box5375_12_gram11_right : Option (Grid 12) := box5375_12_gram11_rightRows.map Grid.ofRows
private theorem box5375_12_gram11_right_eq : splitChild? row5375Orientation.signs box5375_12_gram10_left 0 0 10 11 (-64782129079490) true = box5375_12_gram11_right := by decide +kernel

private def box5375_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram11_left.bind (run row5375Orientation.signs 8 0xa685a153516265b8b5a8a3b7b5a7a4b9b7a8b4a8))).map Grid.toRows)
private def box5375_12_gram12_run0 : Option (Grid 12) := box5375_12_gram12_run0Rows.map Grid.ofRows
private theorem box5375_12_gram12_run0_eq : (box5375_12_gram11_left.bind (run row5375Orientation.signs 8 0xa685a153516265b8b5a8a3b7b5a7a4b9b7a8b4a8)) = box5375_12_gram12_run0 := by decide +kernel

private def box5375_12_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram12_run0.bind (run row5375Orientation.signs 2 0xa685a153))).map Grid.toRows)
private def box5375_12_gram12_run8 : Option (Grid 12) := box5375_12_gram12_run8Rows.map Grid.ofRows
private theorem box5375_12_gram12_run8_eq : (box5375_12_gram12_run0.bind (run row5375Orientation.signs 2 0xa685a153)) = box5375_12_gram12_run8 := by decide +kernel

private theorem box5375_12_gram12_run : box5375_12_gram11_left.bind (run row5375Orientation.signs 10 0xa685a153516265b8b5a8a3b7b5a7a4b9b7a8b4a8) = box5375_12_gram12_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0xa685a153516265b8b5a8a3b7b5a7a4b9b7a8b4a8 box5375_12_gram12_run0_eq (box5375_12_gram12_run8_eq)

private def box5375_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram12_run8 0 0 6 8 (-94839057151027) false).map Grid.toRows)
private def box5375_12_gram12_left : Option (Grid 12) := box5375_12_gram12_leftRows.map Grid.ofRows
private theorem box5375_12_gram12_left_eq : splitChild? row5375Orientation.signs box5375_12_gram12_run8 0 0 6 8 (-94839057151027) false = box5375_12_gram12_left := by decide +kernel

private def box5375_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram12_run8 0 0 6 8 (-94839057151027) true).map Grid.toRows)
private def box5375_12_gram12_right : Option (Grid 12) := box5375_12_gram12_rightRows.map Grid.ofRows
private theorem box5375_12_gram12_right_eq : splitChild? row5375Orientation.signs box5375_12_gram12_run8 0 0 6 8 (-94839057151027) true = box5375_12_gram12_right := by decide +kernel

private def box5375_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram12_left.bind (run row5375Orientation.signs 8 0x53415130431040755062605265b865a8a687))).map Grid.toRows)
private def box5375_12_gram13_run0 : Option (Grid 12) := box5375_12_gram13_run0Rows.map Grid.ofRows
private theorem box5375_12_gram13_run0_eq : (box5375_12_gram12_left.bind (run row5375Orientation.signs 8 0x53415130431040755062605265b865a8a687)) = box5375_12_gram13_run0 := by decide +kernel

private def box5375_12_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram13_run0.bind (run row5375Orientation.signs 1 0x5341))).map Grid.toRows)
private def box5375_12_gram13_run8 : Option (Grid 12) := box5375_12_gram13_run8Rows.map Grid.ofRows
private theorem box5375_12_gram13_run8_eq : (box5375_12_gram13_run0.bind (run row5375Orientation.signs 1 0x5341)) = box5375_12_gram13_run8 := by decide +kernel

private theorem box5375_12_gram13_run : box5375_12_gram12_left.bind (run row5375Orientation.signs 9 0x53415130431040755062605265b865a8a687) = box5375_12_gram13_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x53415130431040755062605265b865a8a687 box5375_12_gram13_run0_eq (box5375_12_gram13_run8_eq)

def box5375_12_gram13 : Tree 12 := .close 9 0x53415130431040755062605265b865a8a687
private theorem box5375_12_gram13_checked : box5375_12_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box5375_12_gram13_run (by decide +kernel)

private def box5375_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram12_right.bind (run row5375Orientation.signs 5 0xb06281a6b286a173a6b8))).map Grid.toRows)
private def box5375_12_gram14_run0 : Option (Grid 12) := box5375_12_gram14_run0Rows.map Grid.ofRows
private theorem box5375_12_gram14_run0_eq : (box5375_12_gram12_right.bind (run row5375Orientation.signs 5 0xb06281a6b286a173a6b8)) = box5375_12_gram14_run0 := by decide +kernel

private theorem box5375_12_gram14_run : box5375_12_gram12_right.bind (run row5375Orientation.signs 5 0xb06281a6b286a173a6b8) = box5375_12_gram14_run0 :=
  box5375_12_gram14_run0_eq

private def box5375_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram14_run0 0 0 10 11 (-83879112877006) false).map Grid.toRows)
private def box5375_12_gram14_left : Option (Grid 12) := box5375_12_gram14_leftRows.map Grid.ofRows
private theorem box5375_12_gram14_left_eq : splitChild? row5375Orientation.signs box5375_12_gram14_run0 0 0 10 11 (-83879112877006) false = box5375_12_gram14_left := by decide +kernel

private def box5375_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram14_run0 0 0 10 11 (-83879112877006) true).map Grid.toRows)
private def box5375_12_gram14_right : Option (Grid 12) := box5375_12_gram14_rightRows.map Grid.ofRows
private theorem box5375_12_gram14_right_eq : splitChild? row5375Orientation.signs box5375_12_gram14_run0 0 0 10 11 (-83879112877006) true = box5375_12_gram14_right := by decide +kernel

private def box5375_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram14_left.bind (run row5375Orientation.signs 8 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a173716397ba96baa4b9a6b865b864b8b7a876a8b5a8b4a8a3b7))).map Grid.toRows)
private def box5375_12_gram15_run0 : Option (Grid 12) := box5375_12_gram15_run0Rows.map Grid.ofRows
private theorem box5375_12_gram15_run0_eq : (box5375_12_gram14_left.bind (run row5375Orientation.signs 8 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a173716397ba96baa4b9a6b865b864b8b7a876a8b5a8b4a8a3b7)) = box5375_12_gram15_run0 := by decide +kernel

private def box5375_12_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram15_run0.bind (run row5375Orientation.signs 8 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a173716397ba96baa4b9))).map Grid.toRows)
private def box5375_12_gram15_run8 : Option (Grid 12) := box5375_12_gram15_run8Rows.map Grid.ofRows
private theorem box5375_12_gram15_run8_eq : (box5375_12_gram15_run0.bind (run row5375Orientation.signs 8 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a173716397ba96baa4b9)) = box5375_12_gram15_run8 := by decide +kernel

private def box5375_12_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram15_run8.bind (run row5375Orientation.signs 8 0x654164b8b4a851b75187b1a681a6719691a4))).map Grid.toRows)
private def box5375_12_gram15_run16 : Option (Grid 12) := box5375_12_gram15_run16Rows.map Grid.ofRows
private theorem box5375_12_gram15_run16_eq : (box5375_12_gram15_run8.bind (run row5375Orientation.signs 8 0x654164b8b4a851b75187b1a681a6719691a4)) = box5375_12_gram15_run16 := by decide +kernel

private def box5375_12_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram15_run16.bind (run row5375Orientation.signs 1 0x6541))).map Grid.toRows)
private def box5375_12_gram15_run24 : Option (Grid 12) := box5375_12_gram15_run24Rows.map Grid.ofRows
private theorem box5375_12_gram15_run24_eq : (box5375_12_gram15_run16.bind (run row5375Orientation.signs 1 0x6541)) = box5375_12_gram15_run24 := by decide +kernel

private theorem box5375_12_gram15_run : box5375_12_gram14_left.bind (run row5375Orientation.signs 25 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a173716397ba96baa4b9a6b865b864b8b7a876a8b5a8b4a8a3b7) = box5375_12_gram15_run24 :=
  run_from_eq row5375Orientation.signs 8 17 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a173716397ba96baa4b9a6b865b864b8b7a876a8b5a8b4a8a3b7 box5375_12_gram15_run0_eq (run_from_eq row5375Orientation.signs 8 9 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a173716397ba96baa4b9 box5375_12_gram15_run8_eq (run_from_eq row5375Orientation.signs 8 1 0x654164b8b4a851b75187b1a681a6719691a4 box5375_12_gram15_run16_eq (box5375_12_gram15_run24_eq)))

def box5375_12_gram15 : Tree 12 := .close 25 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a173716397ba96baa4b9a6b865b864b8b7a876a8b5a8b4a8a3b7
private theorem box5375_12_gram15_checked : box5375_12_gram15.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box5375_12_gram15_run (by decide +kernel)

private def box5375_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram14_right.bind (run row5375Orientation.signs 8 0x531051b750b75187b1a681a67196b075b184a164a154915481545162506297ba96ba76ba95baa6b865b864b854b8b7a8b5a8b4a8))).map Grid.toRows)
private def box5375_12_gram16_run0 : Option (Grid 12) := box5375_12_gram16_run0Rows.map Grid.ofRows
private theorem box5375_12_gram16_run0_eq : (box5375_12_gram14_right.bind (run row5375Orientation.signs 8 0x531051b750b75187b1a681a67196b075b184a164a154915481545162506297ba96ba76ba95baa6b865b864b854b8b7a8b5a8b4a8)) = box5375_12_gram16_run0 := by decide +kernel

private def box5375_12_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram16_run0.bind (run row5375Orientation.signs 8 0x531051b750b75187b1a681a67196b075b184a164a154915481545162506297ba96ba76ba))).map Grid.toRows)
private def box5375_12_gram16_run8 : Option (Grid 12) := box5375_12_gram16_run8Rows.map Grid.ofRows
private theorem box5375_12_gram16_run8_eq : (box5375_12_gram16_run0.bind (run row5375Orientation.signs 8 0x531051b750b75187b1a681a67196b075b184a164a154915481545162506297ba96ba76ba)) = box5375_12_gram16_run8 := by decide +kernel

private def box5375_12_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram16_run8.bind (run row5375Orientation.signs 8 0x531051b750b75187b1a681a67196b075b184a164))).map Grid.toRows)
private def box5375_12_gram16_run16 : Option (Grid 12) := box5375_12_gram16_run16Rows.map Grid.ofRows
private theorem box5375_12_gram16_run16_eq : (box5375_12_gram16_run8.bind (run row5375Orientation.signs 8 0x531051b750b75187b1a681a67196b075b184a164)) = box5375_12_gram16_run16 := by decide +kernel

private def box5375_12_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram16_run16.bind (run row5375Orientation.signs 2 0x531051b7))).map Grid.toRows)
private def box5375_12_gram16_run24 : Option (Grid 12) := box5375_12_gram16_run24Rows.map Grid.ofRows
private theorem box5375_12_gram16_run24_eq : (box5375_12_gram16_run16.bind (run row5375Orientation.signs 2 0x531051b7)) = box5375_12_gram16_run24 := by decide +kernel

private theorem box5375_12_gram16_run : box5375_12_gram14_right.bind (run row5375Orientation.signs 26 0x531051b750b75187b1a681a67196b075b184a164a154915481545162506297ba96ba76ba95baa6b865b864b854b8b7a8b5a8b4a8) = box5375_12_gram16_run24 :=
  run_from_eq row5375Orientation.signs 8 18 0x531051b750b75187b1a681a67196b075b184a164a154915481545162506297ba96ba76ba95baa6b865b864b854b8b7a8b5a8b4a8 box5375_12_gram16_run0_eq (run_from_eq row5375Orientation.signs 8 10 0x531051b750b75187b1a681a67196b075b184a164a154915481545162506297ba96ba76ba box5375_12_gram16_run8_eq (run_from_eq row5375Orientation.signs 8 2 0x531051b750b75187b1a681a67196b075b184a164 box5375_12_gram16_run16_eq (box5375_12_gram16_run24_eq)))

def box5375_12_gram16 : Tree 12 := .close 26 0x531051b750b75187b1a681a67196b075b184a164a154915481545162506297ba96ba76ba95baa6b865b864b854b8b7a8b5a8b4a8
private theorem box5375_12_gram16_checked : box5375_12_gram16.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box5375_12_gram16_run (by decide +kernel)

def box5375_12_gram14 : Tree 12 := .split 5 0xb06281a6b286a173a6b8 10 11 (-83879112877006) box5375_12_gram15 box5375_12_gram16
private theorem box5375_12_gram14_checked : box5375_12_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box5375_12_gram14_run box5375_12_gram14_left_eq box5375_12_gram14_right_eq box5375_12_gram15_checked box5375_12_gram16_checked

def box5375_12_gram12 : Tree 12 := .split 10 0xa685a153516265b8b5a8a3b7b5a7a4b9b7a8b4a8 6 8 (-94839057151027) box5375_12_gram13 box5375_12_gram14
private theorem box5375_12_gram12_checked : box5375_12_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box5375_12_gram12_run box5375_12_gram12_left_eq box5375_12_gram12_right_eq box5375_12_gram13_checked box5375_12_gram14_checked

private def box5375_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b854b8b5a8b5a7))).map Grid.toRows)
private def box5375_12_gram17_run0 : Option (Grid 12) := box5375_12_gram17_run0Rows.map Grid.ofRows
private theorem box5375_12_gram17_run0_eq : (box5375_12_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b854b8b5a8b5a7)) = box5375_12_gram17_run0 := by decide +kernel

private def box5375_12_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram17_run0.bind (run row5375Orientation.signs 6 0x4031437074504350431054b8))).map Grid.toRows)
private def box5375_12_gram17_run8 : Option (Grid 12) := box5375_12_gram17_run8Rows.map Grid.ofRows
private theorem box5375_12_gram17_run8_eq : (box5375_12_gram17_run0.bind (run row5375Orientation.signs 6 0x4031437074504350431054b8)) = box5375_12_gram17_run8 := by decide +kernel

private theorem box5375_12_gram17_run : box5375_12_gram11_right.bind (run row5375Orientation.signs 14 0x4031437074504350431054b8b49540755062605265b854b8b5a8b5a7) = box5375_12_gram17_run8 :=
  run_from_eq row5375Orientation.signs 8 6 0x4031437074504350431054b8b49540755062605265b854b8b5a8b5a7 box5375_12_gram17_run0_eq (box5375_12_gram17_run8_eq)

def box5375_12_gram17 : Tree 12 := .close 14 0x4031437074504350431054b8b49540755062605265b854b8b5a8b5a7
private theorem box5375_12_gram17_checked : box5375_12_gram17.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box5375_12_gram17_run (by decide +kernel)

def box5375_12_gram11 : Tree 12 := .split 0 0x0 10 11 (-64782129079490) box5375_12_gram12 box5375_12_gram17
private theorem box5375_12_gram11_checked : box5375_12_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box5375_12_gram11_run box5375_12_gram11_left_eq box5375_12_gram11_right_eq box5375_12_gram12_checked box5375_12_gram17_checked

private theorem box5375_12_gram18_run : box5375_12_gram10_right.bind (run row5375Orientation.signs 0 0x0) = box5375_12_gram10_right :=
  run_from_zero row5375Orientation.signs 0 box5375_12_gram10_right

private def box5375_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram10_right 0 0 10 11 (-64782129079490) false).map Grid.toRows)
private def box5375_12_gram18_left : Option (Grid 12) := box5375_12_gram18_leftRows.map Grid.ofRows
private theorem box5375_12_gram18_left_eq : splitChild? row5375Orientation.signs box5375_12_gram10_right 0 0 10 11 (-64782129079490) false = box5375_12_gram18_left := by decide +kernel

private def box5375_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram10_right 0 0 10 11 (-64782129079490) true).map Grid.toRows)
private def box5375_12_gram18_right : Option (Grid 12) := box5375_12_gram18_rightRows.map Grid.ofRows
private theorem box5375_12_gram18_right_eq : splitChild? row5375Orientation.signs box5375_12_gram10_right 0 0 10 11 (-64782129079490) true = box5375_12_gram18_right := by decide +kernel

private def box5375_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram18_left.bind (run row5375Orientation.signs 8 0x716376b3b376b5a8a3b783b7b5a7a4b9b7a8b4a8))).map Grid.toRows)
private def box5375_12_gram19_run0 : Option (Grid 12) := box5375_12_gram19_run0Rows.map Grid.ofRows
private theorem box5375_12_gram19_run0_eq : (box5375_12_gram18_left.bind (run row5375Orientation.signs 8 0x716376b3b376b5a8a3b783b7b5a7a4b9b7a8b4a8)) = box5375_12_gram19_run0 := by decide +kernel

private def box5375_12_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram19_run0.bind (run row5375Orientation.signs 2 0x716376b3))).map Grid.toRows)
private def box5375_12_gram19_run8 : Option (Grid 12) := box5375_12_gram19_run8Rows.map Grid.ofRows
private theorem box5375_12_gram19_run8_eq : (box5375_12_gram19_run0.bind (run row5375Orientation.signs 2 0x716376b3)) = box5375_12_gram19_run8 := by decide +kernel

private theorem box5375_12_gram19_run : box5375_12_gram18_left.bind (run row5375Orientation.signs 10 0x716376b3b376b5a8a3b783b7b5a7a4b9b7a8b4a8) = box5375_12_gram19_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0x716376b3b376b5a8a3b783b7b5a7a4b9b7a8b4a8 box5375_12_gram19_run0_eq (box5375_12_gram19_run8_eq)

private def box5375_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram19_run8 0 0 6 8 (-49338460039981) false).map Grid.toRows)
private def box5375_12_gram19_left : Option (Grid 12) := box5375_12_gram19_leftRows.map Grid.ofRows
private theorem box5375_12_gram19_left_eq : splitChild? row5375Orientation.signs box5375_12_gram19_run8 0 0 6 8 (-49338460039981) false = box5375_12_gram19_left := by decide +kernel

private def box5375_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram19_run8 0 0 6 8 (-49338460039981) true).map Grid.toRows)
private def box5375_12_gram19_right : Option (Grid 12) := box5375_12_gram19_rightRows.map Grid.ofRows
private theorem box5375_12_gram19_right_eq : splitChild? row5375Orientation.signs box5375_12_gram19_run8 0 0 6 8 (-49338460039981) true = box5375_12_gram19_right := by decide +kernel

private def box5375_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram19_left.bind (run row5375Orientation.signs 4 0xb062b286a6858261))).map Grid.toRows)
private def box5375_12_gram20_run0 : Option (Grid 12) := box5375_12_gram20_run0Rows.map Grid.ofRows
private theorem box5375_12_gram20_run0_eq : (box5375_12_gram19_left.bind (run row5375Orientation.signs 4 0xb062b286a6858261)) = box5375_12_gram20_run0 := by decide +kernel

private theorem box5375_12_gram20_run : box5375_12_gram19_left.bind (run row5375Orientation.signs 4 0xb062b286a6858261) = box5375_12_gram20_run0 :=
  box5375_12_gram20_run0_eq

private def box5375_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram20_run0 0 0 10 11 (-83879112877006) false).map Grid.toRows)
private def box5375_12_gram20_left : Option (Grid 12) := box5375_12_gram20_leftRows.map Grid.ofRows
private theorem box5375_12_gram20_left_eq : splitChild? row5375Orientation.signs box5375_12_gram20_run0 0 0 10 11 (-83879112877006) false = box5375_12_gram20_left := by decide +kernel

private def box5375_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram20_run0 0 0 10 11 (-83879112877006) true).map Grid.toRows)
private def box5375_12_gram20_right : Option (Grid 12) := box5375_12_gram20_rightRows.map Grid.ofRows
private theorem box5375_12_gram20_right_eq : splitChild? row5375Orientation.signs box5375_12_gram20_run0 0 0 10 11 (-83879112877006) true = box5375_12_gram20_right := by decide +kernel

private def box5375_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram20_left.bind (run row5375Orientation.signs 8 0x304143a8a3b740b783a7b37676b3a4b976a8b4a874a8a3b7b37674a57685b072a4b9a6b865b8b7a8b5a8b4a8))).map Grid.toRows)
private def box5375_12_gram21_run0 : Option (Grid 12) := box5375_12_gram21_run0Rows.map Grid.ofRows
private theorem box5375_12_gram21_run0_eq : (box5375_12_gram20_left.bind (run row5375Orientation.signs 8 0x304143a8a3b740b783a7b37676b3a4b976a8b4a874a8a3b7b37674a57685b072a4b9a6b865b8b7a8b5a8b4a8)) = box5375_12_gram21_run0 := by decide +kernel

private def box5375_12_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram21_run0.bind (run row5375Orientation.signs 8 0x304143a8a3b740b783a7b37676b3a4b976a8b4a874a8a3b7b37674a5))).map Grid.toRows)
private def box5375_12_gram21_run8 : Option (Grid 12) := box5375_12_gram21_run8Rows.map Grid.ofRows
private theorem box5375_12_gram21_run8_eq : (box5375_12_gram21_run0.bind (run row5375Orientation.signs 8 0x304143a8a3b740b783a7b37676b3a4b976a8b4a874a8a3b7b37674a5)) = box5375_12_gram21_run8 := by decide +kernel

private def box5375_12_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram21_run8.bind (run row5375Orientation.signs 6 0x304143a8a3b740b783a7b376))).map Grid.toRows)
private def box5375_12_gram21_run16 : Option (Grid 12) := box5375_12_gram21_run16Rows.map Grid.ofRows
private theorem box5375_12_gram21_run16_eq : (box5375_12_gram21_run8.bind (run row5375Orientation.signs 6 0x304143a8a3b740b783a7b376)) = box5375_12_gram21_run16 := by decide +kernel

private theorem box5375_12_gram21_run : box5375_12_gram20_left.bind (run row5375Orientation.signs 22 0x304143a8a3b740b783a7b37676b3a4b976a8b4a874a8a3b7b37674a57685b072a4b9a6b865b8b7a8b5a8b4a8) = box5375_12_gram21_run16 :=
  run_from_eq row5375Orientation.signs 8 14 0x304143a8a3b740b783a7b37676b3a4b976a8b4a874a8a3b7b37674a57685b072a4b9a6b865b8b7a8b5a8b4a8 box5375_12_gram21_run0_eq (run_from_eq row5375Orientation.signs 8 6 0x304143a8a3b740b783a7b37676b3a4b976a8b4a874a8a3b7b37674a5 box5375_12_gram21_run8_eq (box5375_12_gram21_run16_eq))

def box5375_12_gram21 : Tree 12 := .close 22 0x304143a8a3b740b783a7b37676b3a4b976a8b4a874a8a3b7b37674a57685b072a4b9a6b865b8b7a8b5a8b4a8
private theorem box5375_12_gram21_checked : box5375_12_gram21.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box5375_12_gram21_run (by decide +kernel)

private def box5375_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram20_right.bind (run row5375Orientation.signs 8 0x918681949184816298ba82b5987597ba96ba95baa6b8b5a8))).map Grid.toRows)
private def box5375_12_gram22_run0 : Option (Grid 12) := box5375_12_gram22_run0Rows.map Grid.ofRows
private theorem box5375_12_gram22_run0_eq : (box5375_12_gram20_right.bind (run row5375Orientation.signs 8 0x918681949184816298ba82b5987597ba96ba95baa6b8b5a8)) = box5375_12_gram22_run0 := by decide +kernel

private def box5375_12_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram22_run0.bind (run row5375Orientation.signs 4 0x9186819491848162))).map Grid.toRows)
private def box5375_12_gram22_run8 : Option (Grid 12) := box5375_12_gram22_run8Rows.map Grid.ofRows
private theorem box5375_12_gram22_run8_eq : (box5375_12_gram22_run0.bind (run row5375Orientation.signs 4 0x9186819491848162)) = box5375_12_gram22_run8 := by decide +kernel

private theorem box5375_12_gram22_run : box5375_12_gram20_right.bind (run row5375Orientation.signs 12 0x918681949184816298ba82b5987597ba96ba95baa6b8b5a8) = box5375_12_gram22_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x918681949184816298ba82b5987597ba96ba95baa6b8b5a8 box5375_12_gram22_run0_eq (box5375_12_gram22_run8_eq)

def box5375_12_gram22 : Tree 12 := .close 12 0x918681949184816298ba82b5987597ba96ba95baa6b8b5a8
private theorem box5375_12_gram22_checked : box5375_12_gram22.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box5375_12_gram22_run (by decide +kernel)

def box5375_12_gram20 : Tree 12 := .split 4 0xb062b286a6858261 10 11 (-83879112877006) box5375_12_gram21 box5375_12_gram22
private theorem box5375_12_gram20_checked : box5375_12_gram20.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box5375_12_gram20_run box5375_12_gram20_left_eq box5375_12_gram20_right_eq box5375_12_gram21_checked box5375_12_gram22_checked

private def box5375_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram19_right.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b3425176a8a6875186b37651a476b376a8a1b7a687a186b376b18476b3a173816276a883a7a387b37664b57685a38583658265b162a6b865b864b8b286b186a6858261))).map Grid.toRows)
private def box5375_12_gram23_run0 : Option (Grid 12) := box5375_12_gram23_run0Rows.map Grid.ofRows
private theorem box5375_12_gram23_run0_eq : (box5375_12_gram19_right.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b3425176a8a6875186b37651a476b376a8a1b7a687a186b376b18476b3a173816276a883a7a387b37664b57685a38583658265b162a6b865b864b8b286b186a6858261)) = box5375_12_gram23_run0 := by decide +kernel

private def box5375_12_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram23_run0.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b3425176a8a6875186b37651a476b376a8a1b7a687a186b376b18476b3a173816276a883a7a387b37664b57685a38583658265))).map Grid.toRows)
private def box5375_12_gram23_run8 : Option (Grid 12) := box5375_12_gram23_run8Rows.map Grid.ofRows
private theorem box5375_12_gram23_run8_eq : (box5375_12_gram23_run0.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b3425176a8a6875186b37651a476b376a8a1b7a687a186b376b18476b3a173816276a883a7a387b37664b57685a38583658265)) = box5375_12_gram23_run8 := by decide +kernel

private def box5375_12_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram23_run8.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b3425176a8a6875186b37651a476b376a8a1b7a687a186b376b18476b3a173816276a8))).map Grid.toRows)
private def box5375_12_gram23_run16 : Option (Grid 12) := box5375_12_gram23_run16Rows.map Grid.ofRows
private theorem box5375_12_gram23_run16_eq : (box5375_12_gram23_run8.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b3425176a8a6875186b37651a476b376a8a1b7a687a186b376b18476b3a173816276a8)) = box5375_12_gram23_run16 := by decide +kernel

private def box5375_12_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram23_run16.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b3425176a8a6875186b37651a476b376a8a1b7))).map Grid.toRows)
private def box5375_12_gram23_run24 : Option (Grid 12) := box5375_12_gram23_run24Rows.map Grid.ofRows
private theorem box5375_12_gram23_run24_eq : (box5375_12_gram23_run16.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b3425176a8a6875186b37651a476b376a8a1b7)) = box5375_12_gram23_run24 := by decide +kernel

private def box5375_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram23_run24.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b34251))).map Grid.toRows)
private def box5375_12_gram23_run32 : Option (Grid 12) := box5375_12_gram23_run32Rows.map Grid.ofRows
private theorem box5375_12_gram23_run32_eq : (box5375_12_gram23_run24.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b34251)) = box5375_12_gram23_run32 := by decide +kernel

private def box5375_12_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram23_run32.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b382614021))).map Grid.toRows)
private def box5375_12_gram23_run40 : Option (Grid 12) := box5375_12_gram23_run40Rows.map Grid.ofRows
private theorem box5375_12_gram23_run40_eq : (box5375_12_gram23_run32.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b382614021)) = box5375_12_gram23_run40 := by decide +kernel

private def box5375_12_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram23_run40.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a6))).map Grid.toRows)
private def box5375_12_gram23_run48 : Option (Grid 12) := box5375_12_gram23_run48Rows.map Grid.ofRows
private theorem box5375_12_gram23_run48_eq : (box5375_12_gram23_run40.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a6)) = box5375_12_gram23_run48 := by decide +kernel

private def box5375_12_gram23_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram23_run48.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a387))).map Grid.toRows)
private def box5375_12_gram23_run56 : Option (Grid 12) := box5375_12_gram23_run56Rows.map Grid.ofRows
private theorem box5375_12_gram23_run56_eq : (box5375_12_gram23_run48.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a387)) = box5375_12_gram23_run56 := by decide +kernel

private def box5375_12_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram23_run56.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387))).map Grid.toRows)
private def box5375_12_gram23_run64 : Option (Grid 12) := box5375_12_gram23_run64Rows.map Grid.ofRows
private theorem box5375_12_gram23_run64_eq : (box5375_12_gram23_run56.bind (run row5375Orientation.signs 8 0x32b7a687a387b3a683a6b28643b576b3a687a3875387)) = box5375_12_gram23_run64 := by decide +kernel

private def box5375_12_gram23_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram23_run64.bind (run row5375Orientation.signs 3 0x32b7a687a387))).map Grid.toRows)
private def box5375_12_gram23_run72 : Option (Grid 12) := box5375_12_gram23_run72Rows.map Grid.ofRows
private theorem box5375_12_gram23_run72_eq : (box5375_12_gram23_run64.bind (run row5375Orientation.signs 3 0x32b7a687a387)) = box5375_12_gram23_run72 := by decide +kernel

private theorem box5375_12_gram23_run : box5375_12_gram19_right.bind (run row5375Orientation.signs 75 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b3425176a8a6875186b37651a476b376a8a1b7a687a186b376b18476b3a173816276a883a7a387b37664b57685a38583658265b162a6b865b864b8b286b186a6858261) = box5375_12_gram23_run72 :=
  run_from_eq row5375Orientation.signs 8 67 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b3425176a8a6875186b37651a476b376a8a1b7a687a186b376b18476b3a173816276a883a7a387b37664b57685a38583658265b162a6b865b864b8b286b186a6858261 box5375_12_gram23_run0_eq (run_from_eq row5375Orientation.signs 8 59 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b3425176a8a6875186b37651a476b376a8a1b7a687a186b376b18476b3a173816276a883a7a387b37664b57685a38583658265 box5375_12_gram23_run8_eq (run_from_eq row5375Orientation.signs 8 51 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b3425176a8a6875186b37651a476b376a8a1b7a687a186b376b18476b3a173816276a8 box5375_12_gram23_run16_eq (run_from_eq row5375Orientation.signs 8 43 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b3425176a8a6875186b37651a476b376a8a1b7 box5375_12_gram23_run24_eq (run_from_eq row5375Orientation.signs 8 35 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b34251 box5375_12_gram23_run32_eq (run_from_eq row5375Orientation.signs 8 27 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b382614021 box5375_12_gram23_run40_eq (run_from_eq row5375Orientation.signs 8 19 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a6 box5375_12_gram23_run48_eq (run_from_eq row5375Orientation.signs 8 11 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a387 box5375_12_gram23_run56_eq (run_from_eq row5375Orientation.signs 8 3 0x32b7a687a387b3a683a6b28643b576b3a687a3875387 box5375_12_gram23_run64_eq (box5375_12_gram23_run72_eq)))))))))

private def box5375_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram23_run72 0 0 10 11 (-83879112877006) false).map Grid.toRows)
private def box5375_12_gram23_left : Option (Grid 12) := box5375_12_gram23_leftRows.map Grid.ofRows
private theorem box5375_12_gram23_left_eq : splitChild? row5375Orientation.signs box5375_12_gram23_run72 0 0 10 11 (-83879112877006) false = box5375_12_gram23_left := by decide +kernel

private def box5375_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram23_run72 0 0 10 11 (-83879112877006) true).map Grid.toRows)
private def box5375_12_gram23_right : Option (Grid 12) := box5375_12_gram23_rightRows.map Grid.ofRows
private theorem box5375_12_gram23_right_eq : splitChild? row5375Orientation.signs box5375_12_gram23_run72 0 0 10 11 (-83879112877006) true = box5375_12_gram23_right := by decide +kernel

private def box5375_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram23_left.bind (run row5375Orientation.signs 8 0x618481646452423121304310321043baa4b954b8b4a864a8a3b732b7a687a387b3a683a6b28676b38261403121304310))).map Grid.toRows)
private def box5375_12_gram24_run0 : Option (Grid 12) := box5375_12_gram24_run0Rows.map Grid.ofRows
private theorem box5375_12_gram24_run0_eq : (box5375_12_gram23_left.bind (run row5375Orientation.signs 8 0x618481646452423121304310321043baa4b954b8b4a864a8a3b732b7a687a387b3a683a6b28676b38261403121304310)) = box5375_12_gram24_run0 := by decide +kernel

private def box5375_12_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram24_run0.bind (run row5375Orientation.signs 8 0x618481646452423121304310321043baa4b954b8b4a864a8a3b732b7a687a387))).map Grid.toRows)
private def box5375_12_gram24_run8 : Option (Grid 12) := box5375_12_gram24_run8Rows.map Grid.ofRows
private theorem box5375_12_gram24_run8_eq : (box5375_12_gram24_run0.bind (run row5375Orientation.signs 8 0x618481646452423121304310321043baa4b954b8b4a864a8a3b732b7a687a387)) = box5375_12_gram24_run8 := by decide +kernel

private def box5375_12_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram24_run8.bind (run row5375Orientation.signs 8 0x618481646452423121304310321043ba))).map Grid.toRows)
private def box5375_12_gram24_run16 : Option (Grid 12) := box5375_12_gram24_run16Rows.map Grid.ofRows
private theorem box5375_12_gram24_run16_eq : (box5375_12_gram24_run8.bind (run row5375Orientation.signs 8 0x618481646452423121304310321043ba)) = box5375_12_gram24_run16 := by decide +kernel

private theorem box5375_12_gram24_run : box5375_12_gram23_left.bind (run row5375Orientation.signs 24 0x618481646452423121304310321043baa4b954b8b4a864a8a3b732b7a687a387b3a683a6b28676b38261403121304310) = box5375_12_gram24_run16 :=
  run_from_eq row5375Orientation.signs 8 16 0x618481646452423121304310321043baa4b954b8b4a864a8a3b732b7a687a387b3a683a6b28676b38261403121304310 box5375_12_gram24_run0_eq (run_from_eq row5375Orientation.signs 8 8 0x618481646452423121304310321043baa4b954b8b4a864a8a3b732b7a687a387 box5375_12_gram24_run8_eq (box5375_12_gram24_run16_eq))

def box5375_12_gram24 : Tree 12 := .close 24 0x618481646452423121304310321043baa4b954b8b4a864a8a3b732b7a687a387b3a683a6b28676b38261403121304310
private theorem box5375_12_gram24_checked : box5375_12_gram24.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box5375_12_gram24_run (by decide +kernel)

private def box5375_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram23_right.bind (run row5375Orientation.signs 8 0x51646154645364525142425121304310321043ba54b842b8b5a8b4a864a832b75387b3a683a6b2868261403121304310))).map Grid.toRows)
private def box5375_12_gram25_run0 : Option (Grid 12) := box5375_12_gram25_run0Rows.map Grid.ofRows
private theorem box5375_12_gram25_run0_eq : (box5375_12_gram23_right.bind (run row5375Orientation.signs 8 0x51646154645364525142425121304310321043ba54b842b8b5a8b4a864a832b75387b3a683a6b2868261403121304310)) = box5375_12_gram25_run0 := by decide +kernel

private def box5375_12_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram25_run0.bind (run row5375Orientation.signs 8 0x51646154645364525142425121304310321043ba54b842b8b5a8b4a864a832b7))).map Grid.toRows)
private def box5375_12_gram25_run8 : Option (Grid 12) := box5375_12_gram25_run8Rows.map Grid.ofRows
private theorem box5375_12_gram25_run8_eq : (box5375_12_gram25_run0.bind (run row5375Orientation.signs 8 0x51646154645364525142425121304310321043ba54b842b8b5a8b4a864a832b7)) = box5375_12_gram25_run8 := by decide +kernel

private def box5375_12_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram25_run8.bind (run row5375Orientation.signs 8 0x51646154645364525142425121304310))).map Grid.toRows)
private def box5375_12_gram25_run16 : Option (Grid 12) := box5375_12_gram25_run16Rows.map Grid.ofRows
private theorem box5375_12_gram25_run16_eq : (box5375_12_gram25_run8.bind (run row5375Orientation.signs 8 0x51646154645364525142425121304310)) = box5375_12_gram25_run16 := by decide +kernel

private theorem box5375_12_gram25_run : box5375_12_gram23_right.bind (run row5375Orientation.signs 24 0x51646154645364525142425121304310321043ba54b842b8b5a8b4a864a832b75387b3a683a6b2868261403121304310) = box5375_12_gram25_run16 :=
  run_from_eq row5375Orientation.signs 8 16 0x51646154645364525142425121304310321043ba54b842b8b5a8b4a864a832b75387b3a683a6b2868261403121304310 box5375_12_gram25_run0_eq (run_from_eq row5375Orientation.signs 8 8 0x51646154645364525142425121304310321043ba54b842b8b5a8b4a864a832b7 box5375_12_gram25_run8_eq (box5375_12_gram25_run16_eq))

def box5375_12_gram25 : Tree 12 := .close 24 0x51646154645364525142425121304310321043ba54b842b8b5a8b4a864a832b75387b3a683a6b2868261403121304310
private theorem box5375_12_gram25_checked : box5375_12_gram25.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box5375_12_gram25_run (by decide +kernel)

def box5375_12_gram23 : Tree 12 := .split 75 0x32b7a687a387b3a683a6b28643b576b3a687a3875387b3a683a676b3a387b3a683a6a687a38783a676b3a387b3a683a6a687a38783a676b3a687a38783a6b37676b38261402176a8a687a38783a6b376816576b3425176a8a6875186b37651a476b376a8a1b7a687a186b376b18476b3a173816276a883a7a387b37664b57685a38583658265b162a6b865b864b8b286b186a6858261 10 11 (-83879112877006) box5375_12_gram24 box5375_12_gram25
private theorem box5375_12_gram23_checked : box5375_12_gram23.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box5375_12_gram23_run box5375_12_gram23_left_eq box5375_12_gram23_right_eq box5375_12_gram24_checked box5375_12_gram25_checked

def box5375_12_gram19 : Tree 12 := .split 10 0x716376b3b376b5a8a3b783b7b5a7a4b9b7a8b4a8 6 8 (-49338460039981) box5375_12_gram20 box5375_12_gram23
private theorem box5375_12_gram19_checked : box5375_12_gram19.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box5375_12_gram19_run box5375_12_gram19_left_eq box5375_12_gram19_right_eq box5375_12_gram20_checked box5375_12_gram23_checked

private def box5375_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram18_right.bind (run row5375Orientation.signs 8 0xb184816254b882b5b495b7a8b5a8b5a7))).map Grid.toRows)
private def box5375_12_gram26_run0 : Option (Grid 12) := box5375_12_gram26_run0Rows.map Grid.ofRows
private theorem box5375_12_gram26_run0_eq : (box5375_12_gram18_right.bind (run row5375Orientation.signs 8 0xb184816254b882b5b495b7a8b5a8b5a7)) = box5375_12_gram26_run0 := by decide +kernel

private theorem box5375_12_gram26_run : box5375_12_gram18_right.bind (run row5375Orientation.signs 8 0xb184816254b882b5b495b7a8b5a8b5a7) = box5375_12_gram26_run0 :=
  box5375_12_gram26_run0_eq

private def box5375_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram26_run0 0 0 6 8 (-49338460039981) false).map Grid.toRows)
private def box5375_12_gram26_left : Option (Grid 12) := box5375_12_gram26_leftRows.map Grid.ofRows
private theorem box5375_12_gram26_left_eq : splitChild? row5375Orientation.signs box5375_12_gram26_run0 0 0 6 8 (-49338460039981) false = box5375_12_gram26_left := by decide +kernel

private def box5375_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram26_run0 0 0 6 8 (-49338460039981) true).map Grid.toRows)
private def box5375_12_gram26_right : Option (Grid 12) := box5375_12_gram26_rightRows.map Grid.ofRows
private theorem box5375_12_gram26_right_eq : splitChild? row5375Orientation.signs box5375_12_gram26_run0 0 0 6 8 (-49338460039981) true = box5375_12_gram26_right := by decide +kernel

private def box5375_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram26_left.bind (run row5375Orientation.signs 8 0x30868375534183705130431040b7b07580755162b0628062506265b8b2858261))).map Grid.toRows)
private def box5375_12_gram27_run0 : Option (Grid 12) := box5375_12_gram27_run0Rows.map Grid.ofRows
private theorem box5375_12_gram27_run0_eq : (box5375_12_gram26_left.bind (run row5375Orientation.signs 8 0x30868375534183705130431040b7b07580755162b0628062506265b8b2858261)) = box5375_12_gram27_run0 := by decide +kernel

private def box5375_12_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram27_run0.bind (run row5375Orientation.signs 8 0x30868375534183705130431040b7b075))).map Grid.toRows)
private def box5375_12_gram27_run8 : Option (Grid 12) := box5375_12_gram27_run8Rows.map Grid.ofRows
private theorem box5375_12_gram27_run8_eq : (box5375_12_gram27_run0.bind (run row5375Orientation.signs 8 0x30868375534183705130431040b7b075)) = box5375_12_gram27_run8 := by decide +kernel

private theorem box5375_12_gram27_run : box5375_12_gram26_left.bind (run row5375Orientation.signs 16 0x30868375534183705130431040b7b07580755162b0628062506265b8b2858261) = box5375_12_gram27_run8 :=
  run_from_eq row5375Orientation.signs 8 8 0x30868375534183705130431040b7b07580755162b0628062506265b8b2858261 box5375_12_gram27_run0_eq (box5375_12_gram27_run8_eq)

def box5375_12_gram27 : Tree 12 := .close 16 0x30868375534183705130431040b7b07580755162b0628062506265b8b2858261
private theorem box5375_12_gram27_checked : box5375_12_gram27.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box5375_12_gram27_run (by decide +kernel)

private def box5375_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram26_right.bind (run row5375Orientation.signs 6 0xb376b162b062b286a6858261))).map Grid.toRows)
private def box5375_12_gram28_run0 : Option (Grid 12) := box5375_12_gram28_run0Rows.map Grid.ofRows
private theorem box5375_12_gram28_run0_eq : (box5375_12_gram26_right.bind (run row5375Orientation.signs 6 0xb376b162b062b286a6858261)) = box5375_12_gram28_run0 := by decide +kernel

private theorem box5375_12_gram28_run : box5375_12_gram26_right.bind (run row5375Orientation.signs 6 0xb376b162b062b286a6858261) = box5375_12_gram28_run0 :=
  box5375_12_gram28_run0_eq

private def box5375_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram28_run0 0 0 10 11 (-45685145281974) false).map Grid.toRows)
private def box5375_12_gram28_left : Option (Grid 12) := box5375_12_gram28_leftRows.map Grid.ofRows
private theorem box5375_12_gram28_left_eq : splitChild? row5375Orientation.signs box5375_12_gram28_run0 0 0 10 11 (-45685145281974) false = box5375_12_gram28_left := by decide +kernel

private def box5375_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_12_gram28_run0 0 0 10 11 (-45685145281974) true).map Grid.toRows)
private def box5375_12_gram28_right : Option (Grid 12) := box5375_12_gram28_rightRows.map Grid.ofRows
private theorem box5375_12_gram28_right_eq : splitChild? row5375Orientation.signs box5375_12_gram28_run0 0 0 10 11 (-45685145281974) true = box5375_12_gram28_right := by decide +kernel

private def box5375_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram28_left.bind (run row5375Orientation.signs 8 0x62b1b261b1a9a1b7a1869184816271b0a120a0b782b59875a063b07297ba95baa6b8b7a8b5a8a3b7))).map Grid.toRows)
private def box5375_12_gram29_run0 : Option (Grid 12) := box5375_12_gram29_run0Rows.map Grid.ofRows
private theorem box5375_12_gram29_run0_eq : (box5375_12_gram28_left.bind (run row5375Orientation.signs 8 0x62b1b261b1a9a1b7a1869184816271b0a120a0b782b59875a063b07297ba95baa6b8b7a8b5a8a3b7)) = box5375_12_gram29_run0 := by decide +kernel

private def box5375_12_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram29_run0.bind (run row5375Orientation.signs 8 0x62b1b261b1a9a1b7a1869184816271b0a120a0b782b59875))).map Grid.toRows)
private def box5375_12_gram29_run8 : Option (Grid 12) := box5375_12_gram29_run8Rows.map Grid.ofRows
private theorem box5375_12_gram29_run8_eq : (box5375_12_gram29_run0.bind (run row5375Orientation.signs 8 0x62b1b261b1a9a1b7a1869184816271b0a120a0b782b59875)) = box5375_12_gram29_run8 := by decide +kernel

private def box5375_12_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram29_run8.bind (run row5375Orientation.signs 4 0x62b1b261b1a9a1b7))).map Grid.toRows)
private def box5375_12_gram29_run16 : Option (Grid 12) := box5375_12_gram29_run16Rows.map Grid.ofRows
private theorem box5375_12_gram29_run16_eq : (box5375_12_gram29_run8.bind (run row5375Orientation.signs 4 0x62b1b261b1a9a1b7)) = box5375_12_gram29_run16 := by decide +kernel

private theorem box5375_12_gram29_run : box5375_12_gram28_left.bind (run row5375Orientation.signs 20 0x62b1b261b1a9a1b7a1869184816271b0a120a0b782b59875a063b07297ba95baa6b8b7a8b5a8a3b7) = box5375_12_gram29_run16 :=
  run_from_eq row5375Orientation.signs 8 12 0x62b1b261b1a9a1b7a1869184816271b0a120a0b782b59875a063b07297ba95baa6b8b7a8b5a8a3b7 box5375_12_gram29_run0_eq (run_from_eq row5375Orientation.signs 8 4 0x62b1b261b1a9a1b7a1869184816271b0a120a0b782b59875 box5375_12_gram29_run8_eq (box5375_12_gram29_run16_eq))

def box5375_12_gram29 : Tree 12 := .close 20 0x62b1b261b1a9a1b7a1869184816271b0a120a0b782b59875a063b07297ba95baa6b8b7a8b5a8a3b7
private theorem box5375_12_gram29_checked : box5375_12_gram29.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box5375_12_gram29_run (by decide +kernel)

private def box5375_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram28_right.bind (run row5375Orientation.signs 8 0x723171b02130321021b672a5a285b184b072b162b06221b682b5b495b285b7a8b5a8))).map Grid.toRows)
private def box5375_12_gram30_run0 : Option (Grid 12) := box5375_12_gram30_run0Rows.map Grid.ofRows
private theorem box5375_12_gram30_run0_eq : (box5375_12_gram28_right.bind (run row5375Orientation.signs 8 0x723171b02130321021b672a5a285b184b072b162b06221b682b5b495b285b7a8b5a8)) = box5375_12_gram30_run0 := by decide +kernel

private def box5375_12_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram30_run0.bind (run row5375Orientation.signs 8 0x723171b02130321021b672a5a285b184b072))).map Grid.toRows)
private def box5375_12_gram30_run8 : Option (Grid 12) := box5375_12_gram30_run8Rows.map Grid.ofRows
private theorem box5375_12_gram30_run8_eq : (box5375_12_gram30_run0.bind (run row5375Orientation.signs 8 0x723171b02130321021b672a5a285b184b072)) = box5375_12_gram30_run8 := by decide +kernel

private def box5375_12_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_12_gram30_run8.bind (run row5375Orientation.signs 1 0x7231))).map Grid.toRows)
private def box5375_12_gram30_run16 : Option (Grid 12) := box5375_12_gram30_run16Rows.map Grid.ofRows
private theorem box5375_12_gram30_run16_eq : (box5375_12_gram30_run8.bind (run row5375Orientation.signs 1 0x7231)) = box5375_12_gram30_run16 := by decide +kernel

private theorem box5375_12_gram30_run : box5375_12_gram28_right.bind (run row5375Orientation.signs 17 0x723171b02130321021b672a5a285b184b072b162b06221b682b5b495b285b7a8b5a8) = box5375_12_gram30_run16 :=
  run_from_eq row5375Orientation.signs 8 9 0x723171b02130321021b672a5a285b184b072b162b06221b682b5b495b285b7a8b5a8 box5375_12_gram30_run0_eq (run_from_eq row5375Orientation.signs 8 1 0x723171b02130321021b672a5a285b184b072 box5375_12_gram30_run8_eq (box5375_12_gram30_run16_eq))

def box5375_12_gram30 : Tree 12 := .close 17 0x723171b02130321021b672a5a285b184b072b162b06221b682b5b495b285b7a8b5a8
private theorem box5375_12_gram30_checked : box5375_12_gram30.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box5375_12_gram30_run (by decide +kernel)

def box5375_12_gram28 : Tree 12 := .split 6 0xb376b162b062b286a6858261 10 11 (-45685145281974) box5375_12_gram29 box5375_12_gram30
private theorem box5375_12_gram28_checked : box5375_12_gram28.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box5375_12_gram28_run box5375_12_gram28_left_eq box5375_12_gram28_right_eq box5375_12_gram29_checked box5375_12_gram30_checked

def box5375_12_gram26 : Tree 12 := .split 8 0xb184816254b882b5b495b7a8b5a8b5a7 6 8 (-49338460039981) box5375_12_gram27 box5375_12_gram28
private theorem box5375_12_gram26_checked : box5375_12_gram26.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box5375_12_gram26_run box5375_12_gram26_left_eq box5375_12_gram26_right_eq box5375_12_gram27_checked box5375_12_gram28_checked

def box5375_12_gram18 : Tree 12 := .split 0 0x0 10 11 (-64782129079490) box5375_12_gram19 box5375_12_gram26
private theorem box5375_12_gram18_checked : box5375_12_gram18.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box5375_12_gram18_run box5375_12_gram18_left_eq box5375_12_gram18_right_eq box5375_12_gram19_checked box5375_12_gram26_checked

def box5375_12_gram10 : Tree 12 := .split 0 0x0 6 8 (-72088758595504) box5375_12_gram11 box5375_12_gram18
private theorem box5375_12_gram10_checked : box5375_12_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box5375_12_gram10_run box5375_12_gram10_left_eq box5375_12_gram10_right_eq box5375_12_gram11_checked box5375_12_gram18_checked

def box5375_12_gram8 : Tree 12 := .split 15 0x603221303210326121303210326121303210326121303210326121303210 10 11 (-102976096674522) box5375_12_gram9 box5375_12_gram10
private theorem box5375_12_gram8_checked : box5375_12_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_12_gram8_run box5375_12_gram8_left_eq box5375_12_gram8_right_eq box5375_12_gram9_checked box5375_12_gram10_checked

def box5375_12_gram0 : Tree 12 := .split 17 0x326121307163326121303210b4a874a8ba8776b3b073516365723261403121303210 6 8 (-117589355706549) box5375_12_gram1 box5375_12_gram8
private theorem box5375_12_gram0_checked : box5375_12_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_12_start = true :=
  Tree.checkToFrom_split_eq box5375_12_gram0_run box5375_12_gram0_left_eq box5375_12_gram0_right_eq box5375_12_gram1_checked box5375_12_gram8_checked

def box5375_12 : CoherenceTree 12 := .box box5375_12_gram0

theorem box5375_12_checked : box5375_12.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box5375_12_gram0)
    box5375_12_start_eq box5375_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
