module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box5125_15_start : Option (Grid 12) := box5125_15_startRows.map Grid.ofRows
private theorem box5125_15_start_eq : (some (angleStart row5125Pattern row5125Cuts (209329421742506, 209698857649439))) = box5125_15_start := by decide +kernel

private def box5125_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_start.bind (run row5125Orientation.signs 8 0x3261403121303210437132612130b365a17351637143))).map Grid.toRows)
private def box5125_15_gram0_run0 : Option (Grid 12) := box5125_15_gram0_run0Rows.map Grid.ofRows
private theorem box5125_15_gram0_run0_eq : (box5125_15_start.bind (run row5125Orientation.signs 8 0x3261403121303210437132612130b365a17351637143)) = box5125_15_gram0_run0 := by decide +kernel

private def box5125_15_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram0_run0.bind (run row5125Orientation.signs 3 0x326140312130))).map Grid.toRows)
private def box5125_15_gram0_run8 : Option (Grid 12) := box5125_15_gram0_run8Rows.map Grid.ofRows
private theorem box5125_15_gram0_run8_eq : (box5125_15_gram0_run0.bind (run row5125Orientation.signs 3 0x326140312130)) = box5125_15_gram0_run8 := by decide +kernel

private theorem box5125_15_gram0_run : box5125_15_start.bind (run row5125Orientation.signs 11 0x3261403121303210437132612130b365a17351637143) = box5125_15_gram0_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0x3261403121303210437132612130b365a17351637143 box5125_15_gram0_run0_eq (box5125_15_gram0_run8_eq)

private def box5125_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram0_run8 0 0 6 9 (-119787614801521) false).map Grid.toRows)
private def box5125_15_gram0_left : Option (Grid 12) := box5125_15_gram0_leftRows.map Grid.ofRows
private theorem box5125_15_gram0_left_eq : splitChild? row5125Orientation.signs box5125_15_gram0_run8 0 0 6 9 (-119787614801521) false = box5125_15_gram0_left := by decide +kernel

private def box5125_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram0_run8 0 0 6 9 (-119787614801521) true).map Grid.toRows)
private def box5125_15_gram0_right : Option (Grid 12) := box5125_15_gram0_rightRows.map Grid.ofRows
private theorem box5125_15_gram0_right_eq : splitChild? row5125Orientation.signs box5125_15_gram0_run8 0 0 6 9 (-119787614801521) true = box5125_15_gram0_right := by decide +kernel

private def box5125_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram0_left.bind (run row5125Orientation.signs 8 0x2130421032103261213032103261213032612130321032612130321064a9a6959365326121303210))).map Grid.toRows)
private def box5125_15_gram1_run0 : Option (Grid 12) := box5125_15_gram1_run0Rows.map Grid.ofRows
private theorem box5125_15_gram1_run0_eq : (box5125_15_gram0_left.bind (run row5125Orientation.signs 8 0x2130421032103261213032103261213032612130321032612130321064a9a6959365326121303210)) = box5125_15_gram1_run0 := by decide +kernel

private def box5125_15_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram1_run0.bind (run row5125Orientation.signs 8 0x213042103210326121303210326121303261213032103261))).map Grid.toRows)
private def box5125_15_gram1_run8 : Option (Grid 12) := box5125_15_gram1_run8Rows.map Grid.ofRows
private theorem box5125_15_gram1_run8_eq : (box5125_15_gram1_run0.bind (run row5125Orientation.signs 8 0x213042103210326121303210326121303261213032103261)) = box5125_15_gram1_run8 := by decide +kernel

private def box5125_15_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram1_run8.bind (run row5125Orientation.signs 4 0x2130421032103261))).map Grid.toRows)
private def box5125_15_gram1_run16 : Option (Grid 12) := box5125_15_gram1_run16Rows.map Grid.ofRows
private theorem box5125_15_gram1_run16_eq : (box5125_15_gram1_run8.bind (run row5125Orientation.signs 4 0x2130421032103261)) = box5125_15_gram1_run16 := by decide +kernel

private theorem box5125_15_gram1_run : box5125_15_gram0_left.bind (run row5125Orientation.signs 20 0x2130421032103261213032103261213032612130321032612130321064a9a6959365326121303210) = box5125_15_gram1_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0x2130421032103261213032103261213032612130321032612130321064a9a6959365326121303210 box5125_15_gram1_run0_eq (run_from_eq row5125Orientation.signs 8 4 0x213042103210326121303210326121303261213032103261 box5125_15_gram1_run8_eq (box5125_15_gram1_run16_eq))

private def box5125_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram1_run16 0 0 10 11 (93911658186324) false).map Grid.toRows)
private def box5125_15_gram1_left : Option (Grid 12) := box5125_15_gram1_leftRows.map Grid.ofRows
private theorem box5125_15_gram1_left_eq : splitChild? row5125Orientation.signs box5125_15_gram1_run16 0 0 10 11 (93911658186324) false = box5125_15_gram1_left := by decide +kernel

private def box5125_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram1_run16 0 0 10 11 (93911658186324) true).map Grid.toRows)
private def box5125_15_gram1_right : Option (Grid 12) := box5125_15_gram1_rightRows.map Grid.ofRows
private theorem box5125_15_gram1_right_eq : splitChild? row5125Orientation.signs box5125_15_gram1_run16 0 0 10 11 (93911658186324) true = box5125_15_gram1_right := by decide +kernel

private def box5125_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9))).map Grid.toRows)
private def box5125_15_gram2_run0 : Option (Grid 12) := box5125_15_gram2_run0Rows.map Grid.ofRows
private theorem box5125_15_gram2_run0_eq : (box5125_15_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9)) = box5125_15_gram2_run0 := by decide +kernel

private theorem box5125_15_gram2_run : box5125_15_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9) = box5125_15_gram2_run0 :=
  box5125_15_gram2_run0_eq

private def box5125_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram2_run0 0 0 6 9 (-164743236225480) false).map Grid.toRows)
private def box5125_15_gram2_left : Option (Grid 12) := box5125_15_gram2_leftRows.map Grid.ofRows
private theorem box5125_15_gram2_left_eq : splitChild? row5125Orientation.signs box5125_15_gram2_run0 0 0 6 9 (-164743236225480) false = box5125_15_gram2_left := by decide +kernel

private def box5125_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram2_run0 0 0 6 9 (-164743236225480) true).map Grid.toRows)
private def box5125_15_gram2_right : Option (Grid 12) := box5125_15_gram2_rightRows.map Grid.ofRows
private theorem box5125_15_gram2_right_eq : splitChild? row5125Orientation.signs box5125_15_gram2_run0 0 0 6 9 (-164743236225480) true = box5125_15_gram2_right := by decide +kernel

private def box5125_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram2_left.bind (run row5125Orientation.signs 1 0x9062))).map Grid.toRows)
private def box5125_15_gram3_run0 : Option (Grid 12) := box5125_15_gram3_run0Rows.map Grid.ofRows
private theorem box5125_15_gram3_run0_eq : (box5125_15_gram2_left.bind (run row5125Orientation.signs 1 0x9062)) = box5125_15_gram3_run0 := by decide +kernel

private theorem box5125_15_gram3_run : box5125_15_gram2_left.bind (run row5125Orientation.signs 1 0x9062) = box5125_15_gram3_run0 :=
  box5125_15_gram3_run0_eq

def box5125_15_gram3 : Tree 12 := .close 1 0x9062
private theorem box5125_15_gram3_checked : box5125_15_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_15_gram3_run (by decide +kernel)

private def box5125_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram2_right.bind (run row5125Orientation.signs 3 0x76a5659776b9))).map Grid.toRows)
private def box5125_15_gram4_run0 : Option (Grid 12) := box5125_15_gram4_run0Rows.map Grid.ofRows
private theorem box5125_15_gram4_run0_eq : (box5125_15_gram2_right.bind (run row5125Orientation.signs 3 0x76a5659776b9)) = box5125_15_gram4_run0 := by decide +kernel

private theorem box5125_15_gram4_run : box5125_15_gram2_right.bind (run row5125Orientation.signs 3 0x76a5659776b9) = box5125_15_gram4_run0 :=
  box5125_15_gram4_run0_eq

private def box5125_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram4_run0 0 0 10 11 (61894015069963) false).map Grid.toRows)
private def box5125_15_gram4_left : Option (Grid 12) := box5125_15_gram4_leftRows.map Grid.ofRows
private theorem box5125_15_gram4_left_eq : splitChild? row5125Orientation.signs box5125_15_gram4_run0 0 0 10 11 (61894015069963) false = box5125_15_gram4_left := by decide +kernel

private def box5125_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram4_run0 0 0 10 11 (61894015069963) true).map Grid.toRows)
private def box5125_15_gram4_right : Option (Grid 12) := box5125_15_gram4_rightRows.map Grid.ofRows
private theorem box5125_15_gram4_right_eq : splitChild? row5125Orientation.signs box5125_15_gram4_run0 0 0 10 11 (61894015069963) true = box5125_15_gram4_right := by decide +kernel

private def box5125_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9))).map Grid.toRows)
private def box5125_15_gram5_run0 : Option (Grid 12) := box5125_15_gram5_run0Rows.map Grid.ofRows
private theorem box5125_15_gram5_run0_eq : (box5125_15_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9)) = box5125_15_gram5_run0 := by decide +kernel

private theorem box5125_15_gram5_run : box5125_15_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9) = box5125_15_gram5_run0 :=
  box5125_15_gram5_run0_eq

def box5125_15_gram5 : Tree 12 := .close 2 0x76b9b7a9
private theorem box5125_15_gram5_checked : box5125_15_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box5125_15_gram5_run (by decide +kernel)

private def box5125_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram4_right.bind (run row5125Orientation.signs 8 0x304143b993b7b376407676a56573607276b974b964b9b7a9b4a9))).map Grid.toRows)
private def box5125_15_gram6_run0 : Option (Grid 12) := box5125_15_gram6_run0Rows.map Grid.ofRows
private theorem box5125_15_gram6_run0_eq : (box5125_15_gram4_right.bind (run row5125Orientation.signs 8 0x304143b993b7b376407676a56573607276b974b964b9b7a9b4a9)) = box5125_15_gram6_run0 := by decide +kernel

private def box5125_15_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram6_run0.bind (run row5125Orientation.signs 5 0x304143b993b7b3764076))).map Grid.toRows)
private def box5125_15_gram6_run8 : Option (Grid 12) := box5125_15_gram6_run8Rows.map Grid.ofRows
private theorem box5125_15_gram6_run8_eq : (box5125_15_gram6_run0.bind (run row5125Orientation.signs 5 0x304143b993b7b3764076)) = box5125_15_gram6_run8 := by decide +kernel

private theorem box5125_15_gram6_run : box5125_15_gram4_right.bind (run row5125Orientation.signs 13 0x304143b993b7b376407676a56573607276b974b964b9b7a9b4a9) = box5125_15_gram6_run8 :=
  run_from_eq row5125Orientation.signs 8 5 0x304143b993b7b376407676a56573607276b974b964b9b7a9b4a9 box5125_15_gram6_run0_eq (box5125_15_gram6_run8_eq)

def box5125_15_gram6 : Tree 12 := .close 13 0x304143b993b7b376407676a56573607276b974b964b9b7a9b4a9
private theorem box5125_15_gram6_checked : box5125_15_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box5125_15_gram6_run (by decide +kernel)

def box5125_15_gram4 : Tree 12 := .split 3 0x76a5659776b9 10 11 (61894015069963) box5125_15_gram5 box5125_15_gram6
private theorem box5125_15_gram4_checked : box5125_15_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box5125_15_gram4_run box5125_15_gram4_left_eq box5125_15_gram4_right_eq box5125_15_gram5_checked box5125_15_gram6_checked

def box5125_15_gram2 : Tree 12 := .split 2 0xb7a5b5a9 6 9 (-164743236225480) box5125_15_gram3 box5125_15_gram4
private theorem box5125_15_gram2_checked : box5125_15_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_15_gram2_run box5125_15_gram2_left_eq box5125_15_gram2_right_eq box5125_15_gram3_checked box5125_15_gram4_checked

private def box5125_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram1_right.bind (run row5125Orientation.signs 8 0x104343724072743232613241403143214270213040723241429574a954a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_15_gram7_run0 : Option (Grid 12) := box5125_15_gram7_run0Rows.map Grid.ofRows
private theorem box5125_15_gram7_run0_eq : (box5125_15_gram1_right.bind (run row5125Orientation.signs 8 0x104343724072743232613241403143214270213040723241429574a954a9a4b854b7ba75b7a9b4a9)) = box5125_15_gram7_run0 := by decide +kernel

private def box5125_15_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram7_run0.bind (run row5125Orientation.signs 8 0x104343724072743232613241403143214270213040723241))).map Grid.toRows)
private def box5125_15_gram7_run8 : Option (Grid 12) := box5125_15_gram7_run8Rows.map Grid.ofRows
private theorem box5125_15_gram7_run8_eq : (box5125_15_gram7_run0.bind (run row5125Orientation.signs 8 0x104343724072743232613241403143214270213040723241)) = box5125_15_gram7_run8 := by decide +kernel

private def box5125_15_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram7_run8.bind (run row5125Orientation.signs 4 0x1043437240727432))).map Grid.toRows)
private def box5125_15_gram7_run16 : Option (Grid 12) := box5125_15_gram7_run16Rows.map Grid.ofRows
private theorem box5125_15_gram7_run16_eq : (box5125_15_gram7_run8.bind (run row5125Orientation.signs 4 0x1043437240727432)) = box5125_15_gram7_run16 := by decide +kernel

private theorem box5125_15_gram7_run : box5125_15_gram1_right.bind (run row5125Orientation.signs 20 0x104343724072743232613241403143214270213040723241429574a954a9a4b854b7ba75b7a9b4a9) = box5125_15_gram7_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0x104343724072743232613241403143214270213040723241429574a954a9a4b854b7ba75b7a9b4a9 box5125_15_gram7_run0_eq (run_from_eq row5125Orientation.signs 8 4 0x104343724072743232613241403143214270213040723241 box5125_15_gram7_run8_eq (box5125_15_gram7_run16_eq))

def box5125_15_gram7 : Tree 12 := .close 20 0x104343724072743232613241403143214270213040723241429574a954a9a4b854b7ba75b7a9b4a9
private theorem box5125_15_gram7_checked : box5125_15_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_15_gram7_run (by decide +kernel)

def box5125_15_gram1 : Tree 12 := .split 20 0x2130421032103261213032103261213032612130321032612130321064a9a6959365326121303210 10 11 (93911658186324) box5125_15_gram2 box5125_15_gram7
private theorem box5125_15_gram1_checked : box5125_15_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_15_gram1_run box5125_15_gram1_left_eq box5125_15_gram1_right_eq box5125_15_gram2_checked box5125_15_gram7_checked

private def box5125_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram0_right.bind (run row5125Orientation.signs 8 0x2130421032106032326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5125_15_gram8_run0 : Option (Grid 12) := box5125_15_gram8_run0Rows.map Grid.ofRows
private theorem box5125_15_gram8_run0_eq : (box5125_15_gram0_right.bind (run row5125Orientation.signs 8 0x2130421032106032326121303210326121303210326121303210326121303210326121303210)) = box5125_15_gram8_run0 := by decide +kernel

private def box5125_15_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram8_run0.bind (run row5125Orientation.signs 8 0x21304210321060323261213032103261213032103261))).map Grid.toRows)
private def box5125_15_gram8_run8 : Option (Grid 12) := box5125_15_gram8_run8Rows.map Grid.ofRows
private theorem box5125_15_gram8_run8_eq : (box5125_15_gram8_run0.bind (run row5125Orientation.signs 8 0x21304210321060323261213032103261213032103261)) = box5125_15_gram8_run8 := by decide +kernel

private def box5125_15_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram8_run8.bind (run row5125Orientation.signs 3 0x213042103210))).map Grid.toRows)
private def box5125_15_gram8_run16 : Option (Grid 12) := box5125_15_gram8_run16Rows.map Grid.ofRows
private theorem box5125_15_gram8_run16_eq : (box5125_15_gram8_run8.bind (run row5125Orientation.signs 3 0x213042103210)) = box5125_15_gram8_run16 := by decide +kernel

private theorem box5125_15_gram8_run : box5125_15_gram0_right.bind (run row5125Orientation.signs 19 0x2130421032106032326121303210326121303210326121303210326121303210326121303210) = box5125_15_gram8_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0x2130421032106032326121303210326121303210326121303210326121303210326121303210 box5125_15_gram8_run0_eq (run_from_eq row5125Orientation.signs 8 3 0x21304210321060323261213032103261213032103261 box5125_15_gram8_run8_eq (box5125_15_gram8_run16_eq))

private def box5125_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram8_run16 0 0 10 11 (93911658186324) false).map Grid.toRows)
private def box5125_15_gram8_left : Option (Grid 12) := box5125_15_gram8_leftRows.map Grid.ofRows
private theorem box5125_15_gram8_left_eq : splitChild? row5125Orientation.signs box5125_15_gram8_run16 0 0 10 11 (93911658186324) false = box5125_15_gram8_left := by decide +kernel

private def box5125_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram8_run16 0 0 10 11 (93911658186324) true).map Grid.toRows)
private def box5125_15_gram8_right : Option (Grid 12) := box5125_15_gram8_rightRows.map Grid.ofRows
private theorem box5125_15_gram8_right_eq : splitChild? row5125Orientation.signs box5125_15_gram8_run16 0 0 10 11 (93911658186324) true = box5125_15_gram8_right := by decide +kernel

private def box5125_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram8_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9))).map Grid.toRows)
private def box5125_15_gram9_run0 : Option (Grid 12) := box5125_15_gram9_run0Rows.map Grid.ofRows
private theorem box5125_15_gram9_run0_eq : (box5125_15_gram8_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9)) = box5125_15_gram9_run0 := by decide +kernel

private theorem box5125_15_gram9_run : box5125_15_gram8_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9) = box5125_15_gram9_run0 :=
  box5125_15_gram9_run0_eq

private def box5125_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram9_run0 0 0 6 9 (-74831993377562) false).map Grid.toRows)
private def box5125_15_gram9_left : Option (Grid 12) := box5125_15_gram9_leftRows.map Grid.ofRows
private theorem box5125_15_gram9_left_eq : splitChild? row5125Orientation.signs box5125_15_gram9_run0 0 0 6 9 (-74831993377562) false = box5125_15_gram9_left := by decide +kernel

private def box5125_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram9_run0 0 0 6 9 (-74831993377562) true).map Grid.toRows)
private def box5125_15_gram9_right : Option (Grid 12) := box5125_15_gram9_rightRows.map Grid.ofRows
private theorem box5125_15_gram9_right_eq : splitChild? row5125Orientation.signs box5125_15_gram9_run0 0 0 6 9 (-74831993377562) true = box5125_15_gram9_right := by decide +kernel

private def box5125_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram9_left.bind (run row5125Orientation.signs 1 0xa695))).map Grid.toRows)
private def box5125_15_gram10_run0 : Option (Grid 12) := box5125_15_gram10_run0Rows.map Grid.ofRows
private theorem box5125_15_gram10_run0_eq : (box5125_15_gram9_left.bind (run row5125Orientation.signs 1 0xa695)) = box5125_15_gram10_run0 := by decide +kernel

private theorem box5125_15_gram10_run : box5125_15_gram9_left.bind (run row5125Orientation.signs 1 0xa695) = box5125_15_gram10_run0 :=
  box5125_15_gram10_run0_eq

private def box5125_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram10_run0 0 0 10 11 (61894015069963) false).map Grid.toRows)
private def box5125_15_gram10_left : Option (Grid 12) := box5125_15_gram10_leftRows.map Grid.ofRows
private theorem box5125_15_gram10_left_eq : splitChild? row5125Orientation.signs box5125_15_gram10_run0 0 0 10 11 (61894015069963) false = box5125_15_gram10_left := by decide +kernel

private def box5125_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram10_run0 0 0 10 11 (61894015069963) true).map Grid.toRows)
private def box5125_15_gram10_right : Option (Grid 12) := box5125_15_gram10_rightRows.map Grid.ofRows
private theorem box5125_15_gram10_right_eq : splitChild? row5125Orientation.signs box5125_15_gram10_run0 0 0 10 11 (61894015069963) true = box5125_15_gram10_right := by decide +kernel

private def box5125_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram10_left.bind (run row5125Orientation.signs 8 0xa16493a7a39664b993a7a396a19692a5a265a1749174647396baa6b9a4b974b993b7a697b487b37676b9b7a9))).map Grid.toRows)
private def box5125_15_gram11_run0 : Option (Grid 12) := box5125_15_gram11_run0Rows.map Grid.ofRows
private theorem box5125_15_gram11_run0_eq : (box5125_15_gram10_left.bind (run row5125Orientation.signs 8 0xa16493a7a39664b993a7a396a19692a5a265a1749174647396baa6b9a4b974b993b7a697b487b37676b9b7a9)) = box5125_15_gram11_run0 := by decide +kernel

private def box5125_15_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram11_run0.bind (run row5125Orientation.signs 8 0xa16493a7a39664b993a7a396a19692a5a265a1749174647396baa6b9))).map Grid.toRows)
private def box5125_15_gram11_run8 : Option (Grid 12) := box5125_15_gram11_run8Rows.map Grid.ofRows
private theorem box5125_15_gram11_run8_eq : (box5125_15_gram11_run0.bind (run row5125Orientation.signs 8 0xa16493a7a39664b993a7a396a19692a5a265a1749174647396baa6b9)) = box5125_15_gram11_run8 := by decide +kernel

private def box5125_15_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram11_run8.bind (run row5125Orientation.signs 6 0xa16493a7a39664b993a7a396))).map Grid.toRows)
private def box5125_15_gram11_run16 : Option (Grid 12) := box5125_15_gram11_run16Rows.map Grid.ofRows
private theorem box5125_15_gram11_run16_eq : (box5125_15_gram11_run8.bind (run row5125Orientation.signs 6 0xa16493a7a39664b993a7a396)) = box5125_15_gram11_run16 := by decide +kernel

private theorem box5125_15_gram11_run : box5125_15_gram10_left.bind (run row5125Orientation.signs 22 0xa16493a7a39664b993a7a396a19692a5a265a1749174647396baa6b9a4b974b993b7a697b487b37676b9b7a9) = box5125_15_gram11_run16 :=
  run_from_eq row5125Orientation.signs 8 14 0xa16493a7a39664b993a7a396a19692a5a265a1749174647396baa6b9a4b974b993b7a697b487b37676b9b7a9 box5125_15_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 6 0xa16493a7a39664b993a7a396a19692a5a265a1749174647396baa6b9 box5125_15_gram11_run8_eq (box5125_15_gram11_run16_eq))

private def box5125_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram11_run16 0 0 6 9 (-94795526956392) false).map Grid.toRows)
private def box5125_15_gram11_left : Option (Grid 12) := box5125_15_gram11_leftRows.map Grid.ofRows
private theorem box5125_15_gram11_left_eq : splitChild? row5125Orientation.signs box5125_15_gram11_run16 0 0 6 9 (-94795526956392) false = box5125_15_gram11_left := by decide +kernel

private def box5125_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram11_run16 0 0 6 9 (-94795526956392) true).map Grid.toRows)
private def box5125_15_gram11_right : Option (Grid 12) := box5125_15_gram11_rightRows.map Grid.ofRows
private theorem box5125_15_gram11_right_eq : splitChild? row5125Orientation.signs box5125_15_gram11_run16 0 0 6 9 (-94795526956392) true = box5125_15_gram11_right := by decide +kernel

private def box5125_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram11_left.bind (run row5125Orientation.signs 8 0xa174a16464737132a4613241a6b976b964b943b993a7a496b396a3964296a695))).map Grid.toRows)
private def box5125_15_gram12_run0 : Option (Grid 12) := box5125_15_gram12_run0Rows.map Grid.ofRows
private theorem box5125_15_gram12_run0_eq : (box5125_15_gram11_left.bind (run row5125Orientation.signs 8 0xa174a16464737132a4613241a6b976b964b943b993a7a496b396a3964296a695)) = box5125_15_gram12_run0 := by decide +kernel

private def box5125_15_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram12_run0.bind (run row5125Orientation.signs 8 0xa174a16464737132a4613241a6b976b9))).map Grid.toRows)
private def box5125_15_gram12_run8 : Option (Grid 12) := box5125_15_gram12_run8Rows.map Grid.ofRows
private theorem box5125_15_gram12_run8_eq : (box5125_15_gram12_run0.bind (run row5125Orientation.signs 8 0xa174a16464737132a4613241a6b976b9)) = box5125_15_gram12_run8 := by decide +kernel

private theorem box5125_15_gram12_run : box5125_15_gram11_left.bind (run row5125Orientation.signs 16 0xa174a16464737132a4613241a6b976b964b943b993a7a496b396a3964296a695) = box5125_15_gram12_run8 :=
  run_from_eq row5125Orientation.signs 8 8 0xa174a16464737132a4613241a6b976b964b943b993a7a496b396a3964296a695 box5125_15_gram12_run0_eq (box5125_15_gram12_run8_eq)

def box5125_15_gram12 : Tree 12 := .close 16 0xa174a16464737132a4613241a6b976b964b943b993a7a496b396a3964296a695
private theorem box5125_15_gram12_checked : box5125_15_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box5125_15_gram12_run (by decide +kernel)

private def box5125_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram11_right.bind (run row5125Orientation.signs 8 0x42616421647042706430421043b993a7b396a3964296607464737063403164b943b976a993a7b396a396))).map Grid.toRows)
private def box5125_15_gram13_run0 : Option (Grid 12) := box5125_15_gram13_run0Rows.map Grid.ofRows
private theorem box5125_15_gram13_run0_eq : (box5125_15_gram11_right.bind (run row5125Orientation.signs 8 0x42616421647042706430421043b993a7b396a3964296607464737063403164b943b976a993a7b396a396)) = box5125_15_gram13_run0 := by decide +kernel

private def box5125_15_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram13_run0.bind (run row5125Orientation.signs 8 0x42616421647042706430421043b993a7b396a396429660746473))).map Grid.toRows)
private def box5125_15_gram13_run8 : Option (Grid 12) := box5125_15_gram13_run8Rows.map Grid.ofRows
private theorem box5125_15_gram13_run8_eq : (box5125_15_gram13_run0.bind (run row5125Orientation.signs 8 0x42616421647042706430421043b993a7b396a396429660746473)) = box5125_15_gram13_run8 := by decide +kernel

private def box5125_15_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram13_run8.bind (run row5125Orientation.signs 5 0x42616421647042706430))).map Grid.toRows)
private def box5125_15_gram13_run16 : Option (Grid 12) := box5125_15_gram13_run16Rows.map Grid.ofRows
private theorem box5125_15_gram13_run16_eq : (box5125_15_gram13_run8.bind (run row5125Orientation.signs 5 0x42616421647042706430)) = box5125_15_gram13_run16 := by decide +kernel

private theorem box5125_15_gram13_run : box5125_15_gram11_right.bind (run row5125Orientation.signs 21 0x42616421647042706430421043b993a7b396a3964296607464737063403164b943b976a993a7b396a396) = box5125_15_gram13_run16 :=
  run_from_eq row5125Orientation.signs 8 13 0x42616421647042706430421043b993a7b396a3964296607464737063403164b943b976a993a7b396a396 box5125_15_gram13_run0_eq (run_from_eq row5125Orientation.signs 8 5 0x42616421647042706430421043b993a7b396a396429660746473 box5125_15_gram13_run8_eq (box5125_15_gram13_run16_eq))

def box5125_15_gram13 : Tree 12 := .close 21 0x42616421647042706430421043b993a7b396a3964296607464737063403164b943b976a993a7b396a396
private theorem box5125_15_gram13_checked : box5125_15_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box5125_15_gram13_run (by decide +kernel)

def box5125_15_gram11 : Tree 12 := .split 22 0xa16493a7a39664b993a7a396a19692a5a265a1749174647396baa6b9a4b974b993b7a697b487b37676b9b7a9 6 9 (-94795526956392) box5125_15_gram12 box5125_15_gram13
private theorem box5125_15_gram11_checked : box5125_15_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box5125_15_gram11_run box5125_15_gram11_left_eq box5125_15_gram11_right_eq box5125_15_gram12_checked box5125_15_gram13_checked

private def box5125_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram10_right.bind (run row5125Orientation.signs 8 0xa4b8a697a2b592b5a17485ba76b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_15_gram14_run0 : Option (Grid 12) := box5125_15_gram14_run0Rows.map Grid.ofRows
private theorem box5125_15_gram14_run0_eq : (box5125_15_gram10_right.bind (run row5125Orientation.signs 8 0xa4b8a697a2b592b5a17485ba76b9b7a9b5a9b4a9)) = box5125_15_gram14_run0 := by decide +kernel

private def box5125_15_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram14_run0.bind (run row5125Orientation.signs 2 0xa4b8a697))).map Grid.toRows)
private def box5125_15_gram14_run8 : Option (Grid 12) := box5125_15_gram14_run8Rows.map Grid.ofRows
private theorem box5125_15_gram14_run8_eq : (box5125_15_gram14_run0.bind (run row5125Orientation.signs 2 0xa4b8a697)) = box5125_15_gram14_run8 := by decide +kernel

private theorem box5125_15_gram14_run : box5125_15_gram10_right.bind (run row5125Orientation.signs 10 0xa4b8a697a2b592b5a17485ba76b9b7a9b5a9b4a9) = box5125_15_gram14_run8 :=
  run_from_eq row5125Orientation.signs 8 2 0xa4b8a697a2b592b5a17485ba76b9b7a9b5a9b4a9 box5125_15_gram14_run0_eq (box5125_15_gram14_run8_eq)

private def box5125_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram14_run8 0 0 6 9 (-97309804089542) false).map Grid.toRows)
private def box5125_15_gram14_left : Option (Grid 12) := box5125_15_gram14_leftRows.map Grid.ofRows
private theorem box5125_15_gram14_left_eq : splitChild? row5125Orientation.signs box5125_15_gram14_run8 0 0 6 9 (-97309804089542) false = box5125_15_gram14_left := by decide +kernel

private def box5125_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram14_run8 0 0 6 9 (-97309804089542) true).map Grid.toRows)
private def box5125_15_gram14_right : Option (Grid 12) := box5125_15_gram14_rightRows.map Grid.ofRows
private theorem box5125_15_gram14_right_eq : splitChild? row5125Orientation.signs box5125_15_gram14_run8 0 0 6 9 (-97309804089542) true = box5125_15_gram14_right := by decide +kernel

private def box5125_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram14_left.bind (run row5125Orientation.signs 8 0x82b58165804151a686b5b2658165a1647143a192407265a9429692a5a2659174706386baa6b976b964b976a965a964a95196a695))).map Grid.toRows)
private def box5125_15_gram15_run0 : Option (Grid 12) := box5125_15_gram15_run0Rows.map Grid.ofRows
private theorem box5125_15_gram15_run0_eq : (box5125_15_gram14_left.bind (run row5125Orientation.signs 8 0x82b58165804151a686b5b2658165a1647143a192407265a9429692a5a2659174706386baa6b976b964b976a965a964a95196a695)) = box5125_15_gram15_run0 := by decide +kernel

private def box5125_15_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram15_run0.bind (run row5125Orientation.signs 8 0x82b58165804151a686b5b2658165a1647143a192407265a9429692a5a2659174706386ba))).map Grid.toRows)
private def box5125_15_gram15_run8 : Option (Grid 12) := box5125_15_gram15_run8Rows.map Grid.ofRows
private theorem box5125_15_gram15_run8_eq : (box5125_15_gram15_run0.bind (run row5125Orientation.signs 8 0x82b58165804151a686b5b2658165a1647143a192407265a9429692a5a2659174706386ba)) = box5125_15_gram15_run8 := by decide +kernel

private def box5125_15_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram15_run8.bind (run row5125Orientation.signs 8 0x82b58165804151a686b5b2658165a1647143a192))).map Grid.toRows)
private def box5125_15_gram15_run16 : Option (Grid 12) := box5125_15_gram15_run16Rows.map Grid.ofRows
private theorem box5125_15_gram15_run16_eq : (box5125_15_gram15_run8.bind (run row5125Orientation.signs 8 0x82b58165804151a686b5b2658165a1647143a192)) = box5125_15_gram15_run16 := by decide +kernel

private def box5125_15_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram15_run16.bind (run row5125Orientation.signs 2 0x82b58165))).map Grid.toRows)
private def box5125_15_gram15_run24 : Option (Grid 12) := box5125_15_gram15_run24Rows.map Grid.ofRows
private theorem box5125_15_gram15_run24_eq : (box5125_15_gram15_run16.bind (run row5125Orientation.signs 2 0x82b58165)) = box5125_15_gram15_run24 := by decide +kernel

private theorem box5125_15_gram15_run : box5125_15_gram14_left.bind (run row5125Orientation.signs 26 0x82b58165804151a686b5b2658165a1647143a192407265a9429692a5a2659174706386baa6b976b964b976a965a964a95196a695) = box5125_15_gram15_run24 :=
  run_from_eq row5125Orientation.signs 8 18 0x82b58165804151a686b5b2658165a1647143a192407265a9429692a5a2659174706386baa6b976b964b976a965a964a95196a695 box5125_15_gram15_run0_eq (run_from_eq row5125Orientation.signs 8 10 0x82b58165804151a686b5b2658165a1647143a192407265a9429692a5a2659174706386ba box5125_15_gram15_run8_eq (run_from_eq row5125Orientation.signs 8 2 0x82b58165804151a686b5b2658165a1647143a192 box5125_15_gram15_run16_eq (box5125_15_gram15_run24_eq)))

private def box5125_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram15_run24 0 0 10 11 (77902836628143) false).map Grid.toRows)
private def box5125_15_gram15_left : Option (Grid 12) := box5125_15_gram15_leftRows.map Grid.ofRows
private theorem box5125_15_gram15_left_eq : splitChild? row5125Orientation.signs box5125_15_gram15_run24 0 0 10 11 (77902836628143) false = box5125_15_gram15_left := by decide +kernel

private def box5125_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram15_run24 0 0 10 11 (77902836628143) true).map Grid.toRows)
private def box5125_15_gram15_right : Option (Grid 12) := box5125_15_gram15_rightRows.map Grid.ofRows
private theorem box5125_15_gram15_right_eq : splitChild? row5125Orientation.signs box5125_15_gram15_run24 0 0 10 11 (77902836628143) true = box5125_15_gram15_right := by decide +kernel

private def box5125_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram15_left.bind (run row5125Orientation.signs 8 0x642142706430431042ba64b943b9b4a9b3769376407676a5a2657063a46165baa6b976b974b9b7a9))).map Grid.toRows)
private def box5125_15_gram16_run0 : Option (Grid 12) := box5125_15_gram16_run0Rows.map Grid.ofRows
private theorem box5125_15_gram16_run0_eq : (box5125_15_gram15_left.bind (run row5125Orientation.signs 8 0x642142706430431042ba64b943b9b4a9b3769376407676a5a2657063a46165baa6b976b974b9b7a9)) = box5125_15_gram16_run0 := by decide +kernel

private def box5125_15_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram16_run0.bind (run row5125Orientation.signs 8 0x642142706430431042ba64b943b9b4a9b3769376407676a5))).map Grid.toRows)
private def box5125_15_gram16_run8 : Option (Grid 12) := box5125_15_gram16_run8Rows.map Grid.ofRows
private theorem box5125_15_gram16_run8_eq : (box5125_15_gram16_run0.bind (run row5125Orientation.signs 8 0x642142706430431042ba64b943b9b4a9b3769376407676a5)) = box5125_15_gram16_run8 := by decide +kernel

private def box5125_15_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram16_run8.bind (run row5125Orientation.signs 4 0x6421427064304310))).map Grid.toRows)
private def box5125_15_gram16_run16 : Option (Grid 12) := box5125_15_gram16_run16Rows.map Grid.ofRows
private theorem box5125_15_gram16_run16_eq : (box5125_15_gram16_run8.bind (run row5125Orientation.signs 4 0x6421427064304310)) = box5125_15_gram16_run16 := by decide +kernel

private theorem box5125_15_gram16_run : box5125_15_gram15_left.bind (run row5125Orientation.signs 20 0x642142706430431042ba64b943b9b4a9b3769376407676a5a2657063a46165baa6b976b974b9b7a9) = box5125_15_gram16_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0x642142706430431042ba64b943b9b4a9b3769376407676a5a2657063a46165baa6b976b974b9b7a9 box5125_15_gram16_run0_eq (run_from_eq row5125Orientation.signs 8 4 0x642142706430431042ba64b943b9b4a9b3769376407676a5 box5125_15_gram16_run8_eq (box5125_15_gram16_run16_eq))

def box5125_15_gram16 : Tree 12 := .close 20 0x642142706430431042ba64b943b9b4a9b3769376407676a5a2657063a46165baa6b976b974b9b7a9
private theorem box5125_15_gram16_checked : box5125_15_gram16.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box5125_15_gram16_run (by decide +kernel)

private def box5125_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram15_right.bind (run row5125Orientation.signs 8 0x865265818561827051b751b686b582b5b1658165b18480628271807187ba86ba85bab7a9b5a9b4a9))).map Grid.toRows)
private def box5125_15_gram17_run0 : Option (Grid 12) := box5125_15_gram17_run0Rows.map Grid.ofRows
private theorem box5125_15_gram17_run0_eq : (box5125_15_gram15_right.bind (run row5125Orientation.signs 8 0x865265818561827051b751b686b582b5b1658165b18480628271807187ba86ba85bab7a9b5a9b4a9)) = box5125_15_gram17_run0 := by decide +kernel

private def box5125_15_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram17_run0.bind (run row5125Orientation.signs 8 0x865265818561827051b751b686b582b5b1658165b1848062))).map Grid.toRows)
private def box5125_15_gram17_run8 : Option (Grid 12) := box5125_15_gram17_run8Rows.map Grid.ofRows
private theorem box5125_15_gram17_run8_eq : (box5125_15_gram17_run0.bind (run row5125Orientation.signs 8 0x865265818561827051b751b686b582b5b1658165b1848062)) = box5125_15_gram17_run8 := by decide +kernel

private def box5125_15_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram17_run8.bind (run row5125Orientation.signs 4 0x8652658185618270))).map Grid.toRows)
private def box5125_15_gram17_run16 : Option (Grid 12) := box5125_15_gram17_run16Rows.map Grid.ofRows
private theorem box5125_15_gram17_run16_eq : (box5125_15_gram17_run8.bind (run row5125Orientation.signs 4 0x8652658185618270)) = box5125_15_gram17_run16 := by decide +kernel

private theorem box5125_15_gram17_run : box5125_15_gram15_right.bind (run row5125Orientation.signs 20 0x865265818561827051b751b686b582b5b1658165b18480628271807187ba86ba85bab7a9b5a9b4a9) = box5125_15_gram17_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0x865265818561827051b751b686b582b5b1658165b18480628271807187ba86ba85bab7a9b5a9b4a9 box5125_15_gram17_run0_eq (run_from_eq row5125Orientation.signs 8 4 0x865265818561827051b751b686b582b5b1658165b1848062 box5125_15_gram17_run8_eq (box5125_15_gram17_run16_eq))

def box5125_15_gram17 : Tree 12 := .close 20 0x865265818561827051b751b686b582b5b1658165b18480628271807187ba86ba85bab7a9b5a9b4a9
private theorem box5125_15_gram17_checked : box5125_15_gram17.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box5125_15_gram17_run (by decide +kernel)

def box5125_15_gram15 : Tree 12 := .split 26 0x82b58165804151a686b5b2658165a1647143a192407265a9429692a5a2659174706386baa6b976b964b976a965a964a95196a695 10 11 (77902836628143) box5125_15_gram16 box5125_15_gram17
private theorem box5125_15_gram15_checked : box5125_15_gram15.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box5125_15_gram15_run box5125_15_gram15_left_eq box5125_15_gram15_right_eq box5125_15_gram16_checked box5125_15_gram17_checked

private def box5125_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram14_right.bind (run row5125Orientation.signs 8 0x71434371b1a9a19691747163a6b976b9))).map Grid.toRows)
private def box5125_15_gram18_run0 : Option (Grid 12) := box5125_15_gram18_run0Rows.map Grid.ofRows
private theorem box5125_15_gram18_run0_eq : (box5125_15_gram14_right.bind (run row5125Orientation.signs 8 0x71434371b1a9a19691747163a6b976b9)) = box5125_15_gram18_run0 := by decide +kernel

private theorem box5125_15_gram18_run : box5125_15_gram14_right.bind (run row5125Orientation.signs 8 0x71434371b1a9a19691747163a6b976b9) = box5125_15_gram18_run0 :=
  box5125_15_gram18_run0_eq

private def box5125_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram18_run0 0 0 10 11 (77902836628143) false).map Grid.toRows)
private def box5125_15_gram18_left : Option (Grid 12) := box5125_15_gram18_leftRows.map Grid.ofRows
private theorem box5125_15_gram18_left_eq : splitChild? row5125Orientation.signs box5125_15_gram18_run0 0 0 10 11 (77902836628143) false = box5125_15_gram18_left := by decide +kernel

private def box5125_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram18_run0 0 0 10 11 (77902836628143) true).map Grid.toRows)
private def box5125_15_gram18_right : Option (Grid 12) := box5125_15_gram18_rightRows.map Grid.ofRows
private theorem box5125_15_gram18_right_eq : splitChild? row5125Orientation.signs box5125_15_gram18_run0 0 0 10 11 (77902836628143) true = box5125_15_gram18_right := by decide +kernel

private def box5125_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram18_left.bind (run row5125Orientation.signs 8 0x64214270217071a9619742874296a19682b5918464734063714343718271b26187b974b964b971b9b1a8b498b196a196819686b58194918498ba65a98196b17682b59875b2659174706398ba87ba86ba85ba65baa6b976b974b9b7a9b5a9))).map Grid.toRows)
private def box5125_15_gram19_run0 : Option (Grid 12) := box5125_15_gram19_run0Rows.map Grid.ofRows
private theorem box5125_15_gram19_run0_eq : (box5125_15_gram18_left.bind (run row5125Orientation.signs 8 0x64214270217071a9619742874296a19682b5918464734063714343718271b26187b974b964b971b9b1a8b498b196a196819686b58194918498ba65a98196b17682b59875b2659174706398ba87ba86ba85ba65baa6b976b974b9b7a9b5a9)) = box5125_15_gram19_run0 := by decide +kernel

private def box5125_15_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram19_run0.bind (run row5125Orientation.signs 8 0x64214270217071a9619742874296a19682b5918464734063714343718271b26187b974b964b971b9b1a8b498b196a196819686b58194918498ba65a98196b17682b59875b2659174706398ba87ba))).map Grid.toRows)
private def box5125_15_gram19_run8 : Option (Grid 12) := box5125_15_gram19_run8Rows.map Grid.ofRows
private theorem box5125_15_gram19_run8_eq : (box5125_15_gram19_run0.bind (run row5125Orientation.signs 8 0x64214270217071a9619742874296a19682b5918464734063714343718271b26187b974b964b971b9b1a8b498b196a196819686b58194918498ba65a98196b17682b59875b2659174706398ba87ba)) = box5125_15_gram19_run8 := by decide +kernel

private def box5125_15_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram19_run8.bind (run row5125Orientation.signs 8 0x64214270217071a9619742874296a19682b5918464734063714343718271b26187b974b964b971b9b1a8b498b196a196819686b58194918498ba65a98196))).map Grid.toRows)
private def box5125_15_gram19_run16 : Option (Grid 12) := box5125_15_gram19_run16Rows.map Grid.ofRows
private theorem box5125_15_gram19_run16_eq : (box5125_15_gram19_run8.bind (run row5125Orientation.signs 8 0x64214270217071a9619742874296a19682b5918464734063714343718271b26187b974b964b971b9b1a8b498b196a196819686b58194918498ba65a98196)) = box5125_15_gram19_run16 := by decide +kernel

private def box5125_15_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram19_run16.bind (run row5125Orientation.signs 8 0x64214270217071a9619742874296a19682b5918464734063714343718271b26187b974b964b971b9b1a8b498b196))).map Grid.toRows)
private def box5125_15_gram19_run24 : Option (Grid 12) := box5125_15_gram19_run24Rows.map Grid.ofRows
private theorem box5125_15_gram19_run24_eq : (box5125_15_gram19_run16.bind (run row5125Orientation.signs 8 0x64214270217071a9619742874296a19682b5918464734063714343718271b26187b974b964b971b9b1a8b498b196)) = box5125_15_gram19_run24 := by decide +kernel

private def box5125_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram19_run24.bind (run row5125Orientation.signs 8 0x64214270217071a9619742874296a19682b5918464734063714343718271))).map Grid.toRows)
private def box5125_15_gram19_run32 : Option (Grid 12) := box5125_15_gram19_run32Rows.map Grid.ofRows
private theorem box5125_15_gram19_run32_eq : (box5125_15_gram19_run24.bind (run row5125Orientation.signs 8 0x64214270217071a9619742874296a19682b5918464734063714343718271)) = box5125_15_gram19_run32 := by decide +kernel

private def box5125_15_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram19_run32.bind (run row5125Orientation.signs 7 0x64214270217071a9619742874296))).map Grid.toRows)
private def box5125_15_gram19_run40 : Option (Grid 12) := box5125_15_gram19_run40Rows.map Grid.ofRows
private theorem box5125_15_gram19_run40_eq : (box5125_15_gram19_run32.bind (run row5125Orientation.signs 7 0x64214270217071a9619742874296)) = box5125_15_gram19_run40 := by decide +kernel

private theorem box5125_15_gram19_run : box5125_15_gram18_left.bind (run row5125Orientation.signs 47 0x64214270217071a9619742874296a19682b5918464734063714343718271b26187b974b964b971b9b1a8b498b196a196819686b58194918498ba65a98196b17682b59875b2659174706398ba87ba86ba85ba65baa6b976b974b9b7a9b5a9) = box5125_15_gram19_run40 :=
  run_from_eq row5125Orientation.signs 8 39 0x64214270217071a9619742874296a19682b5918464734063714343718271b26187b974b964b971b9b1a8b498b196a196819686b58194918498ba65a98196b17682b59875b2659174706398ba87ba86ba85ba65baa6b976b974b9b7a9b5a9 box5125_15_gram19_run0_eq (run_from_eq row5125Orientation.signs 8 31 0x64214270217071a9619742874296a19682b5918464734063714343718271b26187b974b964b971b9b1a8b498b196a196819686b58194918498ba65a98196b17682b59875b2659174706398ba87ba box5125_15_gram19_run8_eq (run_from_eq row5125Orientation.signs 8 23 0x64214270217071a9619742874296a19682b5918464734063714343718271b26187b974b964b971b9b1a8b498b196a196819686b58194918498ba65a98196 box5125_15_gram19_run16_eq (run_from_eq row5125Orientation.signs 8 15 0x64214270217071a9619742874296a19682b5918464734063714343718271b26187b974b964b971b9b1a8b498b196 box5125_15_gram19_run24_eq (run_from_eq row5125Orientation.signs 8 7 0x64214270217071a9619742874296a19682b5918464734063714343718271 box5125_15_gram19_run32_eq (box5125_15_gram19_run40_eq)))))

def box5125_15_gram19 : Tree 12 := .close 47 0x64214270217071a9619742874296a19682b5918464734063714343718271b26187b974b964b971b9b1a8b498b196a196819686b58194918498ba65a98196b17682b59875b2659174706398ba87ba86ba85ba65baa6b976b974b9b7a9b5a9
private theorem box5125_15_gram19_checked : box5125_15_gram19.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box5125_15_gram19_run (by decide +kernel)

private def box5125_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram18_right.bind (run row5125Orientation.signs 8 0x70b6b076b07470634063604376b14031431074b964b9b4a9a4b8b196b1849184b06340637143437198ba74b964b9b4a9a4b88196b176987591746173716398ba87ba86ba85baa6b976b974b9b7a9b4a9a4b8))).map Grid.toRows)
private def box5125_15_gram20_run0 : Option (Grid 12) := box5125_15_gram20_run0Rows.map Grid.ofRows
private theorem box5125_15_gram20_run0_eq : (box5125_15_gram18_right.bind (run row5125Orientation.signs 8 0x70b6b076b07470634063604376b14031431074b964b9b4a9a4b8b196b1849184b06340637143437198ba74b964b9b4a9a4b88196b176987591746173716398ba87ba86ba85baa6b976b974b9b7a9b4a9a4b8)) = box5125_15_gram20_run0 := by decide +kernel

private def box5125_15_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram20_run0.bind (run row5125Orientation.signs 8 0x70b6b076b07470634063604376b14031431074b964b9b4a9a4b8b196b1849184b06340637143437198ba74b964b9b4a9a4b88196b176987591746173716398ba87ba))).map Grid.toRows)
private def box5125_15_gram20_run8 : Option (Grid 12) := box5125_15_gram20_run8Rows.map Grid.ofRows
private theorem box5125_15_gram20_run8_eq : (box5125_15_gram20_run0.bind (run row5125Orientation.signs 8 0x70b6b076b07470634063604376b14031431074b964b9b4a9a4b8b196b1849184b06340637143437198ba74b964b9b4a9a4b88196b176987591746173716398ba87ba)) = box5125_15_gram20_run8 := by decide +kernel

private def box5125_15_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram20_run8.bind (run row5125Orientation.signs 8 0x70b6b076b07470634063604376b14031431074b964b9b4a9a4b8b196b1849184b06340637143437198ba74b964b9b4a9a4b8))).map Grid.toRows)
private def box5125_15_gram20_run16 : Option (Grid 12) := box5125_15_gram20_run16Rows.map Grid.ofRows
private theorem box5125_15_gram20_run16_eq : (box5125_15_gram20_run8.bind (run row5125Orientation.signs 8 0x70b6b076b07470634063604376b14031431074b964b9b4a9a4b8b196b1849184b06340637143437198ba74b964b9b4a9a4b8)) = box5125_15_gram20_run16 := by decide +kernel

private def box5125_15_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram20_run16.bind (run row5125Orientation.signs 8 0x70b6b076b07470634063604376b14031431074b964b9b4a9a4b8b196b1849184b063))).map Grid.toRows)
private def box5125_15_gram20_run24 : Option (Grid 12) := box5125_15_gram20_run24Rows.map Grid.ofRows
private theorem box5125_15_gram20_run24_eq : (box5125_15_gram20_run16.bind (run row5125Orientation.signs 8 0x70b6b076b07470634063604376b14031431074b964b9b4a9a4b8b196b1849184b063)) = box5125_15_gram20_run24 := by decide +kernel

private def box5125_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram20_run24.bind (run row5125Orientation.signs 8 0x70b6b076b07470634063604376b140314310))).map Grid.toRows)
private def box5125_15_gram20_run32 : Option (Grid 12) := box5125_15_gram20_run32Rows.map Grid.ofRows
private theorem box5125_15_gram20_run32_eq : (box5125_15_gram20_run24.bind (run row5125Orientation.signs 8 0x70b6b076b07470634063604376b140314310)) = box5125_15_gram20_run32 := by decide +kernel

private def box5125_15_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram20_run32.bind (run row5125Orientation.signs 1 0x70b6))).map Grid.toRows)
private def box5125_15_gram20_run40 : Option (Grid 12) := box5125_15_gram20_run40Rows.map Grid.ofRows
private theorem box5125_15_gram20_run40_eq : (box5125_15_gram20_run32.bind (run row5125Orientation.signs 1 0x70b6)) = box5125_15_gram20_run40 := by decide +kernel

private theorem box5125_15_gram20_run : box5125_15_gram18_right.bind (run row5125Orientation.signs 41 0x70b6b076b07470634063604376b14031431074b964b9b4a9a4b8b196b1849184b06340637143437198ba74b964b9b4a9a4b88196b176987591746173716398ba87ba86ba85baa6b976b974b9b7a9b4a9a4b8) = box5125_15_gram20_run40 :=
  run_from_eq row5125Orientation.signs 8 33 0x70b6b076b07470634063604376b14031431074b964b9b4a9a4b8b196b1849184b06340637143437198ba74b964b9b4a9a4b88196b176987591746173716398ba87ba86ba85baa6b976b974b9b7a9b4a9a4b8 box5125_15_gram20_run0_eq (run_from_eq row5125Orientation.signs 8 25 0x70b6b076b07470634063604376b14031431074b964b9b4a9a4b8b196b1849184b06340637143437198ba74b964b9b4a9a4b88196b176987591746173716398ba87ba box5125_15_gram20_run8_eq (run_from_eq row5125Orientation.signs 8 17 0x70b6b076b07470634063604376b14031431074b964b9b4a9a4b8b196b1849184b06340637143437198ba74b964b9b4a9a4b8 box5125_15_gram20_run16_eq (run_from_eq row5125Orientation.signs 8 9 0x70b6b076b07470634063604376b14031431074b964b9b4a9a4b8b196b1849184b063 box5125_15_gram20_run24_eq (run_from_eq row5125Orientation.signs 8 1 0x70b6b076b07470634063604376b140314310 box5125_15_gram20_run32_eq (box5125_15_gram20_run40_eq)))))

def box5125_15_gram20 : Tree 12 := .close 41 0x70b6b076b07470634063604376b14031431074b964b9b4a9a4b8b196b1849184b06340637143437198ba74b964b9b4a9a4b88196b176987591746173716398ba87ba86ba85baa6b976b974b9b7a9b4a9a4b8
private theorem box5125_15_gram20_checked : box5125_15_gram20.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box5125_15_gram20_run (by decide +kernel)

def box5125_15_gram18 : Tree 12 := .split 8 0x71434371b1a9a19691747163a6b976b9 10 11 (77902836628143) box5125_15_gram19 box5125_15_gram20
private theorem box5125_15_gram18_checked : box5125_15_gram18.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box5125_15_gram18_run box5125_15_gram18_left_eq box5125_15_gram18_right_eq box5125_15_gram19_checked box5125_15_gram20_checked

def box5125_15_gram14 : Tree 12 := .split 10 0xa4b8a697a2b592b5a17485ba76b9b7a9b5a9b4a9 6 9 (-97309804089542) box5125_15_gram15 box5125_15_gram18
private theorem box5125_15_gram14_checked : box5125_15_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box5125_15_gram14_run box5125_15_gram14_left_eq box5125_15_gram14_right_eq box5125_15_gram15_checked box5125_15_gram18_checked

def box5125_15_gram10 : Tree 12 := .split 1 0xa695 10 11 (61894015069963) box5125_15_gram11 box5125_15_gram14
private theorem box5125_15_gram10_checked : box5125_15_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box5125_15_gram10_run box5125_15_gram10_left_eq box5125_15_gram10_right_eq box5125_15_gram11_checked box5125_15_gram14_checked

private def box5125_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram9_right.bind (run row5125Orientation.signs 1 0x7143))).map Grid.toRows)
private def box5125_15_gram21_run0 : Option (Grid 12) := box5125_15_gram21_run0Rows.map Grid.ofRows
private theorem box5125_15_gram21_run0_eq : (box5125_15_gram9_right.bind (run row5125Orientation.signs 1 0x7143)) = box5125_15_gram21_run0 := by decide +kernel

private theorem box5125_15_gram21_run : box5125_15_gram9_right.bind (run row5125Orientation.signs 1 0x7143) = box5125_15_gram21_run0 :=
  box5125_15_gram21_run0_eq

private def box5125_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram21_run0 0 0 10 11 (61894015069963) false).map Grid.toRows)
private def box5125_15_gram21_left : Option (Grid 12) := box5125_15_gram21_leftRows.map Grid.ofRows
private theorem box5125_15_gram21_left_eq : splitChild? row5125Orientation.signs box5125_15_gram21_run0 0 0 10 11 (61894015069963) false = box5125_15_gram21_left := by decide +kernel

private def box5125_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram21_run0 0 0 10 11 (61894015069963) true).map Grid.toRows)
private def box5125_15_gram21_right : Option (Grid 12) := box5125_15_gram21_rightRows.map Grid.ofRows
private theorem box5125_15_gram21_right_eq : splitChild? row5125Orientation.signs box5125_15_gram21_run0 0 0 10 11 (61894015069963) true = box5125_15_gram21_right := by decide +kernel

private def box5125_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram21_left.bind (run row5125Orientation.signs 5 0x74b993b7b487b7a9b5a9))).map Grid.toRows)
private def box5125_15_gram22_run0 : Option (Grid 12) := box5125_15_gram22_run0Rows.map Grid.ofRows
private theorem box5125_15_gram22_run0_eq : (box5125_15_gram21_left.bind (run row5125Orientation.signs 5 0x74b993b7b487b7a9b5a9)) = box5125_15_gram22_run0 := by decide +kernel

private theorem box5125_15_gram22_run : box5125_15_gram21_left.bind (run row5125Orientation.signs 5 0x74b993b7b487b7a9b5a9) = box5125_15_gram22_run0 :=
  box5125_15_gram22_run0_eq

private def box5125_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram22_run0 0 0 6 9 (-52354182665582) false).map Grid.toRows)
private def box5125_15_gram22_left : Option (Grid 12) := box5125_15_gram22_leftRows.map Grid.ofRows
private theorem box5125_15_gram22_left_eq : splitChild? row5125Orientation.signs box5125_15_gram22_run0 0 0 6 9 (-52354182665582) false = box5125_15_gram22_left := by decide +kernel

private def box5125_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram22_run0 0 0 6 9 (-52354182665582) true).map Grid.toRows)
private def box5125_15_gram22_right : Option (Grid 12) := box5125_15_gram22_rightRows.map Grid.ofRows
private theorem box5125_15_gram22_right_eq : splitChild? row5125Orientation.signs box5125_15_gram22_run0 0 0 6 9 (-52354182665582) true = box5125_15_gram22_right := by decide +kernel

private def box5125_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram22_left.bind (run row5125Orientation.signs 8 0xb176b153714343714031b1737143b396437193b751a7b396a19691747163a6b976b964b993b7a697b396))).map Grid.toRows)
private def box5125_15_gram23_run0 : Option (Grid 12) := box5125_15_gram23_run0Rows.map Grid.ofRows
private theorem box5125_15_gram23_run0_eq : (box5125_15_gram22_left.bind (run row5125Orientation.signs 8 0xb176b153714343714031b1737143b396437193b751a7b396a19691747163a6b976b964b993b7a697b396)) = box5125_15_gram23_run0 := by decide +kernel

private def box5125_15_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram23_run0.bind (run row5125Orientation.signs 8 0xb176b153714343714031b1737143b396437193b751a7b396a196))).map Grid.toRows)
private def box5125_15_gram23_run8 : Option (Grid 12) := box5125_15_gram23_run8Rows.map Grid.ofRows
private theorem box5125_15_gram23_run8_eq : (box5125_15_gram23_run0.bind (run row5125Orientation.signs 8 0xb176b153714343714031b1737143b396437193b751a7b396a196)) = box5125_15_gram23_run8 := by decide +kernel

private def box5125_15_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram23_run8.bind (run row5125Orientation.signs 5 0xb176b153714343714031))).map Grid.toRows)
private def box5125_15_gram23_run16 : Option (Grid 12) := box5125_15_gram23_run16Rows.map Grid.ofRows
private theorem box5125_15_gram23_run16_eq : (box5125_15_gram23_run8.bind (run row5125Orientation.signs 5 0xb176b153714343714031)) = box5125_15_gram23_run16 := by decide +kernel

private theorem box5125_15_gram23_run : box5125_15_gram22_left.bind (run row5125Orientation.signs 21 0xb176b153714343714031b1737143b396437193b751a7b396a19691747163a6b976b964b993b7a697b396) = box5125_15_gram23_run16 :=
  run_from_eq row5125Orientation.signs 8 13 0xb176b153714343714031b1737143b396437193b751a7b396a19691747163a6b976b964b993b7a697b396 box5125_15_gram23_run0_eq (run_from_eq row5125Orientation.signs 8 5 0xb176b153714343714031b1737143b396437193b751a7b396a196 box5125_15_gram23_run8_eq (box5125_15_gram23_run16_eq))

private def box5125_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram23_run16 0 0 10 11 (45885193511782) false).map Grid.toRows)
private def box5125_15_gram23_left : Option (Grid 12) := box5125_15_gram23_leftRows.map Grid.ofRows
private theorem box5125_15_gram23_left_eq : splitChild? row5125Orientation.signs box5125_15_gram23_run16 0 0 10 11 (45885193511782) false = box5125_15_gram23_left := by decide +kernel

private def box5125_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram23_run16 0 0 10 11 (45885193511782) true).map Grid.toRows)
private def box5125_15_gram23_right : Option (Grid 12) := box5125_15_gram23_rightRows.map Grid.ofRows
private theorem box5125_15_gram23_right_eq : splitChild? row5125Orientation.signs box5125_15_gram23_run16 0 0 10 11 (45885193511782) true = box5125_15_gram23_right := by decide +kernel

private def box5125_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram23_left.bind (run row5125Orientation.signs 8 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b18481b5b18481b5516451ba54a9b265b184a164a4b964b965a993a7b487a487b1a691a6a396819686b598759174817498ba87ba86ba85baa6b976b974b9b7a9b5a9))).map Grid.toRows)
private def box5125_15_gram24_run0 : Option (Grid 12) := box5125_15_gram24_run0Rows.map Grid.ofRows
private theorem box5125_15_gram24_run0_eq : (box5125_15_gram23_left.bind (run row5125Orientation.signs 8 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b18481b5b18481b5516451ba54a9b265b184a164a4b964b965a993a7b487a487b1a691a6a396819686b598759174817498ba87ba86ba85baa6b976b974b9b7a9b5a9)) = box5125_15_gram24_run0 := by decide +kernel

private def box5125_15_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram24_run0.bind (run row5125Orientation.signs 8 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b18481b5b18481b5516451ba54a9b265b184a164a4b964b965a993a7b487a487b1a691a6a396819686b598759174817498ba))).map Grid.toRows)
private def box5125_15_gram24_run8 : Option (Grid 12) := box5125_15_gram24_run8Rows.map Grid.ofRows
private theorem box5125_15_gram24_run8_eq : (box5125_15_gram24_run0.bind (run row5125Orientation.signs 8 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b18481b5b18481b5516451ba54a9b265b184a164a4b964b965a993a7b487a487b1a691a6a396819686b598759174817498ba)) = box5125_15_gram24_run8 := by decide +kernel

private def box5125_15_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram24_run8.bind (run row5125Orientation.signs 8 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b18481b5b18481b5516451ba54a9b265b184a164a4b964b965a993a7b487a487b1a6))).map Grid.toRows)
private def box5125_15_gram24_run16 : Option (Grid 12) := box5125_15_gram24_run16Rows.map Grid.ofRows
private theorem box5125_15_gram24_run16_eq : (box5125_15_gram24_run8.bind (run row5125Orientation.signs 8 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b18481b5b18481b5516451ba54a9b265b184a164a4b964b965a993a7b487a487b1a6)) = box5125_15_gram24_run16 := by decide +kernel

private def box5125_15_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram24_run16.bind (run row5125Orientation.signs 8 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b18481b5b18481b5516451ba54a9b265b184))).map Grid.toRows)
private def box5125_15_gram24_run24 : Option (Grid 12) := box5125_15_gram24_run24Rows.map Grid.ofRows
private theorem box5125_15_gram24_run24_eq : (box5125_15_gram24_run16.bind (run row5125Orientation.signs 8 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b18481b5b18481b5516451ba54a9b265b184)) = box5125_15_gram24_run24 := by decide +kernel

private def box5125_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram24_run24.bind (run row5125Orientation.signs 8 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b184))).map Grid.toRows)
private def box5125_15_gram24_run32 : Option (Grid 12) := box5125_15_gram24_run32Rows.map Grid.ofRows
private theorem box5125_15_gram24_run32_eq : (box5125_15_gram24_run24.bind (run row5125Orientation.signs 8 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b184)) = box5125_15_gram24_run32 := by decide +kernel

private def box5125_15_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram24_run32.bind (run row5125Orientation.signs 8 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396))).map Grid.toRows)
private def box5125_15_gram24_run40 : Option (Grid 12) := box5125_15_gram24_run40Rows.map Grid.ofRows
private theorem box5125_15_gram24_run40_eq : (box5125_15_gram24_run32.bind (run row5125Orientation.signs 8 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396)) = box5125_15_gram24_run40 := by decide +kernel

private def box5125_15_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram24_run40.bind (run row5125Orientation.signs 8 0x81b5b18481b56074706351b2b26151ba))).map Grid.toRows)
private def box5125_15_gram24_run48 : Option (Grid 12) := box5125_15_gram24_run48Rows.map Grid.ofRows
private theorem box5125_15_gram24_run48_eq : (box5125_15_gram24_run40.bind (run row5125Orientation.signs 8 0x81b5b18481b56074706351b2b26151ba)) = box5125_15_gram24_run48 := by decide +kernel

private theorem box5125_15_gram24_run : box5125_15_gram23_left.bind (run row5125Orientation.signs 56 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b18481b5b18481b5516451ba54a9b265b184a164a4b964b965a993a7b487a487b1a691a6a396819686b598759174817498ba87ba86ba85baa6b976b974b9b7a9b5a9) = box5125_15_gram24_run48 :=
  run_from_eq row5125Orientation.signs 8 48 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b18481b5b18481b5516451ba54a9b265b184a164a4b964b965a993a7b487a487b1a691a6a396819686b598759174817498ba87ba86ba85baa6b976b974b9b7a9b5a9 box5125_15_gram24_run0_eq (run_from_eq row5125Orientation.signs 8 40 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b18481b5b18481b5516451ba54a9b265b184a164a4b964b965a993a7b487a487b1a691a6a396819686b598759174817498ba box5125_15_gram24_run8_eq (run_from_eq row5125Orientation.signs 8 32 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b18481b5b18481b5516451ba54a9b265b184a164a4b964b965a993a7b487a487b1a6 box5125_15_gram24_run16_eq (run_from_eq row5125Orientation.signs 8 24 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b18481b5b18481b5516451ba54a9b265b184 box5125_15_gram24_run24_eq (run_from_eq row5125Orientation.signs 8 16 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b184 box5125_15_gram24_run32_eq (run_from_eq row5125Orientation.signs 8 8 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396 box5125_15_gram24_run40_eq (box5125_15_gram24_run48_eq))))))

private def box5125_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram24_run48 0 0 6 9 (-63593088021572) false).map Grid.toRows)
private def box5125_15_gram24_left : Option (Grid 12) := box5125_15_gram24_leftRows.map Grid.ofRows
private theorem box5125_15_gram24_left_eq : splitChild? row5125Orientation.signs box5125_15_gram24_run48 0 0 6 9 (-63593088021572) false = box5125_15_gram24_left := by decide +kernel

private def box5125_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram24_run48 0 0 6 9 (-63593088021572) true).map Grid.toRows)
private def box5125_15_gram24_right : Option (Grid 12) := box5125_15_gram24_rightRows.map Grid.ofRows
private theorem box5125_15_gram24_right_eq : splitChild? row5125Orientation.signs box5125_15_gram24_run48 0 0 6 9 (-63593088021572) true = box5125_15_gram24_right := by decide +kernel

private def box5125_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram24_left.bind (run row5125Orientation.signs 8 0xa196a174916464a1a461a6b964b9a1b6b184a6b1))).map Grid.toRows)
private def box5125_15_gram25_run0 : Option (Grid 12) := box5125_15_gram25_run0Rows.map Grid.ofRows
private theorem box5125_15_gram25_run0_eq : (box5125_15_gram24_left.bind (run row5125Orientation.signs 8 0xa196a174916464a1a461a6b964b9a1b6b184a6b1)) = box5125_15_gram25_run0 := by decide +kernel

private def box5125_15_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram25_run0.bind (run row5125Orientation.signs 2 0xa196a174))).map Grid.toRows)
private def box5125_15_gram25_run8 : Option (Grid 12) := box5125_15_gram25_run8Rows.map Grid.ofRows
private theorem box5125_15_gram25_run8_eq : (box5125_15_gram25_run0.bind (run row5125Orientation.signs 2 0xa196a174)) = box5125_15_gram25_run8 := by decide +kernel

private theorem box5125_15_gram25_run : box5125_15_gram24_left.bind (run row5125Orientation.signs 10 0xa196a174916464a1a461a6b964b9a1b6b184a6b1) = box5125_15_gram25_run8 :=
  run_from_eq row5125Orientation.signs 8 2 0xa196a174916464a1a461a6b964b9a1b6b184a6b1 box5125_15_gram25_run0_eq (box5125_15_gram25_run8_eq)

def box5125_15_gram25 : Tree 12 := .close 10 0xa196a174916464a1a461a6b964b9a1b6b184a6b1
private theorem box5125_15_gram25_checked : box5125_15_gram25.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box5125_15_gram25_run (by decide +kernel)

private def box5125_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram24_right.bind (run row5125Orientation.signs 8 0x702121307210321021ba71b991b691a6b196a19672a5a2953295b1946194a17491646173706371436043a2b14371a461b2619261647076b964b971b993a7b1a691a6a396b19491647063a6b1))).map Grid.toRows)
private def box5125_15_gram26_run0 : Option (Grid 12) := box5125_15_gram26_run0Rows.map Grid.ofRows
private theorem box5125_15_gram26_run0_eq : (box5125_15_gram24_right.bind (run row5125Orientation.signs 8 0x702121307210321021ba71b991b691a6b196a19672a5a2953295b1946194a17491646173706371436043a2b14371a461b2619261647076b964b971b993a7b1a691a6a396b19491647063a6b1)) = box5125_15_gram26_run0 := by decide +kernel

private def box5125_15_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram26_run0.bind (run row5125Orientation.signs 8 0x702121307210321021ba71b991b691a6b196a19672a5a2953295b1946194a17491646173706371436043a2b14371a461b2619261647076b964b971b9))).map Grid.toRows)
private def box5125_15_gram26_run8 : Option (Grid 12) := box5125_15_gram26_run8Rows.map Grid.ofRows
private theorem box5125_15_gram26_run8_eq : (box5125_15_gram26_run0.bind (run row5125Orientation.signs 8 0x702121307210321021ba71b991b691a6b196a19672a5a2953295b1946194a17491646173706371436043a2b14371a461b2619261647076b964b971b9)) = box5125_15_gram26_run8 := by decide +kernel

private def box5125_15_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram26_run8.bind (run row5125Orientation.signs 8 0x702121307210321021ba71b991b691a6b196a19672a5a2953295b1946194a17491646173706371436043a2b1))).map Grid.toRows)
private def box5125_15_gram26_run16 : Option (Grid 12) := box5125_15_gram26_run16Rows.map Grid.ofRows
private theorem box5125_15_gram26_run16_eq : (box5125_15_gram26_run8.bind (run row5125Orientation.signs 8 0x702121307210321021ba71b991b691a6b196a19672a5a2953295b1946194a17491646173706371436043a2b1)) = box5125_15_gram26_run16 := by decide +kernel

private def box5125_15_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram26_run16.bind (run row5125Orientation.signs 8 0x702121307210321021ba71b991b691a6b196a19672a5a2953295b194))).map Grid.toRows)
private def box5125_15_gram26_run24 : Option (Grid 12) := box5125_15_gram26_run24Rows.map Grid.ofRows
private theorem box5125_15_gram26_run24_eq : (box5125_15_gram26_run16.bind (run row5125Orientation.signs 8 0x702121307210321021ba71b991b691a6b196a19672a5a2953295b194)) = box5125_15_gram26_run24 := by decide +kernel

private def box5125_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram26_run24.bind (run row5125Orientation.signs 6 0x702121307210321021ba71b9))).map Grid.toRows)
private def box5125_15_gram26_run32 : Option (Grid 12) := box5125_15_gram26_run32Rows.map Grid.ofRows
private theorem box5125_15_gram26_run32_eq : (box5125_15_gram26_run24.bind (run row5125Orientation.signs 6 0x702121307210321021ba71b9)) = box5125_15_gram26_run32 := by decide +kernel

private theorem box5125_15_gram26_run : box5125_15_gram24_right.bind (run row5125Orientation.signs 38 0x702121307210321021ba71b991b691a6b196a19672a5a2953295b1946194a17491646173706371436043a2b14371a461b2619261647076b964b971b993a7b1a691a6a396b19491647063a6b1) = box5125_15_gram26_run32 :=
  run_from_eq row5125Orientation.signs 8 30 0x702121307210321021ba71b991b691a6b196a19672a5a2953295b1946194a17491646173706371436043a2b14371a461b2619261647076b964b971b993a7b1a691a6a396b19491647063a6b1 box5125_15_gram26_run0_eq (run_from_eq row5125Orientation.signs 8 22 0x702121307210321021ba71b991b691a6b196a19672a5a2953295b1946194a17491646173706371436043a2b14371a461b2619261647076b964b971b9 box5125_15_gram26_run8_eq (run_from_eq row5125Orientation.signs 8 14 0x702121307210321021ba71b991b691a6b196a19672a5a2953295b1946194a17491646173706371436043a2b1 box5125_15_gram26_run16_eq (run_from_eq row5125Orientation.signs 8 6 0x702121307210321021ba71b991b691a6b196a19672a5a2953295b194 box5125_15_gram26_run24_eq (box5125_15_gram26_run32_eq))))

def box5125_15_gram26 : Tree 12 := .close 38 0x702121307210321021ba71b991b691a6b196a19672a5a2953295b1946194a17491646173706371436043a2b14371a461b2619261647076b964b971b993a7b1a691a6a396b19491647063a6b1
private theorem box5125_15_gram26_checked : box5125_15_gram26.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box5125_15_gram26_run (by decide +kernel)

def box5125_15_gram24 : Tree 12 := .split 56 0x81b5b18481b56074706351b2b26151ba93a7b18481b551b2b261b1846074a396407681b551b2b26151ba93a7a396b18481b5b18481b5516451ba54a9b265b184a164a4b964b965a993a7b487a487b1a691a6a396819686b598759174817498ba87ba86ba85baa6b976b974b9b7a9b5a9 6 9 (-63593088021572) box5125_15_gram25 box5125_15_gram26
private theorem box5125_15_gram24_checked : box5125_15_gram24.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box5125_15_gram24_run box5125_15_gram24_left_eq box5125_15_gram24_right_eq box5125_15_gram25_checked box5125_15_gram26_checked

private def box5125_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram23_right.bind (run row5125Orientation.signs 8 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271b2613261403182b54295b18481748074617371434371b261b265b1848071804165a95487b1a68196987591748174716398ba87ba86ba85baa6b976b9b7a9b5a9))).map Grid.toRows)
private def box5125_15_gram27_run0 : Option (Grid 12) := box5125_15_gram27_run0Rows.map Grid.ofRows
private theorem box5125_15_gram27_run0_eq : (box5125_15_gram23_right.bind (run row5125Orientation.signs 8 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271b2613261403182b54295b18481748074617371434371b261b265b1848071804165a95487b1a68196987591748174716398ba87ba86ba85baa6b976b9b7a9b5a9)) = box5125_15_gram27_run0 := by decide +kernel

private def box5125_15_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram27_run0.bind (run row5125Orientation.signs 8 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271b2613261403182b54295b18481748074617371434371b261b265b1848071804165a95487b1a681969875917481747163))).map Grid.toRows)
private def box5125_15_gram27_run8 : Option (Grid 12) := box5125_15_gram27_run8Rows.map Grid.ofRows
private theorem box5125_15_gram27_run8_eq : (box5125_15_gram27_run0.bind (run row5125Orientation.signs 8 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271b2613261403182b54295b18481748074617371434371b261b265b1848071804165a95487b1a681969875917481747163)) = box5125_15_gram27_run8 := by decide +kernel

private def box5125_15_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram27_run8.bind (run row5125Orientation.signs 8 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271b2613261403182b54295b18481748074617371434371b261b265b18480718041))).map Grid.toRows)
private def box5125_15_gram27_run16 : Option (Grid 12) := box5125_15_gram27_run16Rows.map Grid.ofRows
private theorem box5125_15_gram27_run16_eq : (box5125_15_gram27_run8.bind (run row5125Orientation.signs 8 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271b2613261403182b54295b18481748074617371434371b261b265b18480718041)) = box5125_15_gram27_run16 := by decide +kernel

private def box5125_15_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram27_run16.bind (run row5125Orientation.signs 8 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271b2613261403182b54295b18481748074))).map Grid.toRows)
private def box5125_15_gram27_run24 : Option (Grid 12) := box5125_15_gram27_run24Rows.map Grid.ofRows
private theorem box5125_15_gram27_run24_eq : (box5125_15_gram27_run16.bind (run row5125Orientation.signs 8 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271b2613261403182b54295b18481748074)) = box5125_15_gram27_run24 := by decide +kernel

private def box5125_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram27_run24.bind (run row5125Orientation.signs 8 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271))).map Grid.toRows)
private def box5125_15_gram27_run32 : Option (Grid 12) := box5125_15_gram27_run32Rows.map Grid.ofRows
private theorem box5125_15_gram27_run32_eq : (box5125_15_gram27_run24.bind (run row5125Orientation.signs 8 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271)) = box5125_15_gram27_run32 := by decide +kernel

private def box5125_15_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram27_run32.bind (run row5125Orientation.signs 8 0x706376436052764270426042426140316421432142703240643021306420))).map Grid.toRows)
private def box5125_15_gram27_run40 : Option (Grid 12) := box5125_15_gram27_run40Rows.map Grid.ofRows
private theorem box5125_15_gram27_run40_eq : (box5125_15_gram27_run32.bind (run row5125Orientation.signs 8 0x706376436052764270426042426140316421432142703240643021306420)) = box5125_15_gram27_run40 := by decide +kernel

private def box5125_15_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram27_run40.bind (run row5125Orientation.signs 7 0x7063764360527642704260424261))).map Grid.toRows)
private def box5125_15_gram27_run48 : Option (Grid 12) := box5125_15_gram27_run48Rows.map Grid.ofRows
private theorem box5125_15_gram27_run48_eq : (box5125_15_gram27_run40.bind (run row5125Orientation.signs 7 0x7063764360527642704260424261)) = box5125_15_gram27_run48 := by decide +kernel

private theorem box5125_15_gram27_run : box5125_15_gram23_right.bind (run row5125Orientation.signs 55 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271b2613261403182b54295b18481748074617371434371b261b265b1848071804165a95487b1a68196987591748174716398ba87ba86ba85baa6b976b9b7a9b5a9) = box5125_15_gram27_run48 :=
  run_from_eq row5125Orientation.signs 8 47 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271b2613261403182b54295b18481748074617371434371b261b265b1848071804165a95487b1a68196987591748174716398ba87ba86ba85baa6b976b9b7a9b5a9 box5125_15_gram27_run0_eq (run_from_eq row5125Orientation.signs 8 39 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271b2613261403182b54295b18481748074617371434371b261b265b1848071804165a95487b1a681969875917481747163 box5125_15_gram27_run8_eq (run_from_eq row5125Orientation.signs 8 31 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271b2613261403182b54295b18481748074617371434371b261b265b18480718041 box5125_15_gram27_run16_eq (run_from_eq row5125Orientation.signs 8 23 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271b2613261403182b54295b18481748074 box5125_15_gram27_run24_eq (run_from_eq row5125Orientation.signs 8 15 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271 box5125_15_gram27_run32_eq (run_from_eq row5125Orientation.signs 8 7 0x706376436052764270426042426140316421432142703240643021306420 box5125_15_gram27_run40_eq (box5125_15_gram27_run48_eq))))))

def box5125_15_gram27 : Tree 12 := .close 55 0x706376436052764270426042426140316421432142703240643021306420421042875087408782b5807280628271b2613261403182b54295b18481748074617371434371b261b265b1848071804165a95487b1a68196987591748174716398ba87ba86ba85baa6b976b9b7a9b5a9
private theorem box5125_15_gram27_checked : box5125_15_gram27.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box5125_15_gram27_run (by decide +kernel)

def box5125_15_gram23 : Tree 12 := .split 21 0xb176b153714343714031b1737143b396437193b751a7b396a19691747163a6b976b964b993b7a697b396 10 11 (45885193511782) box5125_15_gram24 box5125_15_gram27
private theorem box5125_15_gram23_checked : box5125_15_gram23.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box5125_15_gram23_run box5125_15_gram23_left_eq box5125_15_gram23_right_eq box5125_15_gram24_checked box5125_15_gram27_checked

private def box5125_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram22_right.bind (run row5125Orientation.signs 8 0x65105062605260315031652165a951a7a6976173714351624371762165a9a1969174617371635163a6b976b965b9a697))).map Grid.toRows)
private def box5125_15_gram28_run0 : Option (Grid 12) := box5125_15_gram28_run0Rows.map Grid.ofRows
private theorem box5125_15_gram28_run0_eq : (box5125_15_gram22_right.bind (run row5125Orientation.signs 8 0x65105062605260315031652165a951a7a6976173714351624371762165a9a1969174617371635163a6b976b965b9a697)) = box5125_15_gram28_run0 := by decide +kernel

private def box5125_15_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram28_run0.bind (run row5125Orientation.signs 8 0x65105062605260315031652165a951a7a6976173714351624371762165a9a196))).map Grid.toRows)
private def box5125_15_gram28_run8 : Option (Grid 12) := box5125_15_gram28_run8Rows.map Grid.ofRows
private theorem box5125_15_gram28_run8_eq : (box5125_15_gram28_run0.bind (run row5125Orientation.signs 8 0x65105062605260315031652165a951a7a6976173714351624371762165a9a196)) = box5125_15_gram28_run8 := by decide +kernel

private def box5125_15_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram28_run8.bind (run row5125Orientation.signs 8 0x65105062605260315031652165a951a7))).map Grid.toRows)
private def box5125_15_gram28_run16 : Option (Grid 12) := box5125_15_gram28_run16Rows.map Grid.ofRows
private theorem box5125_15_gram28_run16_eq : (box5125_15_gram28_run8.bind (run row5125Orientation.signs 8 0x65105062605260315031652165a951a7)) = box5125_15_gram28_run16 := by decide +kernel

private theorem box5125_15_gram28_run : box5125_15_gram22_right.bind (run row5125Orientation.signs 24 0x65105062605260315031652165a951a7a6976173714351624371762165a9a1969174617371635163a6b976b965b9a697) = box5125_15_gram28_run16 :=
  run_from_eq row5125Orientation.signs 8 16 0x65105062605260315031652165a951a7a6976173714351624371762165a9a1969174617371635163a6b976b965b9a697 box5125_15_gram28_run0_eq (run_from_eq row5125Orientation.signs 8 8 0x65105062605260315031652165a951a7a6976173714351624371762165a9a196 box5125_15_gram28_run8_eq (box5125_15_gram28_run16_eq))

def box5125_15_gram28 : Tree 12 := .close 24 0x65105062605260315031652165a951a7a6976173714351624371762165a9a1969174617371635163a6b976b965b9a697
private theorem box5125_15_gram28_checked : box5125_15_gram28.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box5125_15_gram28_run (by decide +kernel)

def box5125_15_gram22 : Tree 12 := .split 5 0x74b993b7b487b7a9b5a9 6 9 (-52354182665582) box5125_15_gram23 box5125_15_gram28
private theorem box5125_15_gram22_checked : box5125_15_gram22.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box5125_15_gram22_run box5125_15_gram22_left_eq box5125_15_gram22_right_eq box5125_15_gram23_checked box5125_15_gram28_checked

private def box5125_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram21_right.bind (run row5125Orientation.signs 8 0x7143437161737143437191747163a6b976b974b9b7a9b4a9))).map Grid.toRows)
private def box5125_15_gram29_run0 : Option (Grid 12) := box5125_15_gram29_run0Rows.map Grid.ofRows
private theorem box5125_15_gram29_run0_eq : (box5125_15_gram21_right.bind (run row5125Orientation.signs 8 0x7143437161737143437191747163a6b976b974b9b7a9b4a9)) = box5125_15_gram29_run0 := by decide +kernel

private def box5125_15_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram29_run0.bind (run row5125Orientation.signs 4 0x7143437161737143))).map Grid.toRows)
private def box5125_15_gram29_run8 : Option (Grid 12) := box5125_15_gram29_run8Rows.map Grid.ofRows
private theorem box5125_15_gram29_run8_eq : (box5125_15_gram29_run0.bind (run row5125Orientation.signs 4 0x7143437161737143)) = box5125_15_gram29_run8 := by decide +kernel

private theorem box5125_15_gram29_run : box5125_15_gram21_right.bind (run row5125Orientation.signs 12 0x7143437161737143437191747163a6b976b974b9b7a9b4a9) = box5125_15_gram29_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x7143437161737143437191747163a6b976b974b9b7a9b4a9 box5125_15_gram29_run0_eq (box5125_15_gram29_run8_eq)

private def box5125_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram29_run8 0 0 6 9 (-52354182665582) false).map Grid.toRows)
private def box5125_15_gram29_left : Option (Grid 12) := box5125_15_gram29_leftRows.map Grid.ofRows
private theorem box5125_15_gram29_left_eq : splitChild? row5125Orientation.signs box5125_15_gram29_run8 0 0 6 9 (-52354182665582) false = box5125_15_gram29_left := by decide +kernel

private def box5125_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram29_run8 0 0 6 9 (-52354182665582) true).map Grid.toRows)
private def box5125_15_gram29_right : Option (Grid 12) := box5125_15_gram29_rightRows.map Grid.ofRows
private theorem box5125_15_gram29_right_eq : splitChild? row5125Orientation.signs box5125_15_gram29_run8 0 0 6 9 (-52354182665582) true = box5125_15_gram29_right := by decide +kernel

private def box5125_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram29_left.bind (run row5125Orientation.signs 8 0xa196a697762121303210213051a7a19632612130321032612130a697b3969063936132617621))).map Grid.toRows)
private def box5125_15_gram30_run0 : Option (Grid 12) := box5125_15_gram30_run0Rows.map Grid.ofRows
private theorem box5125_15_gram30_run0_eq : (box5125_15_gram29_left.bind (run row5125Orientation.signs 8 0xa196a697762121303210213051a7a19632612130321032612130a697b3969063936132617621)) = box5125_15_gram30_run0 := by decide +kernel

private def box5125_15_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram30_run0.bind (run row5125Orientation.signs 8 0xa196a697762121303210213051a7a196326121303210))).map Grid.toRows)
private def box5125_15_gram30_run8 : Option (Grid 12) := box5125_15_gram30_run8Rows.map Grid.ofRows
private theorem box5125_15_gram30_run8_eq : (box5125_15_gram30_run0.bind (run row5125Orientation.signs 8 0xa196a697762121303210213051a7a196326121303210)) = box5125_15_gram30_run8 := by decide +kernel

private def box5125_15_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram30_run8.bind (run row5125Orientation.signs 3 0xa196a6977621))).map Grid.toRows)
private def box5125_15_gram30_run16 : Option (Grid 12) := box5125_15_gram30_run16Rows.map Grid.ofRows
private theorem box5125_15_gram30_run16_eq : (box5125_15_gram30_run8.bind (run row5125Orientation.signs 3 0xa196a6977621)) = box5125_15_gram30_run16 := by decide +kernel

private theorem box5125_15_gram30_run : box5125_15_gram29_left.bind (run row5125Orientation.signs 19 0xa196a697762121303210213051a7a19632612130321032612130a697b3969063936132617621) = box5125_15_gram30_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0xa196a697762121303210213051a7a19632612130321032612130a697b3969063936132617621 box5125_15_gram30_run0_eq (run_from_eq row5125Orientation.signs 8 3 0xa196a697762121303210213051a7a196326121303210 box5125_15_gram30_run8_eq (box5125_15_gram30_run16_eq))

private def box5125_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram30_run16 0 0 10 11 (77902836628143) false).map Grid.toRows)
private def box5125_15_gram30_left : Option (Grid 12) := box5125_15_gram30_leftRows.map Grid.ofRows
private theorem box5125_15_gram30_left_eq : splitChild? row5125Orientation.signs box5125_15_gram30_run16 0 0 10 11 (77902836628143) false = box5125_15_gram30_left := by decide +kernel

private def box5125_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_15_gram30_run16 0 0 10 11 (77902836628143) true).map Grid.toRows)
private def box5125_15_gram30_right : Option (Grid 12) := box5125_15_gram30_rightRows.map Grid.ofRows
private theorem box5125_15_gram30_right_eq : splitChild? row5125Orientation.signs box5125_15_gram30_run16 0 0 10 11 (77902836628143) true = box5125_15_gram30_right := by decide +kernel

private def box5125_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram30_left.bind (run row5125Orientation.signs 8 0x50b65086b07686b5b08570856085806580948074b063406350628651904150314031652164b9b498518781965196907686b5918443716031652198ba65a9518781969875917461737143437198ba87ba86ba85baa6b976b974b9b7a9b5a951a7))).map Grid.toRows)
private def box5125_15_gram31_run0 : Option (Grid 12) := box5125_15_gram31_run0Rows.map Grid.ofRows
private theorem box5125_15_gram31_run0_eq : (box5125_15_gram30_left.bind (run row5125Orientation.signs 8 0x50b65086b07686b5b08570856085806580948074b063406350628651904150314031652164b9b498518781965196907686b5918443716031652198ba65a9518781969875917461737143437198ba87ba86ba85baa6b976b974b9b7a9b5a951a7)) = box5125_15_gram31_run0 := by decide +kernel

private def box5125_15_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram31_run0.bind (run row5125Orientation.signs 8 0x50b65086b07686b5b08570856085806580948074b063406350628651904150314031652164b9b498518781965196907686b5918443716031652198ba65a9518781969875917461737143437198ba87ba))).map Grid.toRows)
private def box5125_15_gram31_run8 : Option (Grid 12) := box5125_15_gram31_run8Rows.map Grid.ofRows
private theorem box5125_15_gram31_run8_eq : (box5125_15_gram31_run0.bind (run row5125Orientation.signs 8 0x50b65086b07686b5b08570856085806580948074b063406350628651904150314031652164b9b498518781965196907686b5918443716031652198ba65a9518781969875917461737143437198ba87ba)) = box5125_15_gram31_run8 := by decide +kernel

private def box5125_15_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram31_run8.bind (run row5125Orientation.signs 8 0x50b65086b07686b5b08570856085806580948074b063406350628651904150314031652164b9b498518781965196907686b5918443716031652198ba65a95187))).map Grid.toRows)
private def box5125_15_gram31_run16 : Option (Grid 12) := box5125_15_gram31_run16Rows.map Grid.ofRows
private theorem box5125_15_gram31_run16_eq : (box5125_15_gram31_run8.bind (run row5125Orientation.signs 8 0x50b65086b07686b5b08570856085806580948074b063406350628651904150314031652164b9b498518781965196907686b5918443716031652198ba65a95187)) = box5125_15_gram31_run16 := by decide +kernel

private def box5125_15_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram31_run16.bind (run row5125Orientation.signs 8 0x50b65086b07686b5b08570856085806580948074b063406350628651904150314031652164b9b4985187819651969076))).map Grid.toRows)
private def box5125_15_gram31_run24 : Option (Grid 12) := box5125_15_gram31_run24Rows.map Grid.ofRows
private theorem box5125_15_gram31_run24_eq : (box5125_15_gram31_run16.bind (run row5125Orientation.signs 8 0x50b65086b07686b5b08570856085806580948074b063406350628651904150314031652164b9b4985187819651969076)) = box5125_15_gram31_run24 := by decide +kernel

private def box5125_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram31_run24.bind (run row5125Orientation.signs 8 0x50b65086b07686b5b08570856085806580948074b06340635062865190415031))).map Grid.toRows)
private def box5125_15_gram31_run32 : Option (Grid 12) := box5125_15_gram31_run32Rows.map Grid.ofRows
private theorem box5125_15_gram31_run32_eq : (box5125_15_gram31_run24.bind (run row5125Orientation.signs 8 0x50b65086b07686b5b08570856085806580948074b06340635062865190415031)) = box5125_15_gram31_run32 := by decide +kernel

private def box5125_15_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram31_run32.bind (run row5125Orientation.signs 8 0x50b65086b07686b5b085708560858065))).map Grid.toRows)
private def box5125_15_gram31_run40 : Option (Grid 12) := box5125_15_gram31_run40Rows.map Grid.ofRows
private theorem box5125_15_gram31_run40_eq : (box5125_15_gram31_run32.bind (run row5125Orientation.signs 8 0x50b65086b07686b5b085708560858065)) = box5125_15_gram31_run40 := by decide +kernel

private theorem box5125_15_gram31_run : box5125_15_gram30_left.bind (run row5125Orientation.signs 48 0x50b65086b07686b5b08570856085806580948074b063406350628651904150314031652164b9b498518781965196907686b5918443716031652198ba65a9518781969875917461737143437198ba87ba86ba85baa6b976b974b9b7a9b5a951a7) = box5125_15_gram31_run40 :=
  run_from_eq row5125Orientation.signs 8 40 0x50b65086b07686b5b08570856085806580948074b063406350628651904150314031652164b9b498518781965196907686b5918443716031652198ba65a9518781969875917461737143437198ba87ba86ba85baa6b976b974b9b7a9b5a951a7 box5125_15_gram31_run0_eq (run_from_eq row5125Orientation.signs 8 32 0x50b65086b07686b5b08570856085806580948074b063406350628651904150314031652164b9b498518781965196907686b5918443716031652198ba65a9518781969875917461737143437198ba87ba box5125_15_gram31_run8_eq (run_from_eq row5125Orientation.signs 8 24 0x50b65086b07686b5b08570856085806580948074b063406350628651904150314031652164b9b498518781965196907686b5918443716031652198ba65a95187 box5125_15_gram31_run16_eq (run_from_eq row5125Orientation.signs 8 16 0x50b65086b07686b5b08570856085806580948074b063406350628651904150314031652164b9b4985187819651969076 box5125_15_gram31_run24_eq (run_from_eq row5125Orientation.signs 8 8 0x50b65086b07686b5b08570856085806580948074b06340635062865190415031 box5125_15_gram31_run32_eq (box5125_15_gram31_run40_eq)))))

def box5125_15_gram31 : Tree 12 := .close 48 0x50b65086b07686b5b08570856085806580948074b063406350628651904150314031652164b9b498518781965196907686b5918443716031652198ba65a9518781969875917461737143437198ba87ba86ba85baa6b976b974b9b7a9b5a951a7
private theorem box5125_15_gram31_checked : box5125_15_gram31.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box5125_15_gram31_run (by decide +kernel)

private def box5125_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram30_right.bind (run row5125Orientation.signs 8 0x105351625062603165a9518787b581746173716385baa6b976b9b7a9b5a9))).map Grid.toRows)
private def box5125_15_gram32_run0 : Option (Grid 12) := box5125_15_gram32_run0Rows.map Grid.ofRows
private theorem box5125_15_gram32_run0_eq : (box5125_15_gram30_right.bind (run row5125Orientation.signs 8 0x105351625062603165a9518787b581746173716385baa6b976b9b7a9b5a9)) = box5125_15_gram32_run0 := by decide +kernel

private def box5125_15_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram32_run0.bind (run row5125Orientation.signs 7 0x105351625062603165a9518787b5))).map Grid.toRows)
private def box5125_15_gram32_run8 : Option (Grid 12) := box5125_15_gram32_run8Rows.map Grid.ofRows
private theorem box5125_15_gram32_run8_eq : (box5125_15_gram32_run0.bind (run row5125Orientation.signs 7 0x105351625062603165a9518787b5)) = box5125_15_gram32_run8 := by decide +kernel

private theorem box5125_15_gram32_run : box5125_15_gram30_right.bind (run row5125Orientation.signs 15 0x105351625062603165a9518787b581746173716385baa6b976b9b7a9b5a9) = box5125_15_gram32_run8 :=
  run_from_eq row5125Orientation.signs 8 7 0x105351625062603165a9518787b581746173716385baa6b976b9b7a9b5a9 box5125_15_gram32_run0_eq (box5125_15_gram32_run8_eq)

def box5125_15_gram32 : Tree 12 := .close 15 0x105351625062603165a9518787b581746173716385baa6b976b9b7a9b5a9
private theorem box5125_15_gram32_checked : box5125_15_gram32.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box5125_15_gram32_run (by decide +kernel)

def box5125_15_gram30 : Tree 12 := .split 19 0xa196a697762121303210213051a7a19632612130321032612130a697b3969063936132617621 10 11 (77902836628143) box5125_15_gram31 box5125_15_gram32
private theorem box5125_15_gram30_checked : box5125_15_gram30.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box5125_15_gram30_run box5125_15_gram30_left_eq box5125_15_gram30_right_eq box5125_15_gram31_checked box5125_15_gram32_checked

private def box5125_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram29_right.bind (run row5125Orientation.signs 3 0x7163617276b9))).map Grid.toRows)
private def box5125_15_gram33_run0 : Option (Grid 12) := box5125_15_gram33_run0Rows.map Grid.ofRows
private theorem box5125_15_gram33_run0_eq : (box5125_15_gram29_right.bind (run row5125Orientation.signs 3 0x7163617276b9)) = box5125_15_gram33_run0 := by decide +kernel

private theorem box5125_15_gram33_run : box5125_15_gram29_right.bind (run row5125Orientation.signs 3 0x7163617276b9) = box5125_15_gram33_run0 :=
  box5125_15_gram33_run0_eq

def box5125_15_gram33 : Tree 12 := .close 3 0x7163617276b9
private theorem box5125_15_gram33_checked : box5125_15_gram33.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box5125_15_gram33_run (by decide +kernel)

def box5125_15_gram29 : Tree 12 := .split 12 0x7143437161737143437191747163a6b976b974b9b7a9b4a9 6 9 (-52354182665582) box5125_15_gram30 box5125_15_gram33
private theorem box5125_15_gram29_checked : box5125_15_gram29.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box5125_15_gram29_run box5125_15_gram29_left_eq box5125_15_gram29_right_eq box5125_15_gram30_checked box5125_15_gram33_checked

def box5125_15_gram21 : Tree 12 := .split 1 0x7143 10 11 (61894015069963) box5125_15_gram22 box5125_15_gram29
private theorem box5125_15_gram21_checked : box5125_15_gram21.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box5125_15_gram21_run box5125_15_gram21_left_eq box5125_15_gram21_right_eq box5125_15_gram22_checked box5125_15_gram29_checked

def box5125_15_gram9 : Tree 12 := .split 2 0xb7a5b5a9 6 9 (-74831993377562) box5125_15_gram10 box5125_15_gram21
private theorem box5125_15_gram9_checked : box5125_15_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box5125_15_gram9_run box5125_15_gram9_left_eq box5125_15_gram9_right_eq box5125_15_gram10_checked box5125_15_gram21_checked

private def box5125_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram8_right.bind (run row5125Orientation.signs 8 0x1043437240723241403143214270213040723241429574a954a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_15_gram34_run0 : Option (Grid 12) := box5125_15_gram34_run0Rows.map Grid.ofRows
private theorem box5125_15_gram34_run0_eq : (box5125_15_gram8_right.bind (run row5125Orientation.signs 8 0x1043437240723241403143214270213040723241429574a954a9a4b854b7ba75b7a9b4a9)) = box5125_15_gram34_run0 := by decide +kernel

private def box5125_15_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram34_run0.bind (run row5125Orientation.signs 8 0x1043437240723241403143214270213040723241))).map Grid.toRows)
private def box5125_15_gram34_run8 : Option (Grid 12) := box5125_15_gram34_run8Rows.map Grid.ofRows
private theorem box5125_15_gram34_run8_eq : (box5125_15_gram34_run0.bind (run row5125Orientation.signs 8 0x1043437240723241403143214270213040723241)) = box5125_15_gram34_run8 := by decide +kernel

private def box5125_15_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_15_gram34_run8.bind (run row5125Orientation.signs 2 0x10434372))).map Grid.toRows)
private def box5125_15_gram34_run16 : Option (Grid 12) := box5125_15_gram34_run16Rows.map Grid.ofRows
private theorem box5125_15_gram34_run16_eq : (box5125_15_gram34_run8.bind (run row5125Orientation.signs 2 0x10434372)) = box5125_15_gram34_run16 := by decide +kernel

private theorem box5125_15_gram34_run : box5125_15_gram8_right.bind (run row5125Orientation.signs 18 0x1043437240723241403143214270213040723241429574a954a9a4b854b7ba75b7a9b4a9) = box5125_15_gram34_run16 :=
  run_from_eq row5125Orientation.signs 8 10 0x1043437240723241403143214270213040723241429574a954a9a4b854b7ba75b7a9b4a9 box5125_15_gram34_run0_eq (run_from_eq row5125Orientation.signs 8 2 0x1043437240723241403143214270213040723241 box5125_15_gram34_run8_eq (box5125_15_gram34_run16_eq))

def box5125_15_gram34 : Tree 12 := .close 18 0x1043437240723241403143214270213040723241429574a954a9a4b854b7ba75b7a9b4a9
private theorem box5125_15_gram34_checked : box5125_15_gram34.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_15_gram34_run (by decide +kernel)

def box5125_15_gram8 : Tree 12 := .split 19 0x2130421032106032326121303210326121303210326121303210326121303210326121303210 10 11 (93911658186324) box5125_15_gram9 box5125_15_gram34
private theorem box5125_15_gram8_checked : box5125_15_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_15_gram8_run box5125_15_gram8_left_eq box5125_15_gram8_right_eq box5125_15_gram9_checked box5125_15_gram34_checked

def box5125_15_gram0 : Tree 12 := .split 11 0x3261403121303210437132612130b365a17351637143 6 9 (-119787614801521) box5125_15_gram1 box5125_15_gram8
private theorem box5125_15_gram0_checked : box5125_15_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_15_start = true :=
  Tree.checkToFrom_split_eq box5125_15_gram0_run box5125_15_gram0_left_eq box5125_15_gram0_right_eq box5125_15_gram1_checked box5125_15_gram8_checked

def box5125_15 : CoherenceTree 12 := .box box5125_15_gram0

theorem box5125_15_checked : box5125_15.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box5125_15_gram0)
    box5125_15_start_eq box5125_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
