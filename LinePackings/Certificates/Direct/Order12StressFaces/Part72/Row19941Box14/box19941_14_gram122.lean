module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

/-! # Gram checks for row 19941 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_14_gram122_run : box19941_14_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram2_right

private def box19941_14_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram2_right 0 0 4 11 (160205639698576) false).map Grid.toRows)
private def box19941_14_gram122_left : Option (Grid 12) := box19941_14_gram122_leftRows.map Grid.ofRows
private theorem box19941_14_gram122_left_eq : splitChild? row19941Orientation.signs box19941_14_gram2_right 0 0 4 11 (160205639698576) false = box19941_14_gram122_left := by decide +kernel

private def box19941_14_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram2_right 0 0 4 11 (160205639698576) true).map Grid.toRows)
private def box19941_14_gram122_right : Option (Grid 12) := box19941_14_gram122_rightRows.map Grid.ofRows
private theorem box19941_14_gram122_right_eq : splitChild? row19941Orientation.signs box19941_14_gram2_right 0 0 4 11 (160205639698576) true = box19941_14_gram122_right := by decide +kernel

private theorem box19941_14_gram123_run : box19941_14_gram122_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram122_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram122_left

private def box19941_14_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram122_left 0 0 1 11 (67499614214712) false).map Grid.toRows)
private def box19941_14_gram123_left : Option (Grid 12) := box19941_14_gram123_leftRows.map Grid.ofRows
private theorem box19941_14_gram123_left_eq : splitChild? row19941Orientation.signs box19941_14_gram122_left 0 0 1 11 (67499614214712) false = box19941_14_gram123_left := by decide +kernel

private def box19941_14_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram122_left 0 0 1 11 (67499614214712) true).map Grid.toRows)
private def box19941_14_gram123_right : Option (Grid 12) := box19941_14_gram123_rightRows.map Grid.ofRows
private theorem box19941_14_gram123_right_eq : splitChild? row19941Orientation.signs box19941_14_gram122_left 0 0 1 11 (67499614214712) true = box19941_14_gram123_right := by decide +kernel

private def box19941_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram123_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731))).map Grid.toRows)
private def box19941_14_gram124_run0 : Option (Grid 12) := box19941_14_gram124_run0Rows.map Grid.ofRows
private theorem box19941_14_gram124_run0_eq : (box19941_14_gram123_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731)) = box19941_14_gram124_run0 := by decide +kernel

private theorem box19941_14_gram124_run : box19941_14_gram123_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731) = box19941_14_gram124_run0 :=
  box19941_14_gram124_run0_eq

private def box19941_14_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram124_run0 0 0 3 11 (-160205639698577) false).map Grid.toRows)
private def box19941_14_gram124_left : Option (Grid 12) := box19941_14_gram124_leftRows.map Grid.ofRows
private theorem box19941_14_gram124_left_eq : splitChild? row19941Orientation.signs box19941_14_gram124_run0 0 0 3 11 (-160205639698577) false = box19941_14_gram124_left := by decide +kernel

private def box19941_14_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram124_run0 0 0 3 11 (-160205639698577) true).map Grid.toRows)
private def box19941_14_gram124_right : Option (Grid 12) := box19941_14_gram124_rightRows.map Grid.ofRows
private theorem box19941_14_gram124_right_eq : splitChild? row19941Orientation.signs box19941_14_gram124_run0 0 0 3 11 (-160205639698577) true = box19941_14_gram124_right := by decide +kernel

private def box19941_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram124_left.bind (run row19941Orientation.signs 2 0xb1a7b731))).map Grid.toRows)
private def box19941_14_gram125_run0 : Option (Grid 12) := box19941_14_gram125_run0Rows.map Grid.ofRows
private theorem box19941_14_gram125_run0_eq : (box19941_14_gram124_left.bind (run row19941Orientation.signs 2 0xb1a7b731)) = box19941_14_gram125_run0 := by decide +kernel

private theorem box19941_14_gram125_run : box19941_14_gram124_left.bind (run row19941Orientation.signs 2 0xb1a7b731) = box19941_14_gram125_run0 :=
  box19941_14_gram125_run0_eq

def box19941_14_gram125 : Tree 12 := .close 2 0xb1a7b731
private theorem box19941_14_gram125_checked : box19941_14_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram124_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram125_run (by decide +kernel)

private theorem box19941_14_gram126_run : box19941_14_gram124_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram124_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram124_right

private def box19941_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram124_right 0 0 1 11 (44323107843746) false).map Grid.toRows)
private def box19941_14_gram126_left : Option (Grid 12) := box19941_14_gram126_leftRows.map Grid.ofRows
private theorem box19941_14_gram126_left_eq : splitChild? row19941Orientation.signs box19941_14_gram124_right 0 0 1 11 (44323107843746) false = box19941_14_gram126_left := by decide +kernel

private def box19941_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram124_right 0 0 1 11 (44323107843746) true).map Grid.toRows)
private def box19941_14_gram126_right : Option (Grid 12) := box19941_14_gram126_rightRows.map Grid.ofRows
private theorem box19941_14_gram126_right_eq : splitChild? row19941Orientation.signs box19941_14_gram124_right 0 0 1 11 (44323107843746) true = box19941_14_gram126_right := by decide +kernel

private def box19941_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram126_left.bind (run row19941Orientation.signs 32 0x7153536265325371324043b774b542b575b4b7a442536571547154b743b774b5b47575b471b4b7a474b5b47575b4b7a474b5b47575b475ba74b1b7a174baa1b4a5b154b1b731))).map Grid.toRows)
private def box19941_14_gram127_run0 : Option (Grid 12) := box19941_14_gram127_run0Rows.map Grid.ofRows
private theorem box19941_14_gram127_run0_eq : (box19941_14_gram126_left.bind (run row19941Orientation.signs 32 0x7153536265325371324043b774b542b575b4b7a442536571547154b743b774b5b47575b471b4b7a474b5b47575b4b7a474b5b47575b475ba74b1b7a174baa1b4a5b154b1b731)) = box19941_14_gram127_run0 := by decide +kernel

private def box19941_14_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram127_run0.bind (run row19941Orientation.signs 3 0x715353626532))).map Grid.toRows)
private def box19941_14_gram127_run32 : Option (Grid 12) := box19941_14_gram127_run32Rows.map Grid.ofRows
private theorem box19941_14_gram127_run32_eq : (box19941_14_gram127_run0.bind (run row19941Orientation.signs 3 0x715353626532)) = box19941_14_gram127_run32 := by decide +kernel

private theorem box19941_14_gram127_run : box19941_14_gram126_left.bind (run row19941Orientation.signs 35 0x7153536265325371324043b774b542b575b4b7a442536571547154b743b774b5b47575b471b4b7a474b5b47575b4b7a474b5b47575b475ba74b1b7a174baa1b4a5b154b1b731) = box19941_14_gram127_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x7153536265325371324043b774b542b575b4b7a442536571547154b743b774b5b47575b471b4b7a474b5b47575b4b7a474b5b47575b475ba74b1b7a174baa1b4a5b154b1b731 box19941_14_gram127_run0_eq (box19941_14_gram127_run32_eq)

def box19941_14_gram127 : Tree 12 := .close 35 0x7153536265325371324043b774b542b575b4b7a442536571547154b743b774b5b47575b471b4b7a474b5b47575b4b7a474b5b47575b475ba74b1b7a174baa1b4a5b154b1b731
private theorem box19941_14_gram127_checked : box19941_14_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram126_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram127_run (by decide +kernel)

private def box19941_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram126_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_14_gram128_run0 : Option (Grid 12) := box19941_14_gram128_run0Rows.map Grid.ofRows
private theorem box19941_14_gram128_run0_eq : (box19941_14_gram126_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71baa1b4b7a474b1b731)) = box19941_14_gram128_run0 := by decide +kernel

private theorem box19941_14_gram128_run : box19941_14_gram126_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71baa1b4b7a474b1b731) = box19941_14_gram128_run0 :=
  box19941_14_gram128_run0_eq

def box19941_14_gram128 : Tree 12 := .close 8 0xba71b74174ba71baa1b4b7a474b1b731
private theorem box19941_14_gram128_checked : box19941_14_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram126_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram128_run (by decide +kernel)

def box19941_14_gram126 : Tree 12 := .split 0 0x0 1 11 (44323107843746) box19941_14_gram127 box19941_14_gram128
private theorem box19941_14_gram126_checked : box19941_14_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram124_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram126_run box19941_14_gram126_left_eq box19941_14_gram126_right_eq box19941_14_gram127_checked box19941_14_gram128_checked

def box19941_14_gram124 : Tree 12 := .split 3 0x74baa1b4b731 3 11 (-160205639698577) box19941_14_gram125 box19941_14_gram126
private theorem box19941_14_gram124_checked : box19941_14_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram123_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram124_run box19941_14_gram124_left_eq box19941_14_gram124_right_eq box19941_14_gram125_checked box19941_14_gram126_checked

private def box19941_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram123_right.bind (run row19941Orientation.signs 15 0x41baa1b7b1a7a1b471b4b7a4b471b74174bab174b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_14_gram129_run0 : Option (Grid 12) := box19941_14_gram129_run0Rows.map Grid.ofRows
private theorem box19941_14_gram129_run0_eq : (box19941_14_gram123_right.bind (run row19941Orientation.signs 15 0x41baa1b7b1a7a1b471b4b7a4b471b74174bab174b74174ba71baa1b4b731)) = box19941_14_gram129_run0 := by decide +kernel

private theorem box19941_14_gram129_run : box19941_14_gram123_right.bind (run row19941Orientation.signs 15 0x41baa1b7b1a7a1b471b4b7a4b471b74174bab174b74174ba71baa1b4b731) = box19941_14_gram129_run0 :=
  box19941_14_gram129_run0_eq

def box19941_14_gram129 : Tree 12 := .close 15 0x41baa1b7b1a7a1b471b4b7a4b471b74174bab174b74174ba71baa1b4b731
private theorem box19941_14_gram129_checked : box19941_14_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram123_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram129_run (by decide +kernel)

def box19941_14_gram123 : Tree 12 := .split 0 0x0 1 11 (67499614214712) box19941_14_gram124 box19941_14_gram129
private theorem box19941_14_gram123_checked : box19941_14_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram122_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram123_run box19941_14_gram123_left_eq box19941_14_gram123_right_eq box19941_14_gram124_checked box19941_14_gram129_checked

private def box19941_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram122_right.bind (run row19941Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box19941_14_gram130_run0 : Option (Grid 12) := box19941_14_gram130_run0Rows.map Grid.ofRows
private theorem box19941_14_gram130_run0_eq : (box19941_14_gram122_right.bind (run row19941Orientation.signs 1 0xb1a4)) = box19941_14_gram130_run0 := by decide +kernel

private theorem box19941_14_gram130_run : box19941_14_gram122_right.bind (run row19941Orientation.signs 1 0xb1a4) = box19941_14_gram130_run0 :=
  box19941_14_gram130_run0_eq

private def box19941_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram130_run0 0 0 3 11 (-160205639698577) false).map Grid.toRows)
private def box19941_14_gram130_left : Option (Grid 12) := box19941_14_gram130_leftRows.map Grid.ofRows
private theorem box19941_14_gram130_left_eq : splitChild? row19941Orientation.signs box19941_14_gram130_run0 0 0 3 11 (-160205639698577) false = box19941_14_gram130_left := by decide +kernel

private def box19941_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram130_run0 0 0 3 11 (-160205639698577) true).map Grid.toRows)
private def box19941_14_gram130_right : Option (Grid 12) := box19941_14_gram130_rightRows.map Grid.ofRows
private theorem box19941_14_gram130_right_eq : splitChild? row19941Orientation.signs box19941_14_gram130_run0 0 0 3 11 (-160205639698577) true = box19941_14_gram130_right := by decide +kernel

private def box19941_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram130_left.bind (run row19941Orientation.signs 10 0x205454b34372427172514251754174ba54b3b731))).map Grid.toRows)
private def box19941_14_gram131_run0 : Option (Grid 12) := box19941_14_gram131_run0Rows.map Grid.ofRows
private theorem box19941_14_gram131_run0_eq : (box19941_14_gram130_left.bind (run row19941Orientation.signs 10 0x205454b34372427172514251754174ba54b3b731)) = box19941_14_gram131_run0 := by decide +kernel

private theorem box19941_14_gram131_run : box19941_14_gram130_left.bind (run row19941Orientation.signs 10 0x205454b34372427172514251754174ba54b3b731) = box19941_14_gram131_run0 :=
  box19941_14_gram131_run0_eq

def box19941_14_gram131 : Tree 12 := .close 10 0x205454b34372427172514251754174ba54b3b731
private theorem box19941_14_gram131_checked : box19941_14_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram130_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram131_run (by decide +kernel)

private theorem box19941_14_gram132_run : box19941_14_gram130_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram130_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram130_right

private def box19941_14_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram130_right 0 0 1 11 (70921881100471) false).map Grid.toRows)
private def box19941_14_gram132_left : Option (Grid 12) := box19941_14_gram132_leftRows.map Grid.ofRows
private theorem box19941_14_gram132_left_eq : splitChild? row19941Orientation.signs box19941_14_gram130_right 0 0 1 11 (70921881100471) false = box19941_14_gram132_left := by decide +kernel

private def box19941_14_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram130_right 0 0 1 11 (70921881100471) true).map Grid.toRows)
private def box19941_14_gram132_right : Option (Grid 12) := box19941_14_gram132_rightRows.map Grid.ofRows
private theorem box19941_14_gram132_right_eq : splitChild? row19941Orientation.signs box19941_14_gram130_right 0 0 1 11 (70921881100471) true = box19941_14_gram132_right := by decide +kernel

private def box19941_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram132_left.bind (run row19941Orientation.signs 2 0x54b1b731))).map Grid.toRows)
private def box19941_14_gram133_run0 : Option (Grid 12) := box19941_14_gram133_run0Rows.map Grid.ofRows
private theorem box19941_14_gram133_run0_eq : (box19941_14_gram132_left.bind (run row19941Orientation.signs 2 0x54b1b731)) = box19941_14_gram133_run0 := by decide +kernel

private theorem box19941_14_gram133_run : box19941_14_gram132_left.bind (run row19941Orientation.signs 2 0x54b1b731) = box19941_14_gram133_run0 :=
  box19941_14_gram133_run0_eq

private def box19941_14_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram133_run0 0 0 4 11 (183382146069542) false).map Grid.toRows)
private def box19941_14_gram133_left : Option (Grid 12) := box19941_14_gram133_leftRows.map Grid.ofRows
private theorem box19941_14_gram133_left_eq : splitChild? row19941Orientation.signs box19941_14_gram133_run0 0 0 4 11 (183382146069542) false = box19941_14_gram133_left := by decide +kernel

private def box19941_14_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram133_run0 0 0 4 11 (183382146069542) true).map Grid.toRows)
private def box19941_14_gram133_right : Option (Grid 12) := box19941_14_gram133_rightRows.map Grid.ofRows
private theorem box19941_14_gram133_right_eq : splitChild? row19941Orientation.signs box19941_14_gram133_run0 0 0 4 11 (183382146069542) true = box19941_14_gram133_right := by decide +kernel

private def box19941_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram133_left.bind (run row19941Orientation.signs 7 0xb75475b374b1b7a1754174baa1b4))).map Grid.toRows)
private def box19941_14_gram134_run0 : Option (Grid 12) := box19941_14_gram134_run0Rows.map Grid.ofRows
private theorem box19941_14_gram134_run0_eq : (box19941_14_gram133_left.bind (run row19941Orientation.signs 7 0xb75475b374b1b7a1754174baa1b4)) = box19941_14_gram134_run0 := by decide +kernel

private theorem box19941_14_gram134_run : box19941_14_gram133_left.bind (run row19941Orientation.signs 7 0xb75475b374b1b7a1754174baa1b4) = box19941_14_gram134_run0 :=
  box19941_14_gram134_run0_eq

def box19941_14_gram134 : Tree 12 := .close 7 0xb75475b374b1b7a1754174baa1b4
private theorem box19941_14_gram134_checked : box19941_14_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram133_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram134_run (by decide +kernel)

private def box19941_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram133_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_14_gram135_run0 : Option (Grid 12) := box19941_14_gram135_run0Rows.map Grid.ofRows
private theorem box19941_14_gram135_run0_eq : (box19941_14_gram133_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_14_gram135_run0 := by decide +kernel

private theorem box19941_14_gram135_run : box19941_14_gram133_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_14_gram135_run0 :=
  box19941_14_gram135_run0_eq

def box19941_14_gram135 : Tree 12 := .close 1 0xb084
private theorem box19941_14_gram135_checked : box19941_14_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram133_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram135_run (by decide +kernel)

def box19941_14_gram133 : Tree 12 := .split 2 0x54b1b731 4 11 (183382146069542) box19941_14_gram134 box19941_14_gram135
private theorem box19941_14_gram133_checked : box19941_14_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram132_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram133_run box19941_14_gram133_left_eq box19941_14_gram133_right_eq box19941_14_gram134_checked box19941_14_gram135_checked

private def box19941_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram132_right.bind (run row19941Orientation.signs 11 0x71baa1b7b7a4b783874184b074baa1b481b3b051b731))).map Grid.toRows)
private def box19941_14_gram136_run0 : Option (Grid 12) := box19941_14_gram136_run0Rows.map Grid.ofRows
private theorem box19941_14_gram136_run0_eq : (box19941_14_gram132_right.bind (run row19941Orientation.signs 11 0x71baa1b7b7a4b783874184b074baa1b481b3b051b731)) = box19941_14_gram136_run0 := by decide +kernel

private theorem box19941_14_gram136_run : box19941_14_gram132_right.bind (run row19941Orientation.signs 11 0x71baa1b7b7a4b783874184b074baa1b481b3b051b731) = box19941_14_gram136_run0 :=
  box19941_14_gram136_run0_eq

def box19941_14_gram136 : Tree 12 := .close 11 0x71baa1b7b7a4b783874184b074baa1b481b3b051b731
private theorem box19941_14_gram136_checked : box19941_14_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram132_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram136_run (by decide +kernel)

def box19941_14_gram132 : Tree 12 := .split 0 0x0 1 11 (70921881100471) box19941_14_gram133 box19941_14_gram136
private theorem box19941_14_gram132_checked : box19941_14_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram130_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram132_run box19941_14_gram132_left_eq box19941_14_gram132_right_eq box19941_14_gram133_checked box19941_14_gram136_checked

def box19941_14_gram130 : Tree 12 := .split 1 0xb1a4 3 11 (-160205639698577) box19941_14_gram131 box19941_14_gram132
private theorem box19941_14_gram130_checked : box19941_14_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram122_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram130_run box19941_14_gram130_left_eq box19941_14_gram130_right_eq box19941_14_gram131_checked box19941_14_gram132_checked

def box19941_14_gram122 : Tree 12 := .split 0 0x0 4 11 (160205639698576) box19941_14_gram123 box19941_14_gram130
theorem box19941_14_gram122_checked : box19941_14_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram122_run box19941_14_gram122_left_eq box19941_14_gram122_right_eq box19941_14_gram123_checked box19941_14_gram130_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
