module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

/-! # Gram checks for row 19941 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_16_gram229_run : box19941_16_gram157_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram157_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram157_right

private def box19941_16_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram157_right 0 0 1 11 (68405297885429) false).map Grid.toRows)
private def box19941_16_gram229_left : Option (Grid 12) := box19941_16_gram229_leftRows.map Grid.ofRows
private theorem box19941_16_gram229_left_eq : splitChild? row19941Orientation.signs box19941_16_gram157_right 0 0 1 11 (68405297885429) false = box19941_16_gram229_left := by decide +kernel

private def box19941_16_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram157_right 0 0 1 11 (68405297885429) true).map Grid.toRows)
private def box19941_16_gram229_right : Option (Grid 12) := box19941_16_gram229_rightRows.map Grid.ofRows
private theorem box19941_16_gram229_right_eq : splitChild? row19941Orientation.signs box19941_16_gram157_right 0 0 1 11 (68405297885429) true = box19941_16_gram229_right := by decide +kernel

private theorem box19941_16_gram230_run : box19941_16_gram229_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram229_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram229_left

private def box19941_16_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram229_left 0 0 3 11 (-68405297885430) false).map Grid.toRows)
private def box19941_16_gram230_left : Option (Grid 12) := box19941_16_gram230_leftRows.map Grid.ofRows
private theorem box19941_16_gram230_left_eq : splitChild? row19941Orientation.signs box19941_16_gram229_left 0 0 3 11 (-68405297885430) false = box19941_16_gram230_left := by decide +kernel

private def box19941_16_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram229_left 0 0 3 11 (-68405297885430) true).map Grid.toRows)
private def box19941_16_gram230_right : Option (Grid 12) := box19941_16_gram230_rightRows.map Grid.ofRows
private theorem box19941_16_gram230_right_eq : splitChild? row19941Orientation.signs box19941_16_gram229_left 0 0 3 11 (-68405297885430) true = box19941_16_gram230_right := by decide +kernel

private theorem box19941_16_gram231_run : box19941_16_gram230_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram230_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram230_left

private def box19941_16_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram230_left 0 0 4 11 (160753824860104) false).map Grid.toRows)
private def box19941_16_gram231_left : Option (Grid 12) := box19941_16_gram231_leftRows.map Grid.ofRows
private theorem box19941_16_gram231_left_eq : splitChild? row19941Orientation.signs box19941_16_gram230_left 0 0 4 11 (160753824860104) false = box19941_16_gram231_left := by decide +kernel

private def box19941_16_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram230_left 0 0 4 11 (160753824860104) true).map Grid.toRows)
private def box19941_16_gram231_right : Option (Grid 12) := box19941_16_gram231_rightRows.map Grid.ofRows
private theorem box19941_16_gram231_right_eq : splitChild? row19941Orientation.signs box19941_16_gram230_left 0 0 4 11 (160753824860104) true = box19941_16_gram231_right := by decide +kernel

private theorem box19941_16_gram232_run : box19941_16_gram231_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram231_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram231_left

private def box19941_16_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram231_left 0 0 1 11 (45318166141760) false).map Grid.toRows)
private def box19941_16_gram232_left : Option (Grid 12) := box19941_16_gram232_leftRows.map Grid.ofRows
private theorem box19941_16_gram232_left_eq : splitChild? row19941Orientation.signs box19941_16_gram231_left 0 0 1 11 (45318166141760) false = box19941_16_gram232_left := by decide +kernel

private def box19941_16_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram231_left 0 0 1 11 (45318166141760) true).map Grid.toRows)
private def box19941_16_gram232_right : Option (Grid 12) := box19941_16_gram232_rightRows.map Grid.ofRows
private theorem box19941_16_gram232_right_eq : splitChild? row19941Orientation.signs box19941_16_gram231_left 0 0 1 11 (45318166141760) true = box19941_16_gram232_right := by decide +kernel

private def box19941_16_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram232_left.bind (run row19941Orientation.signs 18 0xb041b431403143b554b3b31053104310b052504143b0b310b210b05254b140b1b231b031))).map Grid.toRows)
private def box19941_16_gram233_run0 : Option (Grid 12) := box19941_16_gram233_run0Rows.map Grid.ofRows
private theorem box19941_16_gram233_run0_eq : (box19941_16_gram232_left.bind (run row19941Orientation.signs 18 0xb041b431403143b554b3b31053104310b052504143b0b310b210b05254b140b1b231b031)) = box19941_16_gram233_run0 := by decide +kernel

private theorem box19941_16_gram233_run : box19941_16_gram232_left.bind (run row19941Orientation.signs 18 0xb041b431403143b554b3b31053104310b052504143b0b310b210b05254b140b1b231b031) = box19941_16_gram233_run0 :=
  box19941_16_gram233_run0_eq

def box19941_16_gram233 : Tree 12 := .close 18 0xb041b431403143b554b3b31053104310b052504143b0b310b210b05254b140b1b231b031
private theorem box19941_16_gram233_checked : box19941_16_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram232_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram233_run (by decide +kernel)

private def box19941_16_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram232_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_16_gram234_run0 : Option (Grid 12) := box19941_16_gram234_run0Rows.map Grid.ofRows
private theorem box19941_16_gram234_run0_eq : (box19941_16_gram232_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_16_gram234_run0 := by decide +kernel

private theorem box19941_16_gram234_run : box19941_16_gram232_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_16_gram234_run0 :=
  box19941_16_gram234_run0_eq

private def box19941_16_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram234_run0 0 0 3 11 (-91492429629099) false).map Grid.toRows)
private def box19941_16_gram234_left : Option (Grid 12) := box19941_16_gram234_leftRows.map Grid.ofRows
private theorem box19941_16_gram234_left_eq : splitChild? row19941Orientation.signs box19941_16_gram234_run0 0 0 3 11 (-91492429629099) false = box19941_16_gram234_left := by decide +kernel

private def box19941_16_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram234_run0 0 0 3 11 (-91492429629099) true).map Grid.toRows)
private def box19941_16_gram234_right : Option (Grid 12) := box19941_16_gram234_rightRows.map Grid.ofRows
private theorem box19941_16_gram234_right_eq : splitChild? row19941Orientation.signs box19941_16_gram234_run0 0 0 3 11 (-91492429629099) true = box19941_16_gram234_right := by decide +kernel

private def box19941_16_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram234_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_16_gram235_run0 : Option (Grid 12) := box19941_16_gram235_run0Rows.map Grid.ofRows
private theorem box19941_16_gram235_run0_eq : (box19941_16_gram234_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_16_gram235_run0 := by decide +kernel

private theorem box19941_16_gram235_run : box19941_16_gram234_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_16_gram235_run0 :=
  box19941_16_gram235_run0_eq

private def box19941_16_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram235_run0 0 0 4 11 (137666693116435) false).map Grid.toRows)
private def box19941_16_gram235_left : Option (Grid 12) := box19941_16_gram235_leftRows.map Grid.ofRows
private theorem box19941_16_gram235_left_eq : splitChild? row19941Orientation.signs box19941_16_gram235_run0 0 0 4 11 (137666693116435) false = box19941_16_gram235_left := by decide +kernel

private def box19941_16_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram235_run0 0 0 4 11 (137666693116435) true).map Grid.toRows)
private def box19941_16_gram235_right : Option (Grid 12) := box19941_16_gram235_rightRows.map Grid.ofRows
private theorem box19941_16_gram235_right_eq : splitChild? row19941Orientation.signs box19941_16_gram235_run0 0 0 4 11 (137666693116435) true = box19941_16_gram235_right := by decide +kernel

private def box19941_16_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram235_left.bind (run row19941Orientation.signs 7 0xb07474b370b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_16_gram236_run0 : Option (Grid 12) := box19941_16_gram236_run0Rows.map Grid.ofRows
private theorem box19941_16_gram236_run0_eq : (box19941_16_gram235_left.bind (run row19941Orientation.signs 7 0xb07474b370b3b07370b1b7a1a1b4)) = box19941_16_gram236_run0 := by decide +kernel

private theorem box19941_16_gram236_run : box19941_16_gram235_left.bind (run row19941Orientation.signs 7 0xb07474b370b3b07370b1b7a1a1b4) = box19941_16_gram236_run0 :=
  box19941_16_gram236_run0_eq

def box19941_16_gram236 : Tree 12 := .close 7 0xb07474b370b3b07370b1b7a1a1b4
private theorem box19941_16_gram236_checked : box19941_16_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram235_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram236_run (by decide +kernel)

private def box19941_16_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram235_right.bind (run row19941Orientation.signs 7 0x807487b370b3b7a174baa1b484b0))).map Grid.toRows)
private def box19941_16_gram237_run0 : Option (Grid 12) := box19941_16_gram237_run0Rows.map Grid.ofRows
private theorem box19941_16_gram237_run0_eq : (box19941_16_gram235_right.bind (run row19941Orientation.signs 7 0x807487b370b3b7a174baa1b484b0)) = box19941_16_gram237_run0 := by decide +kernel

private theorem box19941_16_gram237_run : box19941_16_gram235_right.bind (run row19941Orientation.signs 7 0x807487b370b3b7a174baa1b484b0) = box19941_16_gram237_run0 :=
  box19941_16_gram237_run0_eq

def box19941_16_gram237 : Tree 12 := .close 7 0x807487b370b3b7a174baa1b484b0
private theorem box19941_16_gram237_checked : box19941_16_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram235_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram237_run (by decide +kernel)

def box19941_16_gram235 : Tree 12 := .split 1 0xb731 4 11 (137666693116435) box19941_16_gram236 box19941_16_gram237
private theorem box19941_16_gram235_checked : box19941_16_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram234_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram235_run box19941_16_gram235_left_eq box19941_16_gram235_right_eq box19941_16_gram236_checked box19941_16_gram237_checked

private def box19941_16_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram234_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_16_gram238_run0 : Option (Grid 12) := box19941_16_gram238_run0Rows.map Grid.ofRows
private theorem box19941_16_gram238_run0_eq : (box19941_16_gram234_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_16_gram238_run0 := by decide +kernel

private theorem box19941_16_gram238_run : box19941_16_gram234_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_16_gram238_run0 :=
  box19941_16_gram238_run0_eq

def box19941_16_gram238 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_16_gram238_checked : box19941_16_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram234_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram238_run (by decide +kernel)

def box19941_16_gram234 : Tree 12 := .split 1 0xb051 3 11 (-91492429629099) box19941_16_gram235 box19941_16_gram238
private theorem box19941_16_gram234_checked : box19941_16_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram232_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram234_run box19941_16_gram234_left_eq box19941_16_gram234_right_eq box19941_16_gram235_checked box19941_16_gram238_checked

def box19941_16_gram232 : Tree 12 := .split 0 0x0 1 11 (45318166141760) box19941_16_gram233 box19941_16_gram234
private theorem box19941_16_gram232_checked : box19941_16_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram231_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram232_run box19941_16_gram232_left_eq box19941_16_gram232_right_eq box19941_16_gram233_checked box19941_16_gram234_checked

private def box19941_16_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram231_right.bind (run row19941Orientation.signs 2 0xb1a454b1))).map Grid.toRows)
private def box19941_16_gram239_run0 : Option (Grid 12) := box19941_16_gram239_run0Rows.map Grid.ofRows
private theorem box19941_16_gram239_run0_eq : (box19941_16_gram231_right.bind (run row19941Orientation.signs 2 0xb1a454b1)) = box19941_16_gram239_run0 := by decide +kernel

private theorem box19941_16_gram239_run : box19941_16_gram231_right.bind (run row19941Orientation.signs 2 0xb1a454b1) = box19941_16_gram239_run0 :=
  box19941_16_gram239_run0_eq

private def box19941_16_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram239_run0 0 0 4 11 (183840956603773) false).map Grid.toRows)
private def box19941_16_gram239_left : Option (Grid 12) := box19941_16_gram239_leftRows.map Grid.ofRows
private theorem box19941_16_gram239_left_eq : splitChild? row19941Orientation.signs box19941_16_gram239_run0 0 0 4 11 (183840956603773) false = box19941_16_gram239_left := by decide +kernel

private def box19941_16_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram239_run0 0 0 4 11 (183840956603773) true).map Grid.toRows)
private def box19941_16_gram239_right : Option (Grid 12) := box19941_16_gram239_rightRows.map Grid.ofRows
private theorem box19941_16_gram239_right_eq : splitChild? row19941Orientation.signs box19941_16_gram239_run0 0 0 4 11 (183840956603773) true = box19941_16_gram239_right := by decide +kernel

private def box19941_16_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram239_left.bind (run row19941Orientation.signs 13 0xb47575b4b7a454b174b5b17575b4745175ba74bab7a1a5b4a1b4))).map Grid.toRows)
private def box19941_16_gram240_run0 : Option (Grid 12) := box19941_16_gram240_run0Rows.map Grid.ofRows
private theorem box19941_16_gram240_run0_eq : (box19941_16_gram239_left.bind (run row19941Orientation.signs 13 0xb47575b4b7a454b174b5b17575b4745175ba74bab7a1a5b4a1b4)) = box19941_16_gram240_run0 := by decide +kernel

private theorem box19941_16_gram240_run : box19941_16_gram239_left.bind (run row19941Orientation.signs 13 0xb47575b4b7a454b174b5b17575b4745175ba74bab7a1a5b4a1b4) = box19941_16_gram240_run0 :=
  box19941_16_gram240_run0_eq

def box19941_16_gram240 : Tree 12 := .close 13 0xb47575b4b7a454b174b5b17575b4745175ba74bab7a1a5b4a1b4
private theorem box19941_16_gram240_checked : box19941_16_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram239_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram240_run (by decide +kernel)

private def box19941_16_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram239_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_16_gram241_run0 : Option (Grid 12) := box19941_16_gram241_run0Rows.map Grid.ofRows
private theorem box19941_16_gram241_run0_eq : (box19941_16_gram239_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_16_gram241_run0 := by decide +kernel

private theorem box19941_16_gram241_run : box19941_16_gram239_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_16_gram241_run0 :=
  box19941_16_gram241_run0_eq

def box19941_16_gram241 : Tree 12 := .close 1 0xb084
private theorem box19941_16_gram241_checked : box19941_16_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram239_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram241_run (by decide +kernel)

def box19941_16_gram239 : Tree 12 := .split 2 0xb1a454b1 4 11 (183840956603773) box19941_16_gram240 box19941_16_gram241
private theorem box19941_16_gram239_checked : box19941_16_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram231_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram239_run box19941_16_gram239_left_eq box19941_16_gram239_right_eq box19941_16_gram240_checked box19941_16_gram241_checked

def box19941_16_gram231 : Tree 12 := .split 0 0x0 4 11 (160753824860104) box19941_16_gram232 box19941_16_gram239
private theorem box19941_16_gram231_checked : box19941_16_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram230_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram231_run box19941_16_gram231_left_eq box19941_16_gram231_right_eq box19941_16_gram232_checked box19941_16_gram239_checked

private def box19941_16_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram230_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_16_gram242_run0 : Option (Grid 12) := box19941_16_gram242_run0Rows.map Grid.ofRows
private theorem box19941_16_gram242_run0_eq : (box19941_16_gram230_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_16_gram242_run0 := by decide +kernel

private theorem box19941_16_gram242_run : box19941_16_gram230_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_16_gram242_run0 :=
  box19941_16_gram242_run0_eq

def box19941_16_gram242 : Tree 12 := .close 2 0xb352b231
private theorem box19941_16_gram242_checked : box19941_16_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram230_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram242_run (by decide +kernel)

def box19941_16_gram230 : Tree 12 := .split 0 0x0 3 11 (-68405297885430) box19941_16_gram231 box19941_16_gram242
private theorem box19941_16_gram230_checked : box19941_16_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram229_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram230_run box19941_16_gram230_left_eq box19941_16_gram230_right_eq box19941_16_gram231_checked box19941_16_gram242_checked

private theorem box19941_16_gram243_run : box19941_16_gram229_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram229_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram229_right

private def box19941_16_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram229_right 0 0 3 11 (-68405297885430) false).map Grid.toRows)
private def box19941_16_gram243_left : Option (Grid 12) := box19941_16_gram243_leftRows.map Grid.ofRows
private theorem box19941_16_gram243_left_eq : splitChild? row19941Orientation.signs box19941_16_gram229_right 0 0 3 11 (-68405297885430) false = box19941_16_gram243_left := by decide +kernel

private def box19941_16_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram229_right 0 0 3 11 (-68405297885430) true).map Grid.toRows)
private def box19941_16_gram243_right : Option (Grid 12) := box19941_16_gram243_rightRows.map Grid.ofRows
private theorem box19941_16_gram243_right_eq : splitChild? row19941Orientation.signs box19941_16_gram229_right 0 0 3 11 (-68405297885430) true = box19941_16_gram243_right := by decide +kernel

private theorem box19941_16_gram244_run : box19941_16_gram243_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram243_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram243_left

private def box19941_16_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram243_left 0 0 4 11 (160753824860104) false).map Grid.toRows)
private def box19941_16_gram244_left : Option (Grid 12) := box19941_16_gram244_leftRows.map Grid.ofRows
private theorem box19941_16_gram244_left_eq : splitChild? row19941Orientation.signs box19941_16_gram243_left 0 0 4 11 (160753824860104) false = box19941_16_gram244_left := by decide +kernel

private def box19941_16_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram243_left 0 0 4 11 (160753824860104) true).map Grid.toRows)
private def box19941_16_gram244_right : Option (Grid 12) := box19941_16_gram244_rightRows.map Grid.ofRows
private theorem box19941_16_gram244_right_eq : splitChild? row19941Orientation.signs box19941_16_gram243_left 0 0 4 11 (160753824860104) true = box19941_16_gram244_right := by decide +kernel

private theorem box19941_16_gram245_run : box19941_16_gram244_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram244_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram244_left

private def box19941_16_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram244_left 0 0 1 11 (91492429629098) false).map Grid.toRows)
private def box19941_16_gram245_left : Option (Grid 12) := box19941_16_gram245_leftRows.map Grid.ofRows
private theorem box19941_16_gram245_left_eq : splitChild? row19941Orientation.signs box19941_16_gram244_left 0 0 1 11 (91492429629098) false = box19941_16_gram245_left := by decide +kernel

private def box19941_16_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram244_left 0 0 1 11 (91492429629098) true).map Grid.toRows)
private def box19941_16_gram245_right : Option (Grid 12) := box19941_16_gram245_rightRows.map Grid.ofRows
private theorem box19941_16_gram245_right_eq : splitChild? row19941Orientation.signs box19941_16_gram244_left 0 0 1 11 (91492429629098) true = box19941_16_gram245_right := by decide +kernel

private def box19941_16_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram245_left.bind (run row19941Orientation.signs 2 0xa1b4b251))).map Grid.toRows)
private def box19941_16_gram246_run0 : Option (Grid 12) := box19941_16_gram246_run0Rows.map Grid.ofRows
private theorem box19941_16_gram246_run0_eq : (box19941_16_gram245_left.bind (run row19941Orientation.signs 2 0xa1b4b251)) = box19941_16_gram246_run0 := by decide +kernel

private theorem box19941_16_gram246_run : box19941_16_gram245_left.bind (run row19941Orientation.signs 2 0xa1b4b251) = box19941_16_gram246_run0 :=
  box19941_16_gram246_run0_eq

private def box19941_16_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram246_run0 0 0 3 11 (-91492429629099) false).map Grid.toRows)
private def box19941_16_gram246_left : Option (Grid 12) := box19941_16_gram246_leftRows.map Grid.ofRows
private theorem box19941_16_gram246_left_eq : splitChild? row19941Orientation.signs box19941_16_gram246_run0 0 0 3 11 (-91492429629099) false = box19941_16_gram246_left := by decide +kernel

private def box19941_16_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram246_run0 0 0 3 11 (-91492429629099) true).map Grid.toRows)
private def box19941_16_gram246_right : Option (Grid 12) := box19941_16_gram246_rightRows.map Grid.ofRows
private theorem box19941_16_gram246_right_eq : splitChild? row19941Orientation.signs box19941_16_gram246_run0 0 0 3 11 (-91492429629099) true = box19941_16_gram246_right := by decide +kernel

private def box19941_16_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram246_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_16_gram247_run0 : Option (Grid 12) := box19941_16_gram247_run0Rows.map Grid.ofRows
private theorem box19941_16_gram247_run0_eq : (box19941_16_gram246_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731)) = box19941_16_gram247_run0 := by decide +kernel

private theorem box19941_16_gram247_run : box19941_16_gram246_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731) = box19941_16_gram247_run0 :=
  box19941_16_gram247_run0_eq

def box19941_16_gram247 : Tree 12 := .close 6 0xb7a474b1b7a1b74174bab731
private theorem box19941_16_gram247_checked : box19941_16_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram246_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram247_run (by decide +kernel)

private def box19941_16_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram246_right.bind (run row19941Orientation.signs 3 0x21b3b253b231))).map Grid.toRows)
private def box19941_16_gram248_run0 : Option (Grid 12) := box19941_16_gram248_run0Rows.map Grid.ofRows
private theorem box19941_16_gram248_run0_eq : (box19941_16_gram246_right.bind (run row19941Orientation.signs 3 0x21b3b253b231)) = box19941_16_gram248_run0 := by decide +kernel

private theorem box19941_16_gram248_run : box19941_16_gram246_right.bind (run row19941Orientation.signs 3 0x21b3b253b231) = box19941_16_gram248_run0 :=
  box19941_16_gram248_run0_eq

def box19941_16_gram248 : Tree 12 := .close 3 0x21b3b253b231
private theorem box19941_16_gram248_checked : box19941_16_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram246_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram248_run (by decide +kernel)

def box19941_16_gram246 : Tree 12 := .split 2 0xa1b4b251 3 11 (-91492429629099) box19941_16_gram247 box19941_16_gram248
private theorem box19941_16_gram246_checked : box19941_16_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram245_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram246_run box19941_16_gram246_left_eq box19941_16_gram246_right_eq box19941_16_gram247_checked box19941_16_gram248_checked

private def box19941_16_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram245_right.bind (run row19941Orientation.signs 15 0x74b1b471b74174bab4a7b7a4b74174bab7a1b74174bab74174baa1b4b731))).map Grid.toRows)
private def box19941_16_gram249_run0 : Option (Grid 12) := box19941_16_gram249_run0Rows.map Grid.ofRows
private theorem box19941_16_gram249_run0_eq : (box19941_16_gram245_right.bind (run row19941Orientation.signs 15 0x74b1b471b74174bab4a7b7a4b74174bab7a1b74174bab74174baa1b4b731)) = box19941_16_gram249_run0 := by decide +kernel

private theorem box19941_16_gram249_run : box19941_16_gram245_right.bind (run row19941Orientation.signs 15 0x74b1b471b74174bab4a7b7a4b74174bab7a1b74174bab74174baa1b4b731) = box19941_16_gram249_run0 :=
  box19941_16_gram249_run0_eq

def box19941_16_gram249 : Tree 12 := .close 15 0x74b1b471b74174bab4a7b7a4b74174bab7a1b74174bab74174baa1b4b731
private theorem box19941_16_gram249_checked : box19941_16_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram245_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram249_run (by decide +kernel)

def box19941_16_gram245 : Tree 12 := .split 0 0x0 1 11 (91492429629098) box19941_16_gram246 box19941_16_gram249
private theorem box19941_16_gram245_checked : box19941_16_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram244_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram245_run box19941_16_gram245_left_eq box19941_16_gram245_right_eq box19941_16_gram246_checked box19941_16_gram249_checked

private def box19941_16_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram244_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_16_gram250_run0 : Option (Grid 12) := box19941_16_gram250_run0Rows.map Grid.ofRows
private theorem box19941_16_gram250_run0_eq : (box19941_16_gram244_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_16_gram250_run0 := by decide +kernel

private theorem box19941_16_gram250_run : box19941_16_gram244_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_16_gram250_run0 :=
  box19941_16_gram250_run0_eq

private def box19941_16_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram250_run0 0 0 1 11 (91492429629098) false).map Grid.toRows)
private def box19941_16_gram250_left : Option (Grid 12) := box19941_16_gram250_leftRows.map Grid.ofRows
private theorem box19941_16_gram250_left_eq : splitChild? row19941Orientation.signs box19941_16_gram250_run0 0 0 1 11 (91492429629098) false = box19941_16_gram250_left := by decide +kernel

private def box19941_16_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram250_run0 0 0 1 11 (91492429629098) true).map Grid.toRows)
private def box19941_16_gram250_right : Option (Grid 12) := box19941_16_gram250_rightRows.map Grid.ofRows
private theorem box19941_16_gram250_right_eq : splitChild? row19941Orientation.signs box19941_16_gram250_run0 0 0 1 11 (91492429629098) true = box19941_16_gram250_right := by decide +kernel

private def box19941_16_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram250_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_16_gram251_run0 : Option (Grid 12) := box19941_16_gram251_run0Rows.map Grid.ofRows
private theorem box19941_16_gram251_run0_eq : (box19941_16_gram250_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_16_gram251_run0 := by decide +kernel

private theorem box19941_16_gram251_run : box19941_16_gram250_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_16_gram251_run0 :=
  box19941_16_gram251_run0_eq

private def box19941_16_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram251_run0 0 0 4 11 (183840956603773) false).map Grid.toRows)
private def box19941_16_gram251_left : Option (Grid 12) := box19941_16_gram251_leftRows.map Grid.ofRows
private theorem box19941_16_gram251_left_eq : splitChild? row19941Orientation.signs box19941_16_gram251_run0 0 0 4 11 (183840956603773) false = box19941_16_gram251_left := by decide +kernel

private def box19941_16_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram251_run0 0 0 4 11 (183840956603773) true).map Grid.toRows)
private def box19941_16_gram251_right : Option (Grid 12) := box19941_16_gram251_rightRows.map Grid.ofRows
private theorem box19941_16_gram251_right_eq : splitChild? row19941Orientation.signs box19941_16_gram251_run0 0 0 4 11 (183840956603773) true = box19941_16_gram251_right := by decide +kernel

private def box19941_16_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram251_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_16_gram252_run0 : Option (Grid 12) := box19941_16_gram252_run0Rows.map Grid.ofRows
private theorem box19941_16_gram252_run0_eq : (box19941_16_gram251_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_16_gram252_run0 := by decide +kernel

private theorem box19941_16_gram252_run : box19941_16_gram251_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_16_gram252_run0 :=
  box19941_16_gram252_run0_eq

private def box19941_16_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram252_run0 0 0 3 11 (-91492429629099) false).map Grid.toRows)
private def box19941_16_gram252_left : Option (Grid 12) := box19941_16_gram252_leftRows.map Grid.ofRows
private theorem box19941_16_gram252_left_eq : splitChild? row19941Orientation.signs box19941_16_gram252_run0 0 0 3 11 (-91492429629099) false = box19941_16_gram252_left := by decide +kernel

private def box19941_16_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram252_run0 0 0 3 11 (-91492429629099) true).map Grid.toRows)
private def box19941_16_gram252_right : Option (Grid 12) := box19941_16_gram252_rightRows.map Grid.ofRows
private theorem box19941_16_gram252_right_eq : splitChild? row19941Orientation.signs box19941_16_gram252_run0 0 0 3 11 (-91492429629099) true = box19941_16_gram252_right := by decide +kernel

private def box19941_16_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram252_left.bind (run row19941Orientation.signs 5 0xa7b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_16_gram253_run0 : Option (Grid 12) := box19941_16_gram253_run0Rows.map Grid.ofRows
private theorem box19941_16_gram253_run0_eq : (box19941_16_gram252_left.bind (run row19941Orientation.signs 5 0xa7b1b7a1b74174bab731)) = box19941_16_gram253_run0 := by decide +kernel

private theorem box19941_16_gram253_run : box19941_16_gram252_left.bind (run row19941Orientation.signs 5 0xa7b1b7a1b74174bab731) = box19941_16_gram253_run0 :=
  box19941_16_gram253_run0_eq

def box19941_16_gram253 : Tree 12 := .close 5 0xa7b1b7a1b74174bab731
private theorem box19941_16_gram253_checked : box19941_16_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram252_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram253_run (by decide +kernel)

private def box19941_16_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram252_right.bind (run row19941Orientation.signs 3 0x21b3b253b231))).map Grid.toRows)
private def box19941_16_gram254_run0 : Option (Grid 12) := box19941_16_gram254_run0Rows.map Grid.ofRows
private theorem box19941_16_gram254_run0_eq : (box19941_16_gram252_right.bind (run row19941Orientation.signs 3 0x21b3b253b231)) = box19941_16_gram254_run0 := by decide +kernel

private theorem box19941_16_gram254_run : box19941_16_gram252_right.bind (run row19941Orientation.signs 3 0x21b3b253b231) = box19941_16_gram254_run0 :=
  box19941_16_gram254_run0_eq

def box19941_16_gram254 : Tree 12 := .close 3 0x21b3b253b231
private theorem box19941_16_gram254_checked : box19941_16_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram252_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram254_run (by decide +kernel)

def box19941_16_gram252 : Tree 12 := .split 1 0xa1b4 3 11 (-91492429629099) box19941_16_gram253 box19941_16_gram254
private theorem box19941_16_gram252_checked : box19941_16_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram251_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram252_run box19941_16_gram252_left_eq box19941_16_gram252_right_eq box19941_16_gram253_checked box19941_16_gram254_checked

private def box19941_16_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram251_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_16_gram255_run0 : Option (Grid 12) := box19941_16_gram255_run0Rows.map Grid.ofRows
private theorem box19941_16_gram255_run0_eq : (box19941_16_gram251_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_16_gram255_run0 := by decide +kernel

private theorem box19941_16_gram255_run : box19941_16_gram251_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_16_gram255_run0 :=
  box19941_16_gram255_run0_eq

def box19941_16_gram255 : Tree 12 := .close 1 0xb084
private theorem box19941_16_gram255_checked : box19941_16_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram251_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram255_run (by decide +kernel)

def box19941_16_gram251 : Tree 12 := .split 1 0xb251 4 11 (183840956603773) box19941_16_gram252 box19941_16_gram255
private theorem box19941_16_gram251_checked : box19941_16_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram250_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram251_run box19941_16_gram251_left_eq box19941_16_gram251_right_eq box19941_16_gram252_checked box19941_16_gram255_checked

private def box19941_16_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram250_right.bind (run row19941Orientation.signs 6 0x4051a2b5a5b154b1b251b051))).map Grid.toRows)
private def box19941_16_gram256_run0 : Option (Grid 12) := box19941_16_gram256_run0Rows.map Grid.ofRows
private theorem box19941_16_gram256_run0_eq : (box19941_16_gram250_right.bind (run row19941Orientation.signs 6 0x4051a2b5a5b154b1b251b051)) = box19941_16_gram256_run0 := by decide +kernel

private theorem box19941_16_gram256_run : box19941_16_gram250_right.bind (run row19941Orientation.signs 6 0x4051a2b5a5b154b1b251b051) = box19941_16_gram256_run0 :=
  box19941_16_gram256_run0_eq

private def box19941_16_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram256_run0 0 0 3 11 (-91492429629099) false).map Grid.toRows)
private def box19941_16_gram256_left : Option (Grid 12) := box19941_16_gram256_leftRows.map Grid.ofRows
private theorem box19941_16_gram256_left_eq : splitChild? row19941Orientation.signs box19941_16_gram256_run0 0 0 3 11 (-91492429629099) false = box19941_16_gram256_left := by decide +kernel

private def box19941_16_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram256_run0 0 0 3 11 (-91492429629099) true).map Grid.toRows)
private def box19941_16_gram256_right : Option (Grid 12) := box19941_16_gram256_rightRows.map Grid.ofRows
private theorem box19941_16_gram256_right_eq : splitChild? row19941Orientation.signs box19941_16_gram256_run0 0 0 3 11 (-91492429629099) true = box19941_16_gram256_right := by decide +kernel

private def box19941_16_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram256_left.bind (run row19941Orientation.signs 10 0xb974b7a1b741974174ba71baa1b491b4b731b480))).map Grid.toRows)
private def box19941_16_gram257_run0 : Option (Grid 12) := box19941_16_gram257_run0Rows.map Grid.ofRows
private theorem box19941_16_gram257_run0_eq : (box19941_16_gram256_left.bind (run row19941Orientation.signs 10 0xb974b7a1b741974174ba71baa1b491b4b731b480)) = box19941_16_gram257_run0 := by decide +kernel

private theorem box19941_16_gram257_run : box19941_16_gram256_left.bind (run row19941Orientation.signs 10 0xb974b7a1b741974174ba71baa1b491b4b731b480) = box19941_16_gram257_run0 :=
  box19941_16_gram257_run0_eq

def box19941_16_gram257 : Tree 12 := .close 10 0xb974b7a1b741974174ba71baa1b491b4b731b480
private theorem box19941_16_gram257_checked : box19941_16_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram256_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram257_run (by decide +kernel)

private def box19941_16_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram256_right.bind (run row19941Orientation.signs 29 0x21baa27672b3a653b2537253536265327541a32121306320321074ba21b5b253536260526532a2b1b7215021b48021306320321021b5a1b4b253))).map Grid.toRows)
private def box19941_16_gram258_run0 : Option (Grid 12) := box19941_16_gram258_run0Rows.map Grid.ofRows
private theorem box19941_16_gram258_run0_eq : (box19941_16_gram256_right.bind (run row19941Orientation.signs 29 0x21baa27672b3a653b2537253536265327541a32121306320321074ba21b5b253536260526532a2b1b7215021b48021306320321021b5a1b4b253)) = box19941_16_gram258_run0 := by decide +kernel

private theorem box19941_16_gram258_run : box19941_16_gram256_right.bind (run row19941Orientation.signs 29 0x21baa27672b3a653b2537253536265327541a32121306320321074ba21b5b253536260526532a2b1b7215021b48021306320321021b5a1b4b253) = box19941_16_gram258_run0 :=
  box19941_16_gram258_run0_eq

def box19941_16_gram258 : Tree 12 := .close 29 0x21baa27672b3a653b2537253536265327541a32121306320321074ba21b5b253536260526532a2b1b7215021b48021306320321021b5a1b4b253
private theorem box19941_16_gram258_checked : box19941_16_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram256_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram258_run (by decide +kernel)

def box19941_16_gram256 : Tree 12 := .split 6 0x4051a2b5a5b154b1b251b051 3 11 (-91492429629099) box19941_16_gram257 box19941_16_gram258
private theorem box19941_16_gram256_checked : box19941_16_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram250_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram256_run box19941_16_gram256_left_eq box19941_16_gram256_right_eq box19941_16_gram257_checked box19941_16_gram258_checked

def box19941_16_gram250 : Tree 12 := .split 1 0xa1b4 1 11 (91492429629098) box19941_16_gram251 box19941_16_gram256
private theorem box19941_16_gram250_checked : box19941_16_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram244_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram250_run box19941_16_gram250_left_eq box19941_16_gram250_right_eq box19941_16_gram251_checked box19941_16_gram256_checked

def box19941_16_gram244 : Tree 12 := .split 0 0x0 4 11 (160753824860104) box19941_16_gram245 box19941_16_gram250
private theorem box19941_16_gram244_checked : box19941_16_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram243_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram244_run box19941_16_gram244_left_eq box19941_16_gram244_right_eq box19941_16_gram245_checked box19941_16_gram250_checked

private def box19941_16_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram243_right.bind (run row19941Orientation.signs 3 0xb253b352b231))).map Grid.toRows)
private def box19941_16_gram259_run0 : Option (Grid 12) := box19941_16_gram259_run0Rows.map Grid.ofRows
private theorem box19941_16_gram259_run0_eq : (box19941_16_gram243_right.bind (run row19941Orientation.signs 3 0xb253b352b231)) = box19941_16_gram259_run0 := by decide +kernel

private theorem box19941_16_gram259_run : box19941_16_gram243_right.bind (run row19941Orientation.signs 3 0xb253b352b231) = box19941_16_gram259_run0 :=
  box19941_16_gram259_run0_eq

def box19941_16_gram259 : Tree 12 := .close 3 0xb253b352b231
private theorem box19941_16_gram259_checked : box19941_16_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram243_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram259_run (by decide +kernel)

def box19941_16_gram243 : Tree 12 := .split 0 0x0 3 11 (-68405297885430) box19941_16_gram244 box19941_16_gram259
private theorem box19941_16_gram243_checked : box19941_16_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram229_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram243_run box19941_16_gram243_left_eq box19941_16_gram243_right_eq box19941_16_gram244_checked box19941_16_gram259_checked

def box19941_16_gram229 : Tree 12 := .split 0 0x0 1 11 (68405297885429) box19941_16_gram230 box19941_16_gram243
theorem box19941_16_gram229_checked : box19941_16_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram157_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram229_run box19941_16_gram229_left_eq box19941_16_gram229_right_eq box19941_16_gram230_checked box19941_16_gram243_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
