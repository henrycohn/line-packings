module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_10_gram514_run : box36647_10_gram418_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram418_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram418_right

private def box36647_10_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram418_right 0 0 5 6 (148844954453673) false).map Grid.toRows)
private def box36647_10_gram514_left : Option (Grid 11) := box36647_10_gram514_leftRows.map Grid.ofRows
private theorem box36647_10_gram514_left_eq : splitChild? row36647Orientation.signs box36647_10_gram418_right 0 0 5 6 (148844954453673) false = box36647_10_gram514_left := by decide +kernel

private def box36647_10_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram418_right 0 0 5 6 (148844954453673) true).map Grid.toRows)
private def box36647_10_gram514_right : Option (Grid 11) := box36647_10_gram514_rightRows.map Grid.ofRows
private theorem box36647_10_gram514_right_eq : splitChild? row36647Orientation.signs box36647_10_gram418_right 0 0 5 6 (148844954453673) true = box36647_10_gram514_right := by decide +kernel

private def box36647_10_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram514_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_10_gram515_run0 : Option (Grid 11) := box36647_10_gram515_run0Rows.map Grid.ofRows
private theorem box36647_10_gram515_run0_eq : (box36647_10_gram514_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_10_gram515_run0 := by decide +kernel

private theorem box36647_10_gram515_run : box36647_10_gram514_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_10_gram515_run0 :=
  box36647_10_gram515_run0_eq

private def box36647_10_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram515_run0 0 0 4 5 (73693011649733) false).map Grid.toRows)
private def box36647_10_gram515_left : Option (Grid 11) := box36647_10_gram515_leftRows.map Grid.ofRows
private theorem box36647_10_gram515_left_eq : splitChild? row36647Orientation.signs box36647_10_gram515_run0 0 0 4 5 (73693011649733) false = box36647_10_gram515_left := by decide +kernel

private def box36647_10_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram515_run0 0 0 4 5 (73693011649733) true).map Grid.toRows)
private def box36647_10_gram515_right : Option (Grid 11) := box36647_10_gram515_rightRows.map Grid.ofRows
private theorem box36647_10_gram515_right_eq : splitChild? row36647Orientation.signs box36647_10_gram515_run0 0 0 4 5 (73693011649733) true = box36647_10_gram515_right := by decide +kernel

private theorem box36647_10_gram516_run : box36647_10_gram515_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram515_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram515_left

private def box36647_10_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram515_left 0 0 4 6 (-123794306852361) false).map Grid.toRows)
private def box36647_10_gram516_left : Option (Grid 11) := box36647_10_gram516_leftRows.map Grid.ofRows
private theorem box36647_10_gram516_left_eq : splitChild? row36647Orientation.signs box36647_10_gram515_left 0 0 4 6 (-123794306852361) false = box36647_10_gram516_left := by decide +kernel

private def box36647_10_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram515_left 0 0 4 6 (-123794306852361) true).map Grid.toRows)
private def box36647_10_gram516_right : Option (Grid 11) := box36647_10_gram516_rightRows.map Grid.ofRows
private theorem box36647_10_gram516_right_eq : splitChild? row36647Orientation.signs box36647_10_gram515_left 0 0 4 6 (-123794306852361) true = box36647_10_gram516_right := by decide +kernel

private def box36647_10_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram516_left.bind (run row36647Orientation.signs 8 0x6542426542a6a2656542425142a621a6a2656542425121a6615221a66194915442a69564))).map Grid.toRows)
private def box36647_10_gram517_run0 : Option (Grid 11) := box36647_10_gram517_run0Rows.map Grid.ofRows
private theorem box36647_10_gram517_run0_eq : (box36647_10_gram516_left.bind (run row36647Orientation.signs 8 0x6542426542a6a2656542425142a621a6a2656542425121a6615221a66194915442a69564)) = box36647_10_gram517_run0 := by decide +kernel

private def box36647_10_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram517_run0.bind (run row36647Orientation.signs 8 0x6542426542a6a2656542425142a621a6a2656542))).map Grid.toRows)
private def box36647_10_gram517_run8 : Option (Grid 11) := box36647_10_gram517_run8Rows.map Grid.ofRows
private theorem box36647_10_gram517_run8_eq : (box36647_10_gram517_run0.bind (run row36647Orientation.signs 8 0x6542426542a6a2656542425142a621a6a2656542)) = box36647_10_gram517_run8 := by decide +kernel

private def box36647_10_gram517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram517_run8.bind (run row36647Orientation.signs 2 0x65424265))).map Grid.toRows)
private def box36647_10_gram517_run16 : Option (Grid 11) := box36647_10_gram517_run16Rows.map Grid.ofRows
private theorem box36647_10_gram517_run16_eq : (box36647_10_gram517_run8.bind (run row36647Orientation.signs 2 0x65424265)) = box36647_10_gram517_run16 := by decide +kernel

private theorem box36647_10_gram517_run : box36647_10_gram516_left.bind (run row36647Orientation.signs 18 0x6542426542a6a2656542425142a621a6a2656542425121a6615221a66194915442a69564) = box36647_10_gram517_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x6542426542a6a2656542425142a621a6a2656542425121a6615221a66194915442a69564 box36647_10_gram517_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x6542426542a6a2656542425142a621a6a2656542 box36647_10_gram517_run8_eq (box36647_10_gram517_run16_eq))

def box36647_10_gram517 : Tree 11 := .close 18 0x6542426542a6a2656542425142a621a6a2656542425121a6615221a66194915442a69564
private theorem box36647_10_gram517_checked : box36647_10_gram517.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram516_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram517_run (by decide +kernel)

private def box36647_10_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram516_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564))).map Grid.toRows)
private def box36647_10_gram518_run0 : Option (Grid 11) := box36647_10_gram518_run0Rows.map Grid.ofRows
private theorem box36647_10_gram518_run0_eq : (box36647_10_gram516_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564)) = box36647_10_gram518_run0 := by decide +kernel

private theorem box36647_10_gram518_run : box36647_10_gram516_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564) = box36647_10_gram518_run0 :=
  box36647_10_gram518_run0_eq

def box36647_10_gram518 : Tree 11 := .close 7 0x6542425121a66194915442a69564
private theorem box36647_10_gram518_checked : box36647_10_gram518.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram516_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram518_run (by decide +kernel)

def box36647_10_gram516 : Tree 11 := .split 0 0x0 4 6 (-123794306852361) box36647_10_gram517 box36647_10_gram518
private theorem box36647_10_gram516_checked : box36647_10_gram516.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram515_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram516_run box36647_10_gram516_left_eq box36647_10_gram516_right_eq box36647_10_gram517_checked box36647_10_gram518_checked

private def box36647_10_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram515_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_10_gram519_run0 : Option (Grid 11) := box36647_10_gram519_run0Rows.map Grid.ofRows
private theorem box36647_10_gram519_run0_eq : (box36647_10_gram515_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_10_gram519_run0 := by decide +kernel

private theorem box36647_10_gram519_run : box36647_10_gram515_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_10_gram519_run0 :=
  box36647_10_gram519_run0_eq

private def box36647_10_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram519_run0 0 0 4 6 (-123794306852361) false).map Grid.toRows)
private def box36647_10_gram519_left : Option (Grid 11) := box36647_10_gram519_leftRows.map Grid.ofRows
private theorem box36647_10_gram519_left_eq : splitChild? row36647Orientation.signs box36647_10_gram519_run0 0 0 4 6 (-123794306852361) false = box36647_10_gram519_left := by decide +kernel

private def box36647_10_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram519_run0 0 0 4 6 (-123794306852361) true).map Grid.toRows)
private def box36647_10_gram519_right : Option (Grid 11) := box36647_10_gram519_rightRows.map Grid.ofRows
private theorem box36647_10_gram519_right_eq : splitChild? row36647Orientation.signs box36647_10_gram519_run0 0 0 4 6 (-123794306852361) true = box36647_10_gram519_right := by decide +kernel

private theorem box36647_10_gram520_run : box36647_10_gram519_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram519_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram519_left

private def box36647_10_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram519_left 0 0 5 6 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram520_left : Option (Grid 11) := box36647_10_gram520_leftRows.map Grid.ofRows
private theorem box36647_10_gram520_left_eq : splitChild? row36647Orientation.signs box36647_10_gram519_left 0 0 5 6 (123794306852360) false = box36647_10_gram520_left := by decide +kernel

private def box36647_10_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram519_left 0 0 5 6 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram520_right : Option (Grid 11) := box36647_10_gram520_rightRows.map Grid.ofRows
private theorem box36647_10_gram520_right_eq : splitChild? row36647Orientation.signs box36647_10_gram519_left 0 0 5 6 (123794306852360) true = box36647_10_gram520_right := by decide +kernel

private def box36647_10_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram520_left.bind (run row36647Orientation.signs 8 0x425142a621a5a465a265546264526542425142a621a5a465a265))).map Grid.toRows)
private def box36647_10_gram521_run0 : Option (Grid 11) := box36647_10_gram521_run0Rows.map Grid.ofRows
private theorem box36647_10_gram521_run0_eq : (box36647_10_gram520_left.bind (run row36647Orientation.signs 8 0x425142a621a5a465a265546264526542425142a621a5a465a265)) = box36647_10_gram521_run0 := by decide +kernel

private def box36647_10_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram521_run0.bind (run row36647Orientation.signs 5 0x425142a621a5a465a265))).map Grid.toRows)
private def box36647_10_gram521_run8 : Option (Grid 11) := box36647_10_gram521_run8Rows.map Grid.ofRows
private theorem box36647_10_gram521_run8_eq : (box36647_10_gram521_run0.bind (run row36647Orientation.signs 5 0x425142a621a5a465a265)) = box36647_10_gram521_run8 := by decide +kernel

private theorem box36647_10_gram521_run : box36647_10_gram520_left.bind (run row36647Orientation.signs 13 0x425142a621a5a465a265546264526542425142a621a5a465a265) = box36647_10_gram521_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x425142a621a5a465a265546264526542425142a621a5a465a265 box36647_10_gram521_run0_eq (box36647_10_gram521_run8_eq)

def box36647_10_gram521 : Tree 11 := .close 13 0x425142a621a5a465a265546264526542425142a621a5a465a265
private theorem box36647_10_gram521_checked : box36647_10_gram521.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram520_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram521_run (by decide +kernel)

private def box36647_10_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram520_right.bind (run row36647Orientation.signs 8 0x6542425121a94265a9649154a452425142a621a5a465a2659564))).map Grid.toRows)
private def box36647_10_gram522_run0 : Option (Grid 11) := box36647_10_gram522_run0Rows.map Grid.ofRows
private theorem box36647_10_gram522_run0_eq : (box36647_10_gram520_right.bind (run row36647Orientation.signs 8 0x6542425121a94265a9649154a452425142a621a5a465a2659564)) = box36647_10_gram522_run0 := by decide +kernel

private def box36647_10_gram522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram522_run0.bind (run row36647Orientation.signs 5 0x6542425121a94265a964))).map Grid.toRows)
private def box36647_10_gram522_run8 : Option (Grid 11) := box36647_10_gram522_run8Rows.map Grid.ofRows
private theorem box36647_10_gram522_run8_eq : (box36647_10_gram522_run0.bind (run row36647Orientation.signs 5 0x6542425121a94265a964)) = box36647_10_gram522_run8 := by decide +kernel

private theorem box36647_10_gram522_run : box36647_10_gram520_right.bind (run row36647Orientation.signs 13 0x6542425121a94265a9649154a452425142a621a5a465a2659564) = box36647_10_gram522_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x6542425121a94265a9649154a452425142a621a5a465a2659564 box36647_10_gram522_run0_eq (box36647_10_gram522_run8_eq)

def box36647_10_gram522 : Tree 11 := .close 13 0x6542425121a94265a9649154a452425142a621a5a465a2659564
private theorem box36647_10_gram522_checked : box36647_10_gram522.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram520_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram522_run (by decide +kernel)

def box36647_10_gram520 : Tree 11 := .split 0 0x0 5 6 (123794306852360) box36647_10_gram521 box36647_10_gram522
private theorem box36647_10_gram520_checked : box36647_10_gram520.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram519_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram520_run box36647_10_gram520_left_eq box36647_10_gram520_right_eq box36647_10_gram521_checked box36647_10_gram522_checked

private def box36647_10_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram519_right.bind (run row36647Orientation.signs 8 0x6542425121a66194915495646452426542a6a465))).map Grid.toRows)
private def box36647_10_gram523_run0 : Option (Grid 11) := box36647_10_gram523_run0Rows.map Grid.ofRows
private theorem box36647_10_gram523_run0_eq : (box36647_10_gram519_right.bind (run row36647Orientation.signs 8 0x6542425121a66194915495646452426542a6a465)) = box36647_10_gram523_run0 := by decide +kernel

private def box36647_10_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram523_run0.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_10_gram523_run8 : Option (Grid 11) := box36647_10_gram523_run8Rows.map Grid.ofRows
private theorem box36647_10_gram523_run8_eq : (box36647_10_gram523_run0.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_10_gram523_run8 := by decide +kernel

private theorem box36647_10_gram523_run : box36647_10_gram519_right.bind (run row36647Orientation.signs 10 0x6542425121a66194915495646452426542a6a465) = box36647_10_gram523_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6542425121a66194915495646452426542a6a465 box36647_10_gram523_run0_eq (box36647_10_gram523_run8_eq)

def box36647_10_gram523 : Tree 11 := .close 10 0x6542425121a66194915495646452426542a6a465
private theorem box36647_10_gram523_checked : box36647_10_gram523.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram519_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram523_run (by decide +kernel)

def box36647_10_gram519 : Tree 11 := .split 1 0x4251 4 6 (-123794306852361) box36647_10_gram520 box36647_10_gram523
private theorem box36647_10_gram519_checked : box36647_10_gram519.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram515_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram519_run box36647_10_gram519_left_eq box36647_10_gram519_right_eq box36647_10_gram520_checked box36647_10_gram523_checked

def box36647_10_gram515 : Tree 11 := .split 3 0x615221a5a265 4 5 (73693011649733) box36647_10_gram516 box36647_10_gram519
private theorem box36647_10_gram515_checked : box36647_10_gram515.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram514_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram515_run box36647_10_gram515_left_eq box36647_10_gram515_right_eq box36647_10_gram516_checked box36647_10_gram519_checked

private def box36647_10_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram514_right.bind (run row36647Orientation.signs 8 0x215050626052506260529276a265506276526052))).map Grid.toRows)
private def box36647_10_gram524_run0 : Option (Grid 11) := box36647_10_gram524_run0Rows.map Grid.ofRows
private theorem box36647_10_gram524_run0_eq : (box36647_10_gram514_right.bind (run row36647Orientation.signs 8 0x215050626052506260529276a265506276526052)) = box36647_10_gram524_run0 := by decide +kernel

private def box36647_10_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram524_run0.bind (run row36647Orientation.signs 2 0x21505062))).map Grid.toRows)
private def box36647_10_gram524_run8 : Option (Grid 11) := box36647_10_gram524_run8Rows.map Grid.ofRows
private theorem box36647_10_gram524_run8_eq : (box36647_10_gram524_run0.bind (run row36647Orientation.signs 2 0x21505062)) = box36647_10_gram524_run8 := by decide +kernel

private theorem box36647_10_gram524_run : box36647_10_gram514_right.bind (run row36647Orientation.signs 10 0x215050626052506260529276a265506276526052) = box36647_10_gram524_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x215050626052506260529276a265506276526052 box36647_10_gram524_run0_eq (box36647_10_gram524_run8_eq)

private def box36647_10_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram524_run8 0 0 4 5 (73693011649733) false).map Grid.toRows)
private def box36647_10_gram524_left : Option (Grid 11) := box36647_10_gram524_leftRows.map Grid.ofRows
private theorem box36647_10_gram524_left_eq : splitChild? row36647Orientation.signs box36647_10_gram524_run8 0 0 4 5 (73693011649733) false = box36647_10_gram524_left := by decide +kernel

private def box36647_10_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram524_run8 0 0 4 5 (73693011649733) true).map Grid.toRows)
private def box36647_10_gram524_right : Option (Grid 11) := box36647_10_gram524_rightRows.map Grid.ofRows
private theorem box36647_10_gram524_right_eq : splitChild? row36647Orientation.signs box36647_10_gram524_run8 0 0 4 5 (73693011649733) true = box36647_10_gram524_right := by decide +kernel

private def box36647_10_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram524_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_10_gram525_run0 : Option (Grid 11) := box36647_10_gram525_run0Rows.map Grid.ofRows
private theorem box36647_10_gram525_run0_eq : (box36647_10_gram524_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_10_gram525_run0 := by decide +kernel

private theorem box36647_10_gram525_run : box36647_10_gram524_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_10_gram525_run0 :=
  box36647_10_gram525_run0_eq

private def box36647_10_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram525_run0 0 0 4 6 (-123794306852361) false).map Grid.toRows)
private def box36647_10_gram525_left : Option (Grid 11) := box36647_10_gram525_leftRows.map Grid.ofRows
private theorem box36647_10_gram525_left_eq : splitChild? row36647Orientation.signs box36647_10_gram525_run0 0 0 4 6 (-123794306852361) false = box36647_10_gram525_left := by decide +kernel

private def box36647_10_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram525_run0 0 0 4 6 (-123794306852361) true).map Grid.toRows)
private def box36647_10_gram525_right : Option (Grid 11) := box36647_10_gram525_rightRows.map Grid.ofRows
private theorem box36647_10_gram525_right_eq : splitChild? row36647Orientation.signs box36647_10_gram525_run0 0 0 4 6 (-123794306852361) true = box36647_10_gram525_right := by decide +kernel

private def box36647_10_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram525_left.bind (run row36647Orientation.signs 3 0x9154a9649564))).map Grid.toRows)
private def box36647_10_gram526_run0 : Option (Grid 11) := box36647_10_gram526_run0Rows.map Grid.ofRows
private theorem box36647_10_gram526_run0_eq : (box36647_10_gram525_left.bind (run row36647Orientation.signs 3 0x9154a9649564)) = box36647_10_gram526_run0 := by decide +kernel

private theorem box36647_10_gram526_run : box36647_10_gram525_left.bind (run row36647Orientation.signs 3 0x9154a9649564) = box36647_10_gram526_run0 :=
  box36647_10_gram526_run0_eq

private def box36647_10_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram526_run0 0 0 5 6 (173895602054986) false).map Grid.toRows)
private def box36647_10_gram526_left : Option (Grid 11) := box36647_10_gram526_leftRows.map Grid.ofRows
private theorem box36647_10_gram526_left_eq : splitChild? row36647Orientation.signs box36647_10_gram526_run0 0 0 5 6 (173895602054986) false = box36647_10_gram526_left := by decide +kernel

private def box36647_10_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram526_run0 0 0 5 6 (173895602054986) true).map Grid.toRows)
private def box36647_10_gram526_right : Option (Grid 11) := box36647_10_gram526_rightRows.map Grid.ofRows
private theorem box36647_10_gram526_right_eq : splitChild? row36647Orientation.signs box36647_10_gram526_run0 0 0 5 6 (173895602054986) true = box36647_10_gram526_right := by decide +kernel

private def box36647_10_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram526_left.bind (run row36647Orientation.signs 8 0x526454626452426542969254429692a1425121a5a265))).map Grid.toRows)
private def box36647_10_gram527_run0 : Option (Grid 11) := box36647_10_gram527_run0Rows.map Grid.ofRows
private theorem box36647_10_gram527_run0_eq : (box36647_10_gram526_left.bind (run row36647Orientation.signs 8 0x526454626452426542969254429692a1425121a5a265)) = box36647_10_gram527_run0 := by decide +kernel

private def box36647_10_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram527_run0.bind (run row36647Orientation.signs 3 0x526454626452))).map Grid.toRows)
private def box36647_10_gram527_run8 : Option (Grid 11) := box36647_10_gram527_run8Rows.map Grid.ofRows
private theorem box36647_10_gram527_run8_eq : (box36647_10_gram527_run0.bind (run row36647Orientation.signs 3 0x526454626452)) = box36647_10_gram527_run8 := by decide +kernel

private theorem box36647_10_gram527_run : box36647_10_gram526_left.bind (run row36647Orientation.signs 11 0x526454626452426542969254429692a1425121a5a265) = box36647_10_gram527_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x526454626452426542969254429692a1425121a5a265 box36647_10_gram527_run0_eq (box36647_10_gram527_run8_eq)

def box36647_10_gram527 : Tree 11 := .close 11 0x526454626452426542969254429692a1425121a5a265
private theorem box36647_10_gram527_checked : box36647_10_gram527.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram526_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram527_run (by decide +kernel)

private def box36647_10_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram526_right.bind (run row36647Orientation.signs 8 0x429692649254429692a19154425121a5a2659564))).map Grid.toRows)
private def box36647_10_gram528_run0 : Option (Grid 11) := box36647_10_gram528_run0Rows.map Grid.ofRows
private theorem box36647_10_gram528_run0_eq : (box36647_10_gram526_right.bind (run row36647Orientation.signs 8 0x429692649254429692a19154425121a5a2659564)) = box36647_10_gram528_run0 := by decide +kernel

private def box36647_10_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram528_run0.bind (run row36647Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box36647_10_gram528_run8 : Option (Grid 11) := box36647_10_gram528_run8Rows.map Grid.ofRows
private theorem box36647_10_gram528_run8_eq : (box36647_10_gram528_run0.bind (run row36647Orientation.signs 2 0x42969264)) = box36647_10_gram528_run8 := by decide +kernel

private theorem box36647_10_gram528_run : box36647_10_gram526_right.bind (run row36647Orientation.signs 10 0x429692649254429692a19154425121a5a2659564) = box36647_10_gram528_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x429692649254429692a19154425121a5a2659564 box36647_10_gram528_run0_eq (box36647_10_gram528_run8_eq)

def box36647_10_gram528 : Tree 11 := .close 10 0x429692649254429692a19154425121a5a2659564
private theorem box36647_10_gram528_checked : box36647_10_gram528.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram526_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram528_run (by decide +kernel)

def box36647_10_gram526 : Tree 11 := .split 3 0x9154a9649564 5 6 (173895602054986) box36647_10_gram527 box36647_10_gram528
private theorem box36647_10_gram526_checked : box36647_10_gram526.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram525_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram526_run box36647_10_gram526_left_eq box36647_10_gram526_right_eq box36647_10_gram527_checked box36647_10_gram528_checked

private def box36647_10_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram525_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_10_gram529_run0 : Option (Grid 11) := box36647_10_gram529_run0Rows.map Grid.ofRows
private theorem box36647_10_gram529_run0_eq : (box36647_10_gram525_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_10_gram529_run0 := by decide +kernel

private theorem box36647_10_gram529_run : box36647_10_gram525_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_10_gram529_run0 :=
  box36647_10_gram529_run0_eq

private def box36647_10_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram529_run0 0 0 5 6 (173895602054986) false).map Grid.toRows)
private def box36647_10_gram529_left : Option (Grid 11) := box36647_10_gram529_leftRows.map Grid.ofRows
private theorem box36647_10_gram529_left_eq : splitChild? row36647Orientation.signs box36647_10_gram529_run0 0 0 5 6 (173895602054986) false = box36647_10_gram529_left := by decide +kernel

private def box36647_10_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram529_run0 0 0 5 6 (173895602054986) true).map Grid.toRows)
private def box36647_10_gram529_right : Option (Grid 11) := box36647_10_gram529_rightRows.map Grid.ofRows
private theorem box36647_10_gram529_right_eq : splitChild? row36647Orientation.signs box36647_10_gram529_run0 0 0 5 6 (173895602054986) true = box36647_10_gram529_right := by decide +kernel

private def box36647_10_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram529_left.bind (run row36647Orientation.signs 4 0x654242a6a465a265))).map Grid.toRows)
private def box36647_10_gram530_run0 : Option (Grid 11) := box36647_10_gram530_run0Rows.map Grid.ofRows
private theorem box36647_10_gram530_run0_eq : (box36647_10_gram529_left.bind (run row36647Orientation.signs 4 0x654242a6a465a265)) = box36647_10_gram530_run0 := by decide +kernel

private theorem box36647_10_gram530_run : box36647_10_gram529_left.bind (run row36647Orientation.signs 4 0x654242a6a465a265) = box36647_10_gram530_run0 :=
  box36647_10_gram530_run0_eq

def box36647_10_gram530 : Tree 11 := .close 4 0x654242a6a465a265
private theorem box36647_10_gram530_checked : box36647_10_gram530.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram529_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram530_run (by decide +kernel)

private def box36647_10_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram529_right.bind (run row36647Orientation.signs 8 0x6254546265424251427621a5a26574627652))).map Grid.toRows)
private def box36647_10_gram531_run0 : Option (Grid 11) := box36647_10_gram531_run0Rows.map Grid.ofRows
private theorem box36647_10_gram531_run0_eq : (box36647_10_gram529_right.bind (run row36647Orientation.signs 8 0x6254546265424251427621a5a26574627652)) = box36647_10_gram531_run0 := by decide +kernel

private def box36647_10_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram531_run0.bind (run row36647Orientation.signs 1 0x6254))).map Grid.toRows)
private def box36647_10_gram531_run8 : Option (Grid 11) := box36647_10_gram531_run8Rows.map Grid.ofRows
private theorem box36647_10_gram531_run8_eq : (box36647_10_gram531_run0.bind (run row36647Orientation.signs 1 0x6254)) = box36647_10_gram531_run8 := by decide +kernel

private theorem box36647_10_gram531_run : box36647_10_gram529_right.bind (run row36647Orientation.signs 9 0x6254546265424251427621a5a26574627652) = box36647_10_gram531_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6254546265424251427621a5a26574627652 box36647_10_gram531_run0_eq (box36647_10_gram531_run8_eq)

def box36647_10_gram531 : Tree 11 := .close 9 0x6254546265424251427621a5a26574627652
private theorem box36647_10_gram531_checked : box36647_10_gram531.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram529_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram531_run (by decide +kernel)

def box36647_10_gram529 : Tree 11 := .split 1 0x4296 5 6 (173895602054986) box36647_10_gram530 box36647_10_gram531
private theorem box36647_10_gram529_checked : box36647_10_gram529.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram525_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram529_run box36647_10_gram529_left_eq box36647_10_gram529_right_eq box36647_10_gram530_checked box36647_10_gram531_checked

def box36647_10_gram525 : Tree 11 := .split 1 0x4251 4 6 (-123794306852361) box36647_10_gram526 box36647_10_gram529
private theorem box36647_10_gram525_checked : box36647_10_gram525.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram524_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram525_run box36647_10_gram525_left_eq box36647_10_gram525_right_eq box36647_10_gram526_checked box36647_10_gram529_checked

private def box36647_10_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram524_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_10_gram532_run0 : Option (Grid 11) := box36647_10_gram532_run0Rows.map Grid.ofRows
private theorem box36647_10_gram532_run0_eq : (box36647_10_gram524_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_10_gram532_run0 := by decide +kernel

private theorem box36647_10_gram532_run : box36647_10_gram524_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_10_gram532_run0 :=
  box36647_10_gram532_run0_eq

private def box36647_10_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram532_run0 0 0 4 6 (-123794306852361) false).map Grid.toRows)
private def box36647_10_gram532_left : Option (Grid 11) := box36647_10_gram532_leftRows.map Grid.ofRows
private theorem box36647_10_gram532_left_eq : splitChild? row36647Orientation.signs box36647_10_gram532_run0 0 0 4 6 (-123794306852361) false = box36647_10_gram532_left := by decide +kernel

private def box36647_10_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram532_run0 0 0 4 6 (-123794306852361) true).map Grid.toRows)
private def box36647_10_gram532_right : Option (Grid 11) := box36647_10_gram532_rightRows.map Grid.ofRows
private theorem box36647_10_gram532_right_eq : splitChild? row36647Orientation.signs box36647_10_gram532_run0 0 0 4 6 (-123794306852361) true = box36647_10_gram532_right := by decide +kernel

private def box36647_10_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram532_left.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a9649254a4529542425121a94296a964925491549562a452429692544296925442969254429692a1a964a452429692a19154a9649564))).map Grid.toRows)
private def box36647_10_gram533_run0 : Option (Grid 11) := box36647_10_gram533_run0Rows.map Grid.ofRows
private theorem box36647_10_gram533_run0_eq : (box36647_10_gram532_left.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a9649254a4529542425121a94296a964925491549562a452429692544296925442969254429692a1a964a452429692a19154a9649564)) = box36647_10_gram533_run0 := by decide +kernel

private def box36647_10_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram533_run0.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a9649254a4529542425121a94296a964925491549562a4524296925442969254429692544296))).map Grid.toRows)
private def box36647_10_gram533_run8 : Option (Grid 11) := box36647_10_gram533_run8Rows.map Grid.ofRows
private theorem box36647_10_gram533_run8_eq : (box36647_10_gram533_run0.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a9649254a4529542425121a94296a964925491549562a4524296925442969254429692544296)) = box36647_10_gram533_run8 := by decide +kernel

private def box36647_10_gram533_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram533_run8.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a9649254a4529542425121a94296a964925491549562))).map Grid.toRows)
private def box36647_10_gram533_run16 : Option (Grid 11) := box36647_10_gram533_run16Rows.map Grid.ofRows
private theorem box36647_10_gram533_run16_eq : (box36647_10_gram533_run8.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a9649254a4529542425121a94296a964925491549562)) = box36647_10_gram533_run16 := by decide +kernel

private def box36647_10_gram533_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram533_run16.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a9649254a452))).map Grid.toRows)
private def box36647_10_gram533_run24 : Option (Grid 11) := box36647_10_gram533_run24Rows.map Grid.ofRows
private theorem box36647_10_gram533_run24_eq : (box36647_10_gram533_run16.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a9649254a452)) = box36647_10_gram533_run24 := by decide +kernel

private def box36647_10_gram533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram533_run24.bind (run row36647Orientation.signs 3 0x429692649254))).map Grid.toRows)
private def box36647_10_gram533_run32 : Option (Grid 11) := box36647_10_gram533_run32Rows.map Grid.ofRows
private theorem box36647_10_gram533_run32_eq : (box36647_10_gram533_run24.bind (run row36647Orientation.signs 3 0x429692649254)) = box36647_10_gram533_run32 := by decide +kernel

private theorem box36647_10_gram533_run : box36647_10_gram532_left.bind (run row36647Orientation.signs 35 0x42969264925495629542425121a94296a9649254a4529542425121a94296a964925491549562a452429692544296925442969254429692a1a964a452429692a19154a9649564) = box36647_10_gram533_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x42969264925495629542425121a94296a9649254a4529542425121a94296a964925491549562a452429692544296925442969254429692a1a964a452429692a19154a9649564 box36647_10_gram533_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x42969264925495629542425121a94296a9649254a4529542425121a94296a964925491549562a4524296925442969254429692544296 box36647_10_gram533_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x42969264925495629542425121a94296a9649254a4529542425121a94296a964925491549562 box36647_10_gram533_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x42969264925495629542425121a94296a9649254a452 box36647_10_gram533_run24_eq (box36647_10_gram533_run32_eq))))

def box36647_10_gram533 : Tree 11 := .close 35 0x42969264925495629542425121a94296a9649254a4529542425121a94296a964925491549562a452429692544296925442969254429692a1a964a452429692a19154a9649564
private theorem box36647_10_gram533_checked : box36647_10_gram533.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram532_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram533_run (by decide +kernel)

private def box36647_10_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram532_right.bind (run row36647Orientation.signs 2 0xa4524296))).map Grid.toRows)
private def box36647_10_gram534_run0 : Option (Grid 11) := box36647_10_gram534_run0Rows.map Grid.ofRows
private theorem box36647_10_gram534_run0_eq : (box36647_10_gram532_right.bind (run row36647Orientation.signs 2 0xa4524296)) = box36647_10_gram534_run0 := by decide +kernel

private theorem box36647_10_gram534_run : box36647_10_gram532_right.bind (run row36647Orientation.signs 2 0xa4524296) = box36647_10_gram534_run0 :=
  box36647_10_gram534_run0_eq

private def box36647_10_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram534_run0 0 0 5 6 (173895602054986) false).map Grid.toRows)
private def box36647_10_gram534_left : Option (Grid 11) := box36647_10_gram534_leftRows.map Grid.ofRows
private theorem box36647_10_gram534_left_eq : splitChild? row36647Orientation.signs box36647_10_gram534_run0 0 0 5 6 (173895602054986) false = box36647_10_gram534_left := by decide +kernel

private def box36647_10_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram534_run0 0 0 5 6 (173895602054986) true).map Grid.toRows)
private def box36647_10_gram534_right : Option (Grid 11) := box36647_10_gram534_rightRows.map Grid.ofRows
private theorem box36647_10_gram534_right_eq : splitChild? row36647Orientation.signs box36647_10_gram534_run0 0 0 5 6 (173895602054986) true = box36647_10_gram534_right := by decide +kernel

private def box36647_10_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram534_left.bind (run row36647Orientation.signs 8 0xa654a4625462a4526542425142a621a5a465a265))).map Grid.toRows)
private def box36647_10_gram535_run0 : Option (Grid 11) := box36647_10_gram535_run0Rows.map Grid.ofRows
private theorem box36647_10_gram535_run0_eq : (box36647_10_gram534_left.bind (run row36647Orientation.signs 8 0xa654a4625462a4526542425142a621a5a465a265)) = box36647_10_gram535_run0 := by decide +kernel

private def box36647_10_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram535_run0.bind (run row36647Orientation.signs 2 0xa654a462))).map Grid.toRows)
private def box36647_10_gram535_run8 : Option (Grid 11) := box36647_10_gram535_run8Rows.map Grid.ofRows
private theorem box36647_10_gram535_run8_eq : (box36647_10_gram535_run0.bind (run row36647Orientation.signs 2 0xa654a462)) = box36647_10_gram535_run8 := by decide +kernel

private theorem box36647_10_gram535_run : box36647_10_gram534_left.bind (run row36647Orientation.signs 10 0xa654a4625462a4526542425142a621a5a465a265) = box36647_10_gram535_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa654a4625462a4526542425142a621a5a465a265 box36647_10_gram535_run0_eq (box36647_10_gram535_run8_eq)

def box36647_10_gram535 : Tree 11 := .close 10 0xa654a4625462a4526542425142a621a5a465a265
private theorem box36647_10_gram535_checked : box36647_10_gram535.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram534_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram535_run (by decide +kernel)

private def box36647_10_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram534_right.bind (run row36647Orientation.signs 8 0x76424251427621a5a265769474627652))).map Grid.toRows)
private def box36647_10_gram536_run0 : Option (Grid 11) := box36647_10_gram536_run0Rows.map Grid.ofRows
private theorem box36647_10_gram536_run0_eq : (box36647_10_gram534_right.bind (run row36647Orientation.signs 8 0x76424251427621a5a265769474627652)) = box36647_10_gram536_run0 := by decide +kernel

private theorem box36647_10_gram536_run : box36647_10_gram534_right.bind (run row36647Orientation.signs 8 0x76424251427621a5a265769474627652) = box36647_10_gram536_run0 :=
  box36647_10_gram536_run0_eq

def box36647_10_gram536 : Tree 11 := .close 8 0x76424251427621a5a265769474627652
private theorem box36647_10_gram536_checked : box36647_10_gram536.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram534_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram536_run (by decide +kernel)

def box36647_10_gram534 : Tree 11 := .split 2 0xa4524296 5 6 (173895602054986) box36647_10_gram535 box36647_10_gram536
private theorem box36647_10_gram534_checked : box36647_10_gram534.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram532_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram534_run box36647_10_gram534_left_eq box36647_10_gram534_right_eq box36647_10_gram535_checked box36647_10_gram536_checked

def box36647_10_gram532 : Tree 11 := .split 1 0x4251 4 6 (-123794306852361) box36647_10_gram533 box36647_10_gram534
private theorem box36647_10_gram532_checked : box36647_10_gram532.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram524_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram532_run box36647_10_gram532_left_eq box36647_10_gram532_right_eq box36647_10_gram533_checked box36647_10_gram534_checked

def box36647_10_gram524 : Tree 11 := .split 10 0x215050626052506260529276a265506276526052 4 5 (73693011649733) box36647_10_gram525 box36647_10_gram532
private theorem box36647_10_gram524_checked : box36647_10_gram524.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram514_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram524_run box36647_10_gram524_left_eq box36647_10_gram524_right_eq box36647_10_gram525_checked box36647_10_gram532_checked

def box36647_10_gram514 : Tree 11 := .split 0 0x0 5 6 (148844954453673) box36647_10_gram515 box36647_10_gram524
theorem box36647_10_gram514_checked : box36647_10_gram514.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram418_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram514_run box36647_10_gram514_left_eq box36647_10_gram514_right_eq box36647_10_gram515_checked box36647_10_gram524_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
