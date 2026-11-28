module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_13_gram539_run : box36647_13_gram447_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram447_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram447_right

private def box36647_13_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram447_right 0 0 4 5 (76457783358413) false).map Grid.toRows)
private def box36647_13_gram539_left : Option (Grid 11) := box36647_13_gram539_leftRows.map Grid.ofRows
private theorem box36647_13_gram539_left_eq : splitChild? row36647Orientation.signs box36647_13_gram447_right 0 0 4 5 (76457783358413) false = box36647_13_gram539_left := by decide +kernel

private def box36647_13_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram447_right 0 0 4 5 (76457783358413) true).map Grid.toRows)
private def box36647_13_gram539_right : Option (Grid 11) := box36647_13_gram539_rightRows.map Grid.ofRows
private theorem box36647_13_gram539_right_eq : splitChild? row36647Orientation.signs box36647_13_gram447_right 0 0 4 5 (76457783358413) true = box36647_13_gram539_right := by decide +kernel

private theorem box36647_13_gram540_run : box36647_13_gram539_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram539_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram539_left

private def box36647_13_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram539_left 0 0 4 6 (-125969007956764) false).map Grid.toRows)
private def box36647_13_gram540_left : Option (Grid 11) := box36647_13_gram540_leftRows.map Grid.ofRows
private theorem box36647_13_gram540_left_eq : splitChild? row36647Orientation.signs box36647_13_gram539_left 0 0 4 6 (-125969007956764) false = box36647_13_gram540_left := by decide +kernel

private def box36647_13_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram539_left 0 0 4 6 (-125969007956764) true).map Grid.toRows)
private def box36647_13_gram540_right : Option (Grid 11) := box36647_13_gram540_rightRows.map Grid.ofRows
private theorem box36647_13_gram540_right_eq : splitChild? row36647Orientation.signs box36647_13_gram539_left 0 0 4 6 (-125969007956764) true = box36647_13_gram540_right := by decide +kernel

private def box36647_13_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram540_left.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_13_gram541_run0 : Option (Grid 11) := box36647_13_gram541_run0Rows.map Grid.ofRows
private theorem box36647_13_gram541_run0_eq : (box36647_13_gram540_left.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_13_gram541_run0 := by decide +kernel

private theorem box36647_13_gram541_run : box36647_13_gram540_left.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_13_gram541_run0 :=
  box36647_13_gram541_run0_eq

private def box36647_13_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram541_run0 0 0 5 6 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram541_left : Option (Grid 11) := box36647_13_gram541_leftRows.map Grid.ofRows
private theorem box36647_13_gram541_left_eq : splitChild? row36647Orientation.signs box36647_13_gram541_run0 0 0 5 6 (125969007956762) false = box36647_13_gram541_left := by decide +kernel

private def box36647_13_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram541_run0 0 0 5 6 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram541_right : Option (Grid 11) := box36647_13_gram541_rightRows.map Grid.ofRows
private theorem box36647_13_gram541_right_eq : splitChild? row36647Orientation.signs box36647_13_gram541_run0 0 0 5 6 (125969007956762) true = box36647_13_gram541_right := by decide +kernel

private def box36647_13_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram541_left.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265))).map Grid.toRows)
private def box36647_13_gram542_run0 : Option (Grid 11) := box36647_13_gram542_run0Rows.map Grid.ofRows
private theorem box36647_13_gram542_run0_eq : (box36647_13_gram541_left.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265)) = box36647_13_gram542_run0 := by decide +kernel

private theorem box36647_13_gram542_run : box36647_13_gram541_left.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265) = box36647_13_gram542_run0 :=
  box36647_13_gram542_run0_eq

def box36647_13_gram542 : Tree 11 := .close 5 0x6542425121a6a2654265
private theorem box36647_13_gram542_checked : box36647_13_gram542.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram541_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram542_run (by decide +kernel)

private def box36647_13_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram541_right.bind (run row36647Orientation.signs 6 0x52646452425121a5a2654265))).map Grid.toRows)
private def box36647_13_gram543_run0 : Option (Grid 11) := box36647_13_gram543_run0Rows.map Grid.ofRows
private theorem box36647_13_gram543_run0_eq : (box36647_13_gram541_right.bind (run row36647Orientation.signs 6 0x52646452425121a5a2654265)) = box36647_13_gram543_run0 := by decide +kernel

private theorem box36647_13_gram543_run : box36647_13_gram541_right.bind (run row36647Orientation.signs 6 0x52646452425121a5a2654265) = box36647_13_gram543_run0 :=
  box36647_13_gram543_run0_eq

def box36647_13_gram543 : Tree 11 := .close 6 0x52646452425121a5a2654265
private theorem box36647_13_gram543_checked : box36647_13_gram543.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram541_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram543_run (by decide +kernel)

def box36647_13_gram541 : Tree 11 := .split 4 0x6194915442a69564 5 6 (125969007956762) box36647_13_gram542 box36647_13_gram543
private theorem box36647_13_gram541_checked : box36647_13_gram541.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram540_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram541_run box36647_13_gram541_left_eq box36647_13_gram541_right_eq box36647_13_gram542_checked box36647_13_gram543_checked

private def box36647_13_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram540_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564))).map Grid.toRows)
private def box36647_13_gram544_run0 : Option (Grid 11) := box36647_13_gram544_run0Rows.map Grid.ofRows
private theorem box36647_13_gram544_run0_eq : (box36647_13_gram540_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564)) = box36647_13_gram544_run0 := by decide +kernel

private theorem box36647_13_gram544_run : box36647_13_gram540_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564) = box36647_13_gram544_run0 :=
  box36647_13_gram544_run0_eq

def box36647_13_gram544 : Tree 11 := .close 7 0x6542425121a66194915442a69564
private theorem box36647_13_gram544_checked : box36647_13_gram544.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram540_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram544_run (by decide +kernel)

def box36647_13_gram540 : Tree 11 := .split 0 0x0 4 6 (-125969007956764) box36647_13_gram541 box36647_13_gram544
private theorem box36647_13_gram540_checked : box36647_13_gram540.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram539_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram540_run box36647_13_gram540_left_eq box36647_13_gram540_right_eq box36647_13_gram541_checked box36647_13_gram544_checked

private theorem box36647_13_gram545_run : box36647_13_gram539_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram539_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram539_right

private def box36647_13_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram539_right 0 0 4 6 (-125969007956764) false).map Grid.toRows)
private def box36647_13_gram545_left : Option (Grid 11) := box36647_13_gram545_leftRows.map Grid.ofRows
private theorem box36647_13_gram545_left_eq : splitChild? row36647Orientation.signs box36647_13_gram539_right 0 0 4 6 (-125969007956764) false = box36647_13_gram545_left := by decide +kernel

private def box36647_13_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram539_right 0 0 4 6 (-125969007956764) true).map Grid.toRows)
private def box36647_13_gram545_right : Option (Grid 11) := box36647_13_gram545_rightRows.map Grid.ofRows
private theorem box36647_13_gram545_right_eq : splitChild? row36647Orientation.signs box36647_13_gram539_right 0 0 4 6 (-125969007956764) true = box36647_13_gram545_right := by decide +kernel

private theorem box36647_13_gram546_run : box36647_13_gram545_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram545_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram545_left

private def box36647_13_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram545_left 0 0 5 6 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram546_left : Option (Grid 11) := box36647_13_gram546_leftRows.map Grid.ofRows
private theorem box36647_13_gram546_left_eq : splitChild? row36647Orientation.signs box36647_13_gram545_left 0 0 5 6 (125969007956762) false = box36647_13_gram546_left := by decide +kernel

private def box36647_13_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram545_left 0 0 5 6 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram546_right : Option (Grid 11) := box36647_13_gram546_rightRows.map Grid.ofRows
private theorem box36647_13_gram546_right_eq : splitChild? row36647Orientation.signs box36647_13_gram545_left 0 0 5 6 (125969007956762) true = box36647_13_gram546_right := by decide +kernel

private def box36647_13_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram546_left.bind (run row36647Orientation.signs 8 0x425142a621a661949154a4526152425142a621a5a465a2659564))).map Grid.toRows)
private def box36647_13_gram547_run0 : Option (Grid 11) := box36647_13_gram547_run0Rows.map Grid.ofRows
private theorem box36647_13_gram547_run0_eq : (box36647_13_gram546_left.bind (run row36647Orientation.signs 8 0x425142a621a661949154a4526152425142a621a5a465a2659564)) = box36647_13_gram547_run0 := by decide +kernel

private def box36647_13_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram547_run0.bind (run row36647Orientation.signs 5 0x425142a621a661949154))).map Grid.toRows)
private def box36647_13_gram547_run8 : Option (Grid 11) := box36647_13_gram547_run8Rows.map Grid.ofRows
private theorem box36647_13_gram547_run8_eq : (box36647_13_gram547_run0.bind (run row36647Orientation.signs 5 0x425142a621a661949154)) = box36647_13_gram547_run8 := by decide +kernel

private theorem box36647_13_gram547_run : box36647_13_gram546_left.bind (run row36647Orientation.signs 13 0x425142a621a661949154a4526152425142a621a5a465a2659564) = box36647_13_gram547_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x425142a621a661949154a4526152425142a621a5a465a2659564 box36647_13_gram547_run0_eq (box36647_13_gram547_run8_eq)

def box36647_13_gram547 : Tree 11 := .close 13 0x425142a621a661949154a4526152425142a621a5a465a2659564
private theorem box36647_13_gram547_checked : box36647_13_gram547.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram546_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram547_run (by decide +kernel)

private def box36647_13_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram546_right.bind (run row36647Orientation.signs 7 0x615242a6927621a5a26595647652))).map Grid.toRows)
private def box36647_13_gram548_run0 : Option (Grid 11) := box36647_13_gram548_run0Rows.map Grid.ofRows
private theorem box36647_13_gram548_run0_eq : (box36647_13_gram546_right.bind (run row36647Orientation.signs 7 0x615242a6927621a5a26595647652)) = box36647_13_gram548_run0 := by decide +kernel

private theorem box36647_13_gram548_run : box36647_13_gram546_right.bind (run row36647Orientation.signs 7 0x615242a6927621a5a26595647652) = box36647_13_gram548_run0 :=
  box36647_13_gram548_run0_eq

private def box36647_13_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram548_run0 0 0 4 5 (88835589508000) false).map Grid.toRows)
private def box36647_13_gram548_left : Option (Grid 11) := box36647_13_gram548_leftRows.map Grid.ofRows
private theorem box36647_13_gram548_left_eq : splitChild? row36647Orientation.signs box36647_13_gram548_run0 0 0 4 5 (88835589508000) false = box36647_13_gram548_left := by decide +kernel

private def box36647_13_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram548_run0 0 0 4 5 (88835589508000) true).map Grid.toRows)
private def box36647_13_gram548_right : Option (Grid 11) := box36647_13_gram548_rightRows.map Grid.ofRows
private theorem box36647_13_gram548_right_eq : splitChild? row36647Orientation.signs box36647_13_gram548_run0 0 0 4 5 (88835589508000) true = box36647_13_gram548_right := by decide +kernel

private def box36647_13_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram548_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154))).map Grid.toRows)
private def box36647_13_gram549_run0 : Option (Grid 11) := box36647_13_gram549_run0Rows.map Grid.ofRows
private theorem box36647_13_gram549_run0_eq : (box36647_13_gram548_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154)) = box36647_13_gram549_run0 := by decide +kernel

private theorem box36647_13_gram549_run : box36647_13_gram548_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154) = box36647_13_gram549_run0 :=
  box36647_13_gram549_run0_eq

def box36647_13_gram549 : Tree 11 := .close 6 0x6542425121a6426561949154
private theorem box36647_13_gram549_checked : box36647_13_gram549.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram548_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram549_run (by decide +kernel)

private def box36647_13_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram548_right.bind (run row36647Orientation.signs 8 0xa1646154a4625462645261526542425121a942a6a465a9649154a4524251))).map Grid.toRows)
private def box36647_13_gram550_run0 : Option (Grid 11) := box36647_13_gram550_run0Rows.map Grid.ofRows
private theorem box36647_13_gram550_run0_eq : (box36647_13_gram548_right.bind (run row36647Orientation.signs 8 0xa1646154a4625462645261526542425121a942a6a465a9649154a4524251)) = box36647_13_gram550_run0 := by decide +kernel

private def box36647_13_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram550_run0.bind (run row36647Orientation.signs 7 0xa1646154a4625462645261526542))).map Grid.toRows)
private def box36647_13_gram550_run8 : Option (Grid 11) := box36647_13_gram550_run8Rows.map Grid.ofRows
private theorem box36647_13_gram550_run8_eq : (box36647_13_gram550_run0.bind (run row36647Orientation.signs 7 0xa1646154a4625462645261526542)) = box36647_13_gram550_run8 := by decide +kernel

private theorem box36647_13_gram550_run : box36647_13_gram548_right.bind (run row36647Orientation.signs 15 0xa1646154a4625462645261526542425121a942a6a465a9649154a4524251) = box36647_13_gram550_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa1646154a4625462645261526542425121a942a6a465a9649154a4524251 box36647_13_gram550_run0_eq (box36647_13_gram550_run8_eq)

def box36647_13_gram550 : Tree 11 := .close 15 0xa1646154a4625462645261526542425121a942a6a465a9649154a4524251
private theorem box36647_13_gram550_checked : box36647_13_gram550.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram548_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram550_run (by decide +kernel)

def box36647_13_gram548 : Tree 11 := .split 7 0x615242a6927621a5a26595647652 4 5 (88835589508000) box36647_13_gram549 box36647_13_gram550
private theorem box36647_13_gram548_checked : box36647_13_gram548.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram546_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram548_run box36647_13_gram548_left_eq box36647_13_gram548_right_eq box36647_13_gram549_checked box36647_13_gram550_checked

def box36647_13_gram546 : Tree 11 := .split 0 0x0 5 6 (125969007956762) box36647_13_gram547 box36647_13_gram548
private theorem box36647_13_gram546_checked : box36647_13_gram546.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram545_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram546_run box36647_13_gram546_left_eq box36647_13_gram546_right_eq box36647_13_gram547_checked box36647_13_gram548_checked

private def box36647_13_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram545_right.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_13_gram551_run0 : Option (Grid 11) := box36647_13_gram551_run0Rows.map Grid.ofRows
private theorem box36647_13_gram551_run0_eq : (box36647_13_gram545_right.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_13_gram551_run0 := by decide +kernel

private theorem box36647_13_gram551_run : box36647_13_gram545_right.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_13_gram551_run0 :=
  box36647_13_gram551_run0_eq

private def box36647_13_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram551_run0 0 0 5 6 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram551_left : Option (Grid 11) := box36647_13_gram551_leftRows.map Grid.ofRows
private theorem box36647_13_gram551_left_eq : splitChild? row36647Orientation.signs box36647_13_gram551_run0 0 0 5 6 (125969007956762) false = box36647_13_gram551_left := by decide +kernel

private def box36647_13_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram551_run0 0 0 5 6 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram551_right : Option (Grid 11) := box36647_13_gram551_rightRows.map Grid.ofRows
private theorem box36647_13_gram551_right_eq : splitChild? row36647Orientation.signs box36647_13_gram551_run0 0 0 5 6 (125969007956762) true = box36647_13_gram551_right := by decide +kernel

private def box36647_13_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram551_left.bind (run row36647Orientation.signs 4 0x425121a6a2654265))).map Grid.toRows)
private def box36647_13_gram552_run0 : Option (Grid 11) := box36647_13_gram552_run0Rows.map Grid.ofRows
private theorem box36647_13_gram552_run0_eq : (box36647_13_gram551_left.bind (run row36647Orientation.signs 4 0x425121a6a2654265)) = box36647_13_gram552_run0 := by decide +kernel

private theorem box36647_13_gram552_run : box36647_13_gram551_left.bind (run row36647Orientation.signs 4 0x425121a6a2654265) = box36647_13_gram552_run0 :=
  box36647_13_gram552_run0_eq

def box36647_13_gram552 : Tree 11 := .close 4 0x425121a6a2654265
private theorem box36647_13_gram552_checked : box36647_13_gram552.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram551_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram552_run (by decide +kernel)

private def box36647_13_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram551_right.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265))).map Grid.toRows)
private def box36647_13_gram553_run0 : Option (Grid 11) := box36647_13_gram553_run0Rows.map Grid.ofRows
private theorem box36647_13_gram553_run0_eq : (box36647_13_gram551_right.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265)) = box36647_13_gram553_run0 := by decide +kernel

private theorem box36647_13_gram553_run : box36647_13_gram551_right.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265) = box36647_13_gram553_run0 :=
  box36647_13_gram553_run0_eq

def box36647_13_gram553 : Tree 11 := .close 5 0x6542425121a5a2654265
private theorem box36647_13_gram553_checked : box36647_13_gram553.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram551_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram553_run (by decide +kernel)

def box36647_13_gram551 : Tree 11 := .split 4 0x6194915442a69564 5 6 (125969007956762) box36647_13_gram552 box36647_13_gram553
private theorem box36647_13_gram551_checked : box36647_13_gram551.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram545_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram551_run box36647_13_gram551_left_eq box36647_13_gram551_right_eq box36647_13_gram552_checked box36647_13_gram553_checked

def box36647_13_gram545 : Tree 11 := .split 0 0x0 4 6 (-125969007956764) box36647_13_gram546 box36647_13_gram551
private theorem box36647_13_gram545_checked : box36647_13_gram545.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram539_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram545_run box36647_13_gram545_left_eq box36647_13_gram545_right_eq box36647_13_gram546_checked box36647_13_gram551_checked

def box36647_13_gram539 : Tree 11 := .split 0 0x0 4 5 (76457783358413) box36647_13_gram540 box36647_13_gram545
theorem box36647_13_gram539_checked : box36647_13_gram539.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram447_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram539_run box36647_13_gram539_left_eq box36647_13_gram539_right_eq box36647_13_gram540_checked box36647_13_gram545_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
