module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_12_gram467_run : box36647_12_gram381_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram381_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram381_right

private def box36647_12_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram381_right 0 0 4 5 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram467_left : Option (Grid 11) := box36647_12_gram467_leftRows.map Grid.ofRows
private theorem box36647_12_gram467_left_eq : splitChild? row36647Orientation.signs box36647_12_gram381_right 0 0 4 5 (75534551577465) false = box36647_12_gram467_left := by decide +kernel

private def box36647_12_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram381_right 0 0 4 5 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram467_right : Option (Grid 11) := box36647_12_gram467_rightRows.map Grid.ofRows
private theorem box36647_12_gram467_right_eq : splitChild? row36647Orientation.signs box36647_12_gram381_right 0 0 4 5 (75534551577465) true = box36647_12_gram467_right := by decide +kernel

private theorem box36647_12_gram468_run : box36647_12_gram467_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram467_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram467_left

private def box36647_12_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram467_left 0 0 4 6 (-125243122861796) false).map Grid.toRows)
private def box36647_12_gram468_left : Option (Grid 11) := box36647_12_gram468_leftRows.map Grid.ofRows
private theorem box36647_12_gram468_left_eq : splitChild? row36647Orientation.signs box36647_12_gram467_left 0 0 4 6 (-125243122861796) false = box36647_12_gram468_left := by decide +kernel

private def box36647_12_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram467_left 0 0 4 6 (-125243122861796) true).map Grid.toRows)
private def box36647_12_gram468_right : Option (Grid 11) := box36647_12_gram468_rightRows.map Grid.ofRows
private theorem box36647_12_gram468_right_eq : splitChild? row36647Orientation.signs box36647_12_gram467_left 0 0 4 6 (-125243122861796) true = box36647_12_gram468_right := by decide +kernel

private def box36647_12_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram468_left.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_12_gram469_run0 : Option (Grid 11) := box36647_12_gram469_run0Rows.map Grid.ofRows
private theorem box36647_12_gram469_run0_eq : (box36647_12_gram468_left.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_12_gram469_run0 := by decide +kernel

private theorem box36647_12_gram469_run : box36647_12_gram468_left.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_12_gram469_run0 :=
  box36647_12_gram469_run0_eq

private def box36647_12_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram469_run0 0 0 5 6 (125243122861795) false).map Grid.toRows)
private def box36647_12_gram469_left : Option (Grid 11) := box36647_12_gram469_leftRows.map Grid.ofRows
private theorem box36647_12_gram469_left_eq : splitChild? row36647Orientation.signs box36647_12_gram469_run0 0 0 5 6 (125243122861795) false = box36647_12_gram469_left := by decide +kernel

private def box36647_12_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram469_run0 0 0 5 6 (125243122861795) true).map Grid.toRows)
private def box36647_12_gram469_right : Option (Grid 11) := box36647_12_gram469_rightRows.map Grid.ofRows
private theorem box36647_12_gram469_right_eq : splitChild? row36647Orientation.signs box36647_12_gram469_run0 0 0 5 6 (125243122861795) true = box36647_12_gram469_right := by decide +kernel

private def box36647_12_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram469_left.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265))).map Grid.toRows)
private def box36647_12_gram470_run0 : Option (Grid 11) := box36647_12_gram470_run0Rows.map Grid.ofRows
private theorem box36647_12_gram470_run0_eq : (box36647_12_gram469_left.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265)) = box36647_12_gram470_run0 := by decide +kernel

private theorem box36647_12_gram470_run : box36647_12_gram469_left.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265) = box36647_12_gram470_run0 :=
  box36647_12_gram470_run0_eq

def box36647_12_gram470 : Tree 11 := .close 5 0x6542425121a6a2654265
private theorem box36647_12_gram470_checked : box36647_12_gram470.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram469_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram470_run (by decide +kernel)

private def box36647_12_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram469_right.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265))).map Grid.toRows)
private def box36647_12_gram471_run0 : Option (Grid 11) := box36647_12_gram471_run0Rows.map Grid.ofRows
private theorem box36647_12_gram471_run0_eq : (box36647_12_gram469_right.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265)) = box36647_12_gram471_run0 := by decide +kernel

private theorem box36647_12_gram471_run : box36647_12_gram469_right.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265) = box36647_12_gram471_run0 :=
  box36647_12_gram471_run0_eq

def box36647_12_gram471 : Tree 11 := .close 5 0x6542425121a5a2654265
private theorem box36647_12_gram471_checked : box36647_12_gram471.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram469_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram471_run (by decide +kernel)

def box36647_12_gram469 : Tree 11 := .split 4 0x6194915442a69564 5 6 (125243122861795) box36647_12_gram470 box36647_12_gram471
private theorem box36647_12_gram469_checked : box36647_12_gram469.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram468_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram469_run box36647_12_gram469_left_eq box36647_12_gram469_right_eq box36647_12_gram470_checked box36647_12_gram471_checked

private def box36647_12_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram468_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564))).map Grid.toRows)
private def box36647_12_gram472_run0 : Option (Grid 11) := box36647_12_gram472_run0Rows.map Grid.ofRows
private theorem box36647_12_gram472_run0_eq : (box36647_12_gram468_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564)) = box36647_12_gram472_run0 := by decide +kernel

private theorem box36647_12_gram472_run : box36647_12_gram468_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564) = box36647_12_gram472_run0 :=
  box36647_12_gram472_run0_eq

def box36647_12_gram472 : Tree 11 := .close 7 0x6542425121a66194915442a69564
private theorem box36647_12_gram472_checked : box36647_12_gram472.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram468_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram472_run (by decide +kernel)

def box36647_12_gram468 : Tree 11 := .split 0 0x0 4 6 (-125243122861796) box36647_12_gram469 box36647_12_gram472
private theorem box36647_12_gram468_checked : box36647_12_gram468.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram467_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram468_run box36647_12_gram468_left_eq box36647_12_gram468_right_eq box36647_12_gram469_checked box36647_12_gram472_checked

private theorem box36647_12_gram473_run : box36647_12_gram467_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram467_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram467_right

private def box36647_12_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram467_right 0 0 4 6 (-125243122861796) false).map Grid.toRows)
private def box36647_12_gram473_left : Option (Grid 11) := box36647_12_gram473_leftRows.map Grid.ofRows
private theorem box36647_12_gram473_left_eq : splitChild? row36647Orientation.signs box36647_12_gram467_right 0 0 4 6 (-125243122861796) false = box36647_12_gram473_left := by decide +kernel

private def box36647_12_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram467_right 0 0 4 6 (-125243122861796) true).map Grid.toRows)
private def box36647_12_gram473_right : Option (Grid 11) := box36647_12_gram473_rightRows.map Grid.ofRows
private theorem box36647_12_gram473_right_eq : splitChild? row36647Orientation.signs box36647_12_gram467_right 0 0 4 6 (-125243122861796) true = box36647_12_gram473_right := by decide +kernel

private theorem box36647_12_gram474_run : box36647_12_gram473_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram473_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram473_left

private def box36647_12_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram473_left 0 0 5 6 (125243122861795) false).map Grid.toRows)
private def box36647_12_gram474_left : Option (Grid 11) := box36647_12_gram474_leftRows.map Grid.ofRows
private theorem box36647_12_gram474_left_eq : splitChild? row36647Orientation.signs box36647_12_gram473_left 0 0 5 6 (125243122861795) false = box36647_12_gram474_left := by decide +kernel

private def box36647_12_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram473_left 0 0 5 6 (125243122861795) true).map Grid.toRows)
private def box36647_12_gram474_right : Option (Grid 11) := box36647_12_gram474_rightRows.map Grid.ofRows
private theorem box36647_12_gram474_right_eq : splitChild? row36647Orientation.signs box36647_12_gram473_left 0 0 5 6 (125243122861795) true = box36647_12_gram474_right := by decide +kernel

private def box36647_12_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram474_left.bind (run row36647Orientation.signs 8 0x425121a642656194915442a6a26595646152))).map Grid.toRows)
private def box36647_12_gram475_run0 : Option (Grid 11) := box36647_12_gram475_run0Rows.map Grid.ofRows
private theorem box36647_12_gram475_run0_eq : (box36647_12_gram474_left.bind (run row36647Orientation.signs 8 0x425121a642656194915442a6a26595646152)) = box36647_12_gram475_run0 := by decide +kernel

private def box36647_12_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram475_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_12_gram475_run8 : Option (Grid 11) := box36647_12_gram475_run8Rows.map Grid.ofRows
private theorem box36647_12_gram475_run8_eq : (box36647_12_gram475_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_12_gram475_run8 := by decide +kernel

private theorem box36647_12_gram475_run : box36647_12_gram474_left.bind (run row36647Orientation.signs 9 0x425121a642656194915442a6a26595646152) = box36647_12_gram475_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x425121a642656194915442a6a26595646152 box36647_12_gram475_run0_eq (box36647_12_gram475_run8_eq)

def box36647_12_gram475 : Tree 11 := .close 9 0x425121a642656194915442a6a26595646152
private theorem box36647_12_gram475_checked : box36647_12_gram475.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram474_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram475_run (by decide +kernel)

private def box36647_12_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram474_right.bind (run row36647Orientation.signs 8 0x42a6a452425142a6927621a5a2659564))).map Grid.toRows)
private def box36647_12_gram476_run0 : Option (Grid 11) := box36647_12_gram476_run0Rows.map Grid.ofRows
private theorem box36647_12_gram476_run0_eq : (box36647_12_gram474_right.bind (run row36647Orientation.signs 8 0x42a6a452425142a6927621a5a2659564)) = box36647_12_gram476_run0 := by decide +kernel

private theorem box36647_12_gram476_run : box36647_12_gram474_right.bind (run row36647Orientation.signs 8 0x42a6a452425142a6927621a5a2659564) = box36647_12_gram476_run0 :=
  box36647_12_gram476_run0_eq

private def box36647_12_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram476_run0 0 0 4 5 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram476_left : Option (Grid 11) := box36647_12_gram476_leftRows.map Grid.ofRows
private theorem box36647_12_gram476_left_eq : splitChild? row36647Orientation.signs box36647_12_gram476_run0 0 0 4 5 (87961694398547) false = box36647_12_gram476_left := by decide +kernel

private def box36647_12_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram476_run0 0 0 4 5 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram476_right : Option (Grid 11) := box36647_12_gram476_rightRows.map Grid.ofRows
private theorem box36647_12_gram476_right_eq : splitChild? row36647Orientation.signs box36647_12_gram476_run0 0 0 4 5 (87961694398547) true = box36647_12_gram476_right := by decide +kernel

private def box36647_12_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram476_left.bind (run row36647Orientation.signs 3 0x654242514265))).map Grid.toRows)
private def box36647_12_gram477_run0 : Option (Grid 11) := box36647_12_gram477_run0Rows.map Grid.ofRows
private theorem box36647_12_gram477_run0_eq : (box36647_12_gram476_left.bind (run row36647Orientation.signs 3 0x654242514265)) = box36647_12_gram477_run0 := by decide +kernel

private theorem box36647_12_gram477_run : box36647_12_gram476_left.bind (run row36647Orientation.signs 3 0x654242514265) = box36647_12_gram477_run0 :=
  box36647_12_gram477_run0_eq

def box36647_12_gram477 : Tree 11 := .close 3 0x654242514265
private theorem box36647_12_gram477_checked : box36647_12_gram477.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram476_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram477_run (by decide +kernel)

private def box36647_12_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram476_right.bind (run row36647Orientation.signs 8 0x6542425121a942a6a465a9649154a4524251))).map Grid.toRows)
private def box36647_12_gram478_run0 : Option (Grid 11) := box36647_12_gram478_run0Rows.map Grid.ofRows
private theorem box36647_12_gram478_run0_eq : (box36647_12_gram476_right.bind (run row36647Orientation.signs 8 0x6542425121a942a6a465a9649154a4524251)) = box36647_12_gram478_run0 := by decide +kernel

private def box36647_12_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram478_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_12_gram478_run8 : Option (Grid 11) := box36647_12_gram478_run8Rows.map Grid.ofRows
private theorem box36647_12_gram478_run8_eq : (box36647_12_gram478_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_12_gram478_run8 := by decide +kernel

private theorem box36647_12_gram478_run : box36647_12_gram476_right.bind (run row36647Orientation.signs 9 0x6542425121a942a6a465a9649154a4524251) = box36647_12_gram478_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425121a942a6a465a9649154a4524251 box36647_12_gram478_run0_eq (box36647_12_gram478_run8_eq)

def box36647_12_gram478 : Tree 11 := .close 9 0x6542425121a942a6a465a9649154a4524251
private theorem box36647_12_gram478_checked : box36647_12_gram478.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram476_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram478_run (by decide +kernel)

def box36647_12_gram476 : Tree 11 := .split 8 0x42a6a452425142a6927621a5a2659564 4 5 (87961694398547) box36647_12_gram477 box36647_12_gram478
private theorem box36647_12_gram476_checked : box36647_12_gram476.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram474_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram476_run box36647_12_gram476_left_eq box36647_12_gram476_right_eq box36647_12_gram477_checked box36647_12_gram478_checked

def box36647_12_gram474 : Tree 11 := .split 0 0x0 5 6 (125243122861795) box36647_12_gram475 box36647_12_gram476
private theorem box36647_12_gram474_checked : box36647_12_gram474.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram473_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram474_run box36647_12_gram474_left_eq box36647_12_gram474_right_eq box36647_12_gram475_checked box36647_12_gram476_checked

private def box36647_12_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram473_right.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_12_gram479_run0 : Option (Grid 11) := box36647_12_gram479_run0Rows.map Grid.ofRows
private theorem box36647_12_gram479_run0_eq : (box36647_12_gram473_right.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_12_gram479_run0 := by decide +kernel

private theorem box36647_12_gram479_run : box36647_12_gram473_right.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_12_gram479_run0 :=
  box36647_12_gram479_run0_eq

private def box36647_12_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram479_run0 0 0 5 6 (125243122861795) false).map Grid.toRows)
private def box36647_12_gram479_left : Option (Grid 11) := box36647_12_gram479_leftRows.map Grid.ofRows
private theorem box36647_12_gram479_left_eq : splitChild? row36647Orientation.signs box36647_12_gram479_run0 0 0 5 6 (125243122861795) false = box36647_12_gram479_left := by decide +kernel

private def box36647_12_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram479_run0 0 0 5 6 (125243122861795) true).map Grid.toRows)
private def box36647_12_gram479_right : Option (Grid 11) := box36647_12_gram479_rightRows.map Grid.ofRows
private theorem box36647_12_gram479_right_eq : splitChild? row36647Orientation.signs box36647_12_gram479_run0 0 0 5 6 (125243122861795) true = box36647_12_gram479_right := by decide +kernel

private def box36647_12_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram479_left.bind (run row36647Orientation.signs 4 0x425121a6a2654265))).map Grid.toRows)
private def box36647_12_gram480_run0 : Option (Grid 11) := box36647_12_gram480_run0Rows.map Grid.ofRows
private theorem box36647_12_gram480_run0_eq : (box36647_12_gram479_left.bind (run row36647Orientation.signs 4 0x425121a6a2654265)) = box36647_12_gram480_run0 := by decide +kernel

private theorem box36647_12_gram480_run : box36647_12_gram479_left.bind (run row36647Orientation.signs 4 0x425121a6a2654265) = box36647_12_gram480_run0 :=
  box36647_12_gram480_run0_eq

def box36647_12_gram480 : Tree 11 := .close 4 0x425121a6a2654265
private theorem box36647_12_gram480_checked : box36647_12_gram480.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram479_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram480_run (by decide +kernel)

private def box36647_12_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram479_right.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265))).map Grid.toRows)
private def box36647_12_gram481_run0 : Option (Grid 11) := box36647_12_gram481_run0Rows.map Grid.ofRows
private theorem box36647_12_gram481_run0_eq : (box36647_12_gram479_right.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265)) = box36647_12_gram481_run0 := by decide +kernel

private theorem box36647_12_gram481_run : box36647_12_gram479_right.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265) = box36647_12_gram481_run0 :=
  box36647_12_gram481_run0_eq

def box36647_12_gram481 : Tree 11 := .close 5 0x6542425121a5a2654265
private theorem box36647_12_gram481_checked : box36647_12_gram481.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram479_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram481_run (by decide +kernel)

def box36647_12_gram479 : Tree 11 := .split 4 0x6194915442a69564 5 6 (125243122861795) box36647_12_gram480 box36647_12_gram481
private theorem box36647_12_gram479_checked : box36647_12_gram479.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram473_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram479_run box36647_12_gram479_left_eq box36647_12_gram479_right_eq box36647_12_gram480_checked box36647_12_gram481_checked

def box36647_12_gram473 : Tree 11 := .split 0 0x0 4 6 (-125243122861796) box36647_12_gram474 box36647_12_gram479
private theorem box36647_12_gram473_checked : box36647_12_gram473.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram467_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram473_run box36647_12_gram473_left_eq box36647_12_gram473_right_eq box36647_12_gram474_checked box36647_12_gram479_checked

def box36647_12_gram467 : Tree 11 := .split 0 0x0 4 5 (75534551577465) box36647_12_gram468 box36647_12_gram473
theorem box36647_12_gram467_checked : box36647_12_gram467.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram381_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram467_run box36647_12_gram467_left_eq box36647_12_gram467_right_eq box36647_12_gram468_checked box36647_12_gram473_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
