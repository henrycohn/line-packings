module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box07.Bounds

/-! # Gram checks for row 27654 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_7_gram60_run : box27654_7_gram0_right.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram0_right :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram0_right

private def box27654_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram0_right 0 0 1 7 (-88540235256356) false).map Grid.toRows)
private def box27654_7_gram60_left : Option (Grid 12) := box27654_7_gram60_leftRows.map Grid.ofRows
private theorem box27654_7_gram60_left_eq : splitChild? row27654Orientation.signs box27654_7_gram0_right 0 0 1 7 (-88540235256356) false = box27654_7_gram60_left := by decide +kernel

private def box27654_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram0_right 0 0 1 7 (-88540235256356) true).map Grid.toRows)
private def box27654_7_gram60_right : Option (Grid 12) := box27654_7_gram60_rightRows.map Grid.ofRows
private theorem box27654_7_gram60_right_eq : splitChild? row27654Orientation.signs box27654_7_gram0_right 0 0 1 7 (-88540235256356) true = box27654_7_gram60_right := by decide +kernel

private theorem box27654_7_gram61_run : box27654_7_gram60_left.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram60_left :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram60_left

private def box27654_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram60_left 0 0 0 7 (147119491507018) false).map Grid.toRows)
private def box27654_7_gram61_left : Option (Grid 12) := box27654_7_gram61_leftRows.map Grid.ofRows
private theorem box27654_7_gram61_left_eq : splitChild? row27654Orientation.signs box27654_7_gram60_left 0 0 0 7 (147119491507018) false = box27654_7_gram61_left := by decide +kernel

private def box27654_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram60_left 0 0 0 7 (147119491507018) true).map Grid.toRows)
private def box27654_7_gram61_right : Option (Grid 12) := box27654_7_gram61_rightRows.map Grid.ofRows
private theorem box27654_7_gram61_right_eq : splitChild? row27654Orientation.signs box27654_7_gram60_left 0 0 0 7 (147119491507018) true = box27654_7_gram61_right := by decide +kernel

private theorem box27654_7_gram62_run : box27654_7_gram61_left.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram61_left :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram61_left

private def box27654_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram61_left 0 0 1 7 (-112165743961313) false).map Grid.toRows)
private def box27654_7_gram62_left : Option (Grid 12) := box27654_7_gram62_leftRows.map Grid.ofRows
private theorem box27654_7_gram62_left_eq : splitChild? row27654Orientation.signs box27654_7_gram61_left 0 0 1 7 (-112165743961313) false = box27654_7_gram62_left := by decide +kernel

private def box27654_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram61_left 0 0 1 7 (-112165743961313) true).map Grid.toRows)
private def box27654_7_gram62_right : Option (Grid 12) := box27654_7_gram62_rightRows.map Grid.ofRows
private theorem box27654_7_gram62_right_eq : splitChild? row27654Orientation.signs box27654_7_gram61_left 0 0 1 7 (-112165743961313) true = box27654_7_gram62_right := by decide +kernel

private def box27654_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram62_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_7_gram63_run0 : Option (Grid 12) := box27654_7_gram63_run0Rows.map Grid.ofRows
private theorem box27654_7_gram63_run0_eq : (box27654_7_gram62_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_7_gram63_run0 := by decide +kernel

private theorem box27654_7_gram63_run : box27654_7_gram62_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_7_gram63_run0 :=
  box27654_7_gram63_run0_eq

def box27654_7_gram63 : Tree 12 := .close 1 0x7210
private theorem box27654_7_gram63_checked : box27654_7_gram63.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram63_run (by decide +kernel)

private theorem box27654_7_gram64_run : box27654_7_gram62_right.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram62_right :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram62_right

private def box27654_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram62_right 0 0 0 7 (131137483238981) false).map Grid.toRows)
private def box27654_7_gram64_left : Option (Grid 12) := box27654_7_gram64_leftRows.map Grid.ofRows
private theorem box27654_7_gram64_left_eq : splitChild? row27654Orientation.signs box27654_7_gram62_right 0 0 0 7 (131137483238981) false = box27654_7_gram64_left := by decide +kernel

private def box27654_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram62_right 0 0 0 7 (131137483238981) true).map Grid.toRows)
private def box27654_7_gram64_right : Option (Grid 12) := box27654_7_gram64_rightRows.map Grid.ofRows
private theorem box27654_7_gram64_right_eq : splitChild? row27654Orientation.signs box27654_7_gram62_right 0 0 0 7 (131137483238981) true = box27654_7_gram64_right := by decide +kernel

private def box27654_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram64_left.bind (run row27654Orientation.signs 3 0xb28787212170))).map Grid.toRows)
private def box27654_7_gram65_run0 : Option (Grid 12) := box27654_7_gram65_run0Rows.map Grid.ofRows
private theorem box27654_7_gram65_run0_eq : (box27654_7_gram64_left.bind (run row27654Orientation.signs 3 0xb28787212170)) = box27654_7_gram65_run0 := by decide +kernel

private theorem box27654_7_gram65_run : box27654_7_gram64_left.bind (run row27654Orientation.signs 3 0xb28787212170) = box27654_7_gram65_run0 :=
  box27654_7_gram65_run0_eq

private def box27654_7_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram65_run0 0 0 1 7 (-100352989608835) false).map Grid.toRows)
private def box27654_7_gram65_left : Option (Grid 12) := box27654_7_gram65_leftRows.map Grid.ofRows
private theorem box27654_7_gram65_left_eq : splitChild? row27654Orientation.signs box27654_7_gram65_run0 0 0 1 7 (-100352989608835) false = box27654_7_gram65_left := by decide +kernel

private def box27654_7_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram65_run0 0 0 1 7 (-100352989608835) true).map Grid.toRows)
private def box27654_7_gram65_right : Option (Grid 12) := box27654_7_gram65_rightRows.map Grid.ofRows
private theorem box27654_7_gram65_right_eq : splitChild? row27654Orientation.signs box27654_7_gram65_run0 0 0 1 7 (-100352989608835) true = box27654_7_gram65_right := by decide +kernel

private def box27654_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram65_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_7_gram66_run0 : Option (Grid 12) := box27654_7_gram66_run0Rows.map Grid.ofRows
private theorem box27654_7_gram66_run0_eq : (box27654_7_gram65_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_7_gram66_run0 := by decide +kernel

private theorem box27654_7_gram66_run : box27654_7_gram65_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_7_gram66_run0 :=
  box27654_7_gram66_run0_eq

def box27654_7_gram66 : Tree 12 := .close 1 0x7210
private theorem box27654_7_gram66_checked : box27654_7_gram66.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram65_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram66_run (by decide +kernel)

private def box27654_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram65_right.bind (run row27654Orientation.signs 10 0x10baa095b0719540b175b5325471507132707310))).map Grid.toRows)
private def box27654_7_gram67_run0 : Option (Grid 12) := box27654_7_gram67_run0Rows.map Grid.ofRows
private theorem box27654_7_gram67_run0_eq : (box27654_7_gram65_right.bind (run row27654Orientation.signs 10 0x10baa095b0719540b175b5325471507132707310)) = box27654_7_gram67_run0 := by decide +kernel

private theorem box27654_7_gram67_run : box27654_7_gram65_right.bind (run row27654Orientation.signs 10 0x10baa095b0719540b175b5325471507132707310) = box27654_7_gram67_run0 :=
  box27654_7_gram67_run0_eq

def box27654_7_gram67 : Tree 12 := .close 10 0x10baa095b0719540b175b5325471507132707310
private theorem box27654_7_gram67_checked : box27654_7_gram67.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram65_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram67_run (by decide +kernel)

def box27654_7_gram65 : Tree 12 := .split 3 0xb28787212170 1 7 (-100352989608835) box27654_7_gram66 box27654_7_gram67
private theorem box27654_7_gram65_checked : box27654_7_gram65.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram64_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram65_run box27654_7_gram65_left_eq box27654_7_gram65_right_eq box27654_7_gram66_checked box27654_7_gram67_checked

private def box27654_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram64_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_7_gram68_run0 : Option (Grid 12) := box27654_7_gram68_run0Rows.map Grid.ofRows
private theorem box27654_7_gram68_run0_eq : (box27654_7_gram64_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_7_gram68_run0 := by decide +kernel

private theorem box27654_7_gram68_run : box27654_7_gram64_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_7_gram68_run0 :=
  box27654_7_gram68_run0_eq

def box27654_7_gram68 : Tree 12 := .close 1 0x7210
private theorem box27654_7_gram68_checked : box27654_7_gram68.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram64_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram68_run (by decide +kernel)

def box27654_7_gram64 : Tree 12 := .split 0 0x0 0 7 (131137483238981) box27654_7_gram65 box27654_7_gram68
private theorem box27654_7_gram64_checked : box27654_7_gram64.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram62_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram64_run box27654_7_gram64_left_eq box27654_7_gram64_right_eq box27654_7_gram65_checked box27654_7_gram68_checked

def box27654_7_gram62 : Tree 12 := .split 0 0x0 1 7 (-112165743961313) box27654_7_gram63 box27654_7_gram64
private theorem box27654_7_gram62_checked : box27654_7_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram62_run box27654_7_gram62_left_eq box27654_7_gram62_right_eq box27654_7_gram63_checked box27654_7_gram64_checked

private def box27654_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram61_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_7_gram69_run0 : Option (Grid 12) := box27654_7_gram69_run0Rows.map Grid.ofRows
private theorem box27654_7_gram69_run0_eq : (box27654_7_gram61_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_7_gram69_run0 := by decide +kernel

private theorem box27654_7_gram69_run : box27654_7_gram61_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_7_gram69_run0 :=
  box27654_7_gram69_run0_eq

def box27654_7_gram69 : Tree 12 := .close 1 0x7210
private theorem box27654_7_gram69_checked : box27654_7_gram69.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram69_run (by decide +kernel)

def box27654_7_gram61 : Tree 12 := .split 0 0x0 0 7 (147119491507018) box27654_7_gram62 box27654_7_gram69
private theorem box27654_7_gram61_checked : box27654_7_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram61_run box27654_7_gram61_left_eq box27654_7_gram61_right_eq box27654_7_gram62_checked box27654_7_gram69_checked

private def box27654_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram60_right.bind (run row27654Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27654_7_gram70_run0 : Option (Grid 12) := box27654_7_gram70_run0Rows.map Grid.ofRows
private theorem box27654_7_gram70_run0_eq : (box27654_7_gram60_right.bind (run row27654Orientation.signs 1 0xb174)) = box27654_7_gram70_run0 := by decide +kernel

private theorem box27654_7_gram70_run : box27654_7_gram60_right.bind (run row27654Orientation.signs 1 0xb174) = box27654_7_gram70_run0 :=
  box27654_7_gram70_run0_eq

private def box27654_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram70_run0 0 0 0 7 (160192721331511) false).map Grid.toRows)
private def box27654_7_gram70_left : Option (Grid 12) := box27654_7_gram70_leftRows.map Grid.ofRows
private theorem box27654_7_gram70_left_eq : splitChild? row27654Orientation.signs box27654_7_gram70_run0 0 0 0 7 (160192721331511) false = box27654_7_gram70_left := by decide +kernel

private def box27654_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram70_run0 0 0 0 7 (160192721331511) true).map Grid.toRows)
private def box27654_7_gram70_right : Option (Grid 12) := box27654_7_gram70_rightRows.map Grid.ofRows
private theorem box27654_7_gram70_right_eq : splitChild? row27654Orientation.signs box27654_7_gram70_run0 0 0 0 7 (160192721331511) true = box27654_7_gram70_right := by decide +kernel

private theorem box27654_7_gram71_run : box27654_7_gram70_left.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram70_left :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram70_left

private def box27654_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram70_left 0 0 1 7 (-54843418364568) false).map Grid.toRows)
private def box27654_7_gram71_left : Option (Grid 12) := box27654_7_gram71_leftRows.map Grid.ofRows
private theorem box27654_7_gram71_left_eq : splitChild? row27654Orientation.signs box27654_7_gram70_left 0 0 1 7 (-54843418364568) false = box27654_7_gram71_left := by decide +kernel

private def box27654_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram70_left 0 0 1 7 (-54843418364568) true).map Grid.toRows)
private def box27654_7_gram71_right : Option (Grid 12) := box27654_7_gram71_rightRows.map Grid.ofRows
private theorem box27654_7_gram71_right_eq : splitChild? row27654Orientation.signs box27654_7_gram70_left 0 0 1 7 (-54843418364568) true = box27654_7_gram71_right := by decide +kernel

private theorem box27654_7_gram72_run : box27654_7_gram71_left.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram71_left :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram71_left

private def box27654_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram71_left 0 0 0 7 (137674098151228) false).map Grid.toRows)
private def box27654_7_gram72_left : Option (Grid 12) := box27654_7_gram72_leftRows.map Grid.ofRows
private theorem box27654_7_gram72_left_eq : splitChild? row27654Orientation.signs box27654_7_gram71_left 0 0 0 7 (137674098151228) false = box27654_7_gram72_left := by decide +kernel

private def box27654_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram71_left 0 0 0 7 (137674098151228) true).map Grid.toRows)
private def box27654_7_gram72_right : Option (Grid 12) := box27654_7_gram72_rightRows.map Grid.ofRows
private theorem box27654_7_gram72_right_eq : splitChild? row27654Orientation.signs box27654_7_gram71_left 0 0 0 7 (137674098151228) true = box27654_7_gram72_right := by decide +kernel

private theorem box27654_7_gram73_run : box27654_7_gram72_left.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram72_left :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram72_left

private def box27654_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram72_left 0 0 1 7 (-71691826810462) false).map Grid.toRows)
private def box27654_7_gram73_left : Option (Grid 12) := box27654_7_gram73_leftRows.map Grid.ofRows
private theorem box27654_7_gram73_left_eq : splitChild? row27654Orientation.signs box27654_7_gram72_left 0 0 1 7 (-71691826810462) false = box27654_7_gram73_left := by decide +kernel

private def box27654_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram72_left 0 0 1 7 (-71691826810462) true).map Grid.toRows)
private def box27654_7_gram73_right : Option (Grid 12) := box27654_7_gram73_rightRows.map Grid.ofRows
private theorem box27654_7_gram73_right_eq : splitChild? row27654Orientation.signs box27654_7_gram72_left 0 0 1 7 (-71691826810462) true = box27654_7_gram73_right := by decide +kernel

private def box27654_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram73_left.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_7_gram74_run0 : Option (Grid 12) := box27654_7_gram74_run0Rows.map Grid.ofRows
private theorem box27654_7_gram74_run0_eq : (box27654_7_gram73_left.bind (run row27654Orientation.signs 1 0x5471)) = box27654_7_gram74_run0 := by decide +kernel

private theorem box27654_7_gram74_run : box27654_7_gram73_left.bind (run row27654Orientation.signs 1 0x5471) = box27654_7_gram74_run0 :=
  box27654_7_gram74_run0_eq

private def box27654_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram74_run0 0 0 0 7 (126414786561086) false).map Grid.toRows)
private def box27654_7_gram74_left : Option (Grid 12) := box27654_7_gram74_leftRows.map Grid.ofRows
private theorem box27654_7_gram74_left_eq : splitChild? row27654Orientation.signs box27654_7_gram74_run0 0 0 0 7 (126414786561086) false = box27654_7_gram74_left := by decide +kernel

private def box27654_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram74_run0 0 0 0 7 (126414786561086) true).map Grid.toRows)
private def box27654_7_gram74_right : Option (Grid 12) := box27654_7_gram74_rightRows.map Grid.ofRows
private theorem box27654_7_gram74_right_eq : splitChild? row27654Orientation.signs box27654_7_gram74_run0 0 0 0 7 (126414786561086) true = box27654_7_gram74_right := by decide +kernel

private theorem box27654_7_gram75_run : box27654_7_gram74_left.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram74_left :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram74_left

private def box27654_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram74_left 0 0 1 7 (-80116031033409) false).map Grid.toRows)
private def box27654_7_gram75_left : Option (Grid 12) := box27654_7_gram75_leftRows.map Grid.ofRows
private theorem box27654_7_gram75_left_eq : splitChild? row27654Orientation.signs box27654_7_gram74_left 0 0 1 7 (-80116031033409) false = box27654_7_gram75_left := by decide +kernel

private def box27654_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram74_left 0 0 1 7 (-80116031033409) true).map Grid.toRows)
private def box27654_7_gram75_right : Option (Grid 12) := box27654_7_gram75_rightRows.map Grid.ofRows
private theorem box27654_7_gram75_right_eq : splitChild? row27654Orientation.signs box27654_7_gram74_left 0 0 1 7 (-80116031033409) true = box27654_7_gram75_right := by decide +kernel

private def box27654_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram75_left.bind (run row27654Orientation.signs 32 0xb0a4b094b983b3829852b352b571a451b541b9a0a490a470b270b170a170b0a9a095b983925390539852b352853232709540925390537341534143503250b5409540b2875471b0715071872121707310))).map Grid.toRows)
private def box27654_7_gram76_run0 : Option (Grid 12) := box27654_7_gram76_run0Rows.map Grid.ofRows
private theorem box27654_7_gram76_run0_eq : (box27654_7_gram75_left.bind (run row27654Orientation.signs 32 0xb0a4b094b983b3829852b352b571a451b541b9a0a490a470b270b170a170b0a9a095b983925390539852b352853232709540925390537341534143503250b5409540b2875471b0715071872121707310)) = box27654_7_gram76_run0 := by decide +kernel

private def box27654_7_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram76_run0.bind (run row27654Orientation.signs 8 0xb0a4b094b983b3829852b352b571a451))).map Grid.toRows)
private def box27654_7_gram76_run32 : Option (Grid 12) := box27654_7_gram76_run32Rows.map Grid.ofRows
private theorem box27654_7_gram76_run32_eq : (box27654_7_gram76_run0.bind (run row27654Orientation.signs 8 0xb0a4b094b983b3829852b352b571a451)) = box27654_7_gram76_run32 := by decide +kernel

private theorem box27654_7_gram76_run : box27654_7_gram75_left.bind (run row27654Orientation.signs 40 0xb0a4b094b983b3829852b352b571a451b541b9a0a490a470b270b170a170b0a9a095b983925390539852b352853232709540925390537341534143503250b5409540b2875471b0715071872121707310) = box27654_7_gram76_run32 :=
  run_from_eq row27654Orientation.signs 32 8 0xb0a4b094b983b3829852b352b571a451b541b9a0a490a470b270b170a170b0a9a095b983925390539852b352853232709540925390537341534143503250b5409540b2875471b0715071872121707310 box27654_7_gram76_run0_eq (box27654_7_gram76_run32_eq)

def box27654_7_gram76 : Tree 12 := .close 40 0xb0a4b094b983b3829852b352b571a451b541b9a0a490a470b270b170a170b0a9a095b983925390539852b352853232709540925390537341534143503250b5409540b2875471b0715071872121707310
private theorem box27654_7_gram76_checked : box27654_7_gram76.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram75_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram76_run (by decide +kernel)

private def box27654_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram75_right.bind (run row27654Orientation.signs 6 0x734143509540b17454715071))).map Grid.toRows)
private def box27654_7_gram77_run0 : Option (Grid 12) := box27654_7_gram77_run0Rows.map Grid.ofRows
private theorem box27654_7_gram77_run0_eq : (box27654_7_gram75_right.bind (run row27654Orientation.signs 6 0x734143509540b17454715071)) = box27654_7_gram77_run0 := by decide +kernel

private theorem box27654_7_gram77_run : box27654_7_gram75_right.bind (run row27654Orientation.signs 6 0x734143509540b17454715071) = box27654_7_gram77_run0 :=
  box27654_7_gram77_run0_eq

private def box27654_7_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram77_run0 0 0 0 7 (120785130766015) false).map Grid.toRows)
private def box27654_7_gram77_left : Option (Grid 12) := box27654_7_gram77_leftRows.map Grid.ofRows
private theorem box27654_7_gram77_left_eq : splitChild? row27654Orientation.signs box27654_7_gram77_run0 0 0 0 7 (120785130766015) false = box27654_7_gram77_left := by decide +kernel

private def box27654_7_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram77_run0 0 0 0 7 (120785130766015) true).map Grid.toRows)
private def box27654_7_gram77_right : Option (Grid 12) := box27654_7_gram77_rightRows.map Grid.ofRows
private theorem box27654_7_gram77_right_eq : splitChild? row27654Orientation.signs box27654_7_gram77_run0 0 0 0 7 (120785130766015) true = box27654_7_gram77_right := by decide +kernel

private def box27654_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram77_left.bind (run row27654Orientation.signs 1 0x2170))).map Grid.toRows)
private def box27654_7_gram78_run0 : Option (Grid 12) := box27654_7_gram78_run0Rows.map Grid.ofRows
private theorem box27654_7_gram78_run0_eq : (box27654_7_gram77_left.bind (run row27654Orientation.signs 1 0x2170)) = box27654_7_gram78_run0 := by decide +kernel

private theorem box27654_7_gram78_run : box27654_7_gram77_left.bind (run row27654Orientation.signs 1 0x2170) = box27654_7_gram78_run0 :=
  box27654_7_gram78_run0_eq

private def box27654_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram78_run0 0 0 1 7 (-75903928921936) false).map Grid.toRows)
private def box27654_7_gram78_left : Option (Grid 12) := box27654_7_gram78_leftRows.map Grid.ofRows
private theorem box27654_7_gram78_left_eq : splitChild? row27654Orientation.signs box27654_7_gram78_run0 0 0 1 7 (-75903928921936) false = box27654_7_gram78_left := by decide +kernel

private def box27654_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram78_run0 0 0 1 7 (-75903928921936) true).map Grid.toRows)
private def box27654_7_gram78_right : Option (Grid 12) := box27654_7_gram78_rightRows.map Grid.ofRows
private theorem box27654_7_gram78_right_eq : splitChild? row27654Orientation.signs box27654_7_gram78_run0 0 0 1 7 (-75903928921936) true = box27654_7_gram78_right := by decide +kernel

private def box27654_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram78_left.bind (run row27654Orientation.signs 32 0xb0a4b094b9839053b3829852b3528532b281b571a451b9a0a490b2703270b170a150b5409540b0a9a495a095b983925390539852b352a05285327341534132704350b5409540b287a29592539053b2815471b0715071734187213270b17021707310))).map Grid.toRows)
private def box27654_7_gram79_run0 : Option (Grid 12) := box27654_7_gram79_run0Rows.map Grid.ofRows
private theorem box27654_7_gram79_run0_eq : (box27654_7_gram78_left.bind (run row27654Orientation.signs 32 0xb0a4b094b9839053b3829852b3528532b281b571a451b9a0a490b2703270b170a150b5409540b0a9a495a095b983925390539852b352a05285327341534132704350b5409540b287a29592539053b2815471b0715071734187213270b17021707310)) = box27654_7_gram79_run0 := by decide +kernel

private def box27654_7_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram79_run0.bind (run row27654Orientation.signs 17 0xb0a4b094b9839053b3829852b3528532b281b571a451b9a0a490b2703270b170a150))).map Grid.toRows)
private def box27654_7_gram79_run32 : Option (Grid 12) := box27654_7_gram79_run32Rows.map Grid.ofRows
private theorem box27654_7_gram79_run32_eq : (box27654_7_gram79_run0.bind (run row27654Orientation.signs 17 0xb0a4b094b9839053b3829852b3528532b281b571a451b9a0a490b2703270b170a150)) = box27654_7_gram79_run32 := by decide +kernel

private theorem box27654_7_gram79_run : box27654_7_gram78_left.bind (run row27654Orientation.signs 49 0xb0a4b094b9839053b3829852b3528532b281b571a451b9a0a490b2703270b170a150b5409540b0a9a495a095b983925390539852b352a05285327341534132704350b5409540b287a29592539053b2815471b0715071734187213270b17021707310) = box27654_7_gram79_run32 :=
  run_from_eq row27654Orientation.signs 32 17 0xb0a4b094b9839053b3829852b3528532b281b571a451b9a0a490b2703270b170a150b5409540b0a9a495a095b983925390539852b352a05285327341534132704350b5409540b287a29592539053b2815471b0715071734187213270b17021707310 box27654_7_gram79_run0_eq (box27654_7_gram79_run32_eq)

def box27654_7_gram79 : Tree 12 := .close 49 0xb0a4b094b9839053b3829852b3528532b281b571a451b9a0a490b2703270b170a150b5409540b0a9a495a095b983925390539852b352a05285327341534132704350b5409540b287a29592539053b2815471b0715071734187213270b17021707310
private theorem box27654_7_gram79_checked : box27654_7_gram79.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram78_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram79_run (by decide +kernel)

private def box27654_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram78_right.bind (run row27654Orientation.signs 32 0xb0a4a094b072b281a45121b0a490b270a170a095b175a175a7b4a0b4b0a4b281a451a490b170a150b5409540b0a5a0959053a0529540a495a2959053b0719540b174905354715071))).map Grid.toRows)
private def box27654_7_gram80_run0 : Option (Grid 12) := box27654_7_gram80_run0Rows.map Grid.ofRows
private theorem box27654_7_gram80_run0_eq : (box27654_7_gram78_right.bind (run row27654Orientation.signs 32 0xb0a4a094b072b281a45121b0a490b270a170a095b175a175a7b4a0b4b0a4b281a451a490b170a150b5409540b0a5a0959053a0529540a495a2959053b0719540b174905354715071)) = box27654_7_gram80_run0 := by decide +kernel

private def box27654_7_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram80_run0.bind (run row27654Orientation.signs 4 0xb0a4a094b072b281))).map Grid.toRows)
private def box27654_7_gram80_run32 : Option (Grid 12) := box27654_7_gram80_run32Rows.map Grid.ofRows
private theorem box27654_7_gram80_run32_eq : (box27654_7_gram80_run0.bind (run row27654Orientation.signs 4 0xb0a4a094b072b281)) = box27654_7_gram80_run32 := by decide +kernel

private theorem box27654_7_gram80_run : box27654_7_gram78_right.bind (run row27654Orientation.signs 36 0xb0a4a094b072b281a45121b0a490b270a170a095b175a175a7b4a0b4b0a4b281a451a490b170a150b5409540b0a5a0959053a0529540a495a2959053b0719540b174905354715071) = box27654_7_gram80_run32 :=
  run_from_eq row27654Orientation.signs 32 4 0xb0a4a094b072b281a45121b0a490b270a170a095b175a175a7b4a0b4b0a4b281a451a490b170a150b5409540b0a5a0959053a0529540a495a2959053b0719540b174905354715071 box27654_7_gram80_run0_eq (box27654_7_gram80_run32_eq)

def box27654_7_gram80 : Tree 12 := .close 36 0xb0a4a094b072b281a45121b0a490b270a170a095b175a175a7b4a0b4b0a4b281a451a490b170a150b5409540b0a5a0959053a0529540a495a2959053b0719540b174905354715071
private theorem box27654_7_gram80_checked : box27654_7_gram80.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram78_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram80_run (by decide +kernel)

def box27654_7_gram78 : Tree 12 := .split 1 0x2170 1 7 (-75903928921936) box27654_7_gram79 box27654_7_gram80
private theorem box27654_7_gram78_checked : box27654_7_gram78.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram77_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram78_run box27654_7_gram78_left_eq box27654_7_gram78_right_eq box27654_7_gram79_checked box27654_7_gram80_checked

private def box27654_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram77_right.bind (run row27654Orientation.signs 32 0xb983b382b32198b021b0b270b170b940b930b310b0a9a095b175b9839053b38280729852b352b281b270b5409540b130b0a9a095b983925390539852b352a052b5409540b287a295925390538532b071507187213270217073207310))).map Grid.toRows)
private def box27654_7_gram81_run0 : Option (Grid 12) := box27654_7_gram81_run0Rows.map Grid.ofRows
private theorem box27654_7_gram81_run0_eq : (box27654_7_gram77_right.bind (run row27654Orientation.signs 32 0xb983b382b32198b021b0b270b170b940b930b310b0a9a095b175b9839053b38280729852b352b281b270b5409540b130b0a9a095b983925390539852b352a052b5409540b287a295925390538532b071507187213270217073207310)) = box27654_7_gram81_run0 := by decide +kernel

private def box27654_7_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram81_run0.bind (run row27654Orientation.signs 14 0xb983b382b32198b021b0b270b170b940b930b310b0a9a095b175b983))).map Grid.toRows)
private def box27654_7_gram81_run32 : Option (Grid 12) := box27654_7_gram81_run32Rows.map Grid.ofRows
private theorem box27654_7_gram81_run32_eq : (box27654_7_gram81_run0.bind (run row27654Orientation.signs 14 0xb983b382b32198b021b0b270b170b940b930b310b0a9a095b175b983)) = box27654_7_gram81_run32 := by decide +kernel

private theorem box27654_7_gram81_run : box27654_7_gram77_right.bind (run row27654Orientation.signs 46 0xb983b382b32198b021b0b270b170b940b930b310b0a9a095b175b9839053b38280729852b352b281b270b5409540b130b0a9a095b983925390539852b352a052b5409540b287a295925390538532b071507187213270217073207310) = box27654_7_gram81_run32 :=
  run_from_eq row27654Orientation.signs 32 14 0xb983b382b32198b021b0b270b170b940b930b310b0a9a095b175b9839053b38280729852b352b281b270b5409540b130b0a9a095b983925390539852b352a052b5409540b287a295925390538532b071507187213270217073207310 box27654_7_gram81_run0_eq (box27654_7_gram81_run32_eq)

def box27654_7_gram81 : Tree 12 := .close 46 0xb983b382b32198b021b0b270b170b940b930b310b0a9a095b175b9839053b38280729852b352b281b270b5409540b130b0a9a095b983925390539852b352a052b5409540b287a295925390538532b071507187213270217073207310
private theorem box27654_7_gram81_checked : box27654_7_gram81.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram77_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram81_run (by decide +kernel)

def box27654_7_gram77 : Tree 12 := .split 6 0x734143509540b17454715071 0 7 (120785130766015) box27654_7_gram78 box27654_7_gram81
private theorem box27654_7_gram77_checked : box27654_7_gram77.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram75_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram77_run box27654_7_gram77_left_eq box27654_7_gram77_right_eq box27654_7_gram78_checked box27654_7_gram81_checked

def box27654_7_gram75 : Tree 12 := .split 0 0x0 1 7 (-80116031033409) box27654_7_gram76 box27654_7_gram77
private theorem box27654_7_gram75_checked : box27654_7_gram75.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram74_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram75_run box27654_7_gram75_left_eq box27654_7_gram75_right_eq box27654_7_gram76_checked box27654_7_gram77_checked

private def box27654_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram74_right.bind (run row27654Orientation.signs 10 0xa052a2959253954090533250b5409540b0745071))).map Grid.toRows)
private def box27654_7_gram82_run0 : Option (Grid 12) := box27654_7_gram82_run0Rows.map Grid.ofRows
private theorem box27654_7_gram82_run0_eq : (box27654_7_gram74_right.bind (run row27654Orientation.signs 10 0xa052a2959253954090533250b5409540b0745071)) = box27654_7_gram82_run0 := by decide +kernel

private theorem box27654_7_gram82_run : box27654_7_gram74_right.bind (run row27654Orientation.signs 10 0xa052a2959253954090533250b5409540b0745071) = box27654_7_gram82_run0 :=
  box27654_7_gram82_run0_eq

private def box27654_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram82_run0 0 0 1 7 (-80116031033409) false).map Grid.toRows)
private def box27654_7_gram82_left : Option (Grid 12) := box27654_7_gram82_leftRows.map Grid.ofRows
private theorem box27654_7_gram82_left_eq : splitChild? row27654Orientation.signs box27654_7_gram82_run0 0 0 1 7 (-80116031033409) false = box27654_7_gram82_left := by decide +kernel

private def box27654_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram82_run0 0 0 1 7 (-80116031033409) true).map Grid.toRows)
private def box27654_7_gram82_right : Option (Grid 12) := box27654_7_gram82_rightRows.map Grid.ofRows
private theorem box27654_7_gram82_right_eq : splitChild? row27654Orientation.signs box27654_7_gram82_run0 0 0 1 7 (-80116031033409) true = box27654_7_gram82_right := by decide +kernel

private def box27654_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram82_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_7_gram83_run0 : Option (Grid 12) := box27654_7_gram83_run0Rows.map Grid.ofRows
private theorem box27654_7_gram83_run0_eq : (box27654_7_gram82_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_7_gram83_run0 := by decide +kernel

private theorem box27654_7_gram83_run : box27654_7_gram82_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_7_gram83_run0 :=
  box27654_7_gram83_run0_eq

def box27654_7_gram83 : Tree 12 := .close 1 0x7210
private theorem box27654_7_gram83_checked : box27654_7_gram83.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram82_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram83_run (by decide +kernel)

private def box27654_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram82_right.bind (run row27654Orientation.signs 31 0x90a5a0b490b4b0a4b094b9839053b3829852b3528532b281b571a451b9a0a490b270b170a45092503250a150b5409540b0a5a095b1749053547150712170))).map Grid.toRows)
private def box27654_7_gram84_run0 : Option (Grid 12) := box27654_7_gram84_run0Rows.map Grid.ofRows
private theorem box27654_7_gram84_run0_eq : (box27654_7_gram82_right.bind (run row27654Orientation.signs 31 0x90a5a0b490b4b0a4b094b9839053b3829852b3528532b281b571a451b9a0a490b270b170a45092503250a150b5409540b0a5a095b1749053547150712170)) = box27654_7_gram84_run0 := by decide +kernel

private theorem box27654_7_gram84_run : box27654_7_gram82_right.bind (run row27654Orientation.signs 31 0x90a5a0b490b4b0a4b094b9839053b3829852b3528532b281b571a451b9a0a490b270b170a45092503250a150b5409540b0a5a095b1749053547150712170) = box27654_7_gram84_run0 :=
  box27654_7_gram84_run0_eq

def box27654_7_gram84 : Tree 12 := .close 31 0x90a5a0b490b4b0a4b094b9839053b3829852b3528532b281b571a451b9a0a490b270b170a45092503250a150b5409540b0a5a095b1749053547150712170
private theorem box27654_7_gram84_checked : box27654_7_gram84.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram82_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram84_run (by decide +kernel)

def box27654_7_gram82 : Tree 12 := .split 10 0xa052a2959253954090533250b5409540b0745071 1 7 (-80116031033409) box27654_7_gram83 box27654_7_gram84
private theorem box27654_7_gram82_checked : box27654_7_gram82.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram74_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram82_run box27654_7_gram82_left_eq box27654_7_gram82_right_eq box27654_7_gram83_checked box27654_7_gram84_checked

def box27654_7_gram74 : Tree 12 := .split 1 0x5471 0 7 (126414786561086) box27654_7_gram75 box27654_7_gram82
private theorem box27654_7_gram74_checked : box27654_7_gram74.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram73_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram74_run box27654_7_gram74_left_eq box27654_7_gram74_right_eq box27654_7_gram75_checked box27654_7_gram82_checked

private def box27654_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram73_right.bind (run row27654Orientation.signs 3 0xb17454717351))).map Grid.toRows)
private def box27654_7_gram85_run0 : Option (Grid 12) := box27654_7_gram85_run0Rows.map Grid.ofRows
private theorem box27654_7_gram85_run0_eq : (box27654_7_gram73_right.bind (run row27654Orientation.signs 3 0xb17454717351)) = box27654_7_gram85_run0 := by decide +kernel

private theorem box27654_7_gram85_run : box27654_7_gram73_right.bind (run row27654Orientation.signs 3 0xb17454717351) = box27654_7_gram85_run0 :=
  box27654_7_gram85_run0_eq

private def box27654_7_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram85_run0 0 0 0 7 (126414786561086) false).map Grid.toRows)
private def box27654_7_gram85_left : Option (Grid 12) := box27654_7_gram85_leftRows.map Grid.ofRows
private theorem box27654_7_gram85_left_eq : splitChild? row27654Orientation.signs box27654_7_gram85_run0 0 0 0 7 (126414786561086) false = box27654_7_gram85_left := by decide +kernel

private def box27654_7_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram85_run0 0 0 0 7 (126414786561086) true).map Grid.toRows)
private def box27654_7_gram85_right : Option (Grid 12) := box27654_7_gram85_rightRows.map Grid.ofRows
private theorem box27654_7_gram85_right_eq : splitChild? row27654Orientation.signs box27654_7_gram85_run0 0 0 0 7 (126414786561086) true = box27654_7_gram85_right := by decide +kernel

private theorem box27654_7_gram86_run : box27654_7_gram85_left.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram85_left :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram85_left

private def box27654_7_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram85_left 0 0 1 7 (-63267622587515) false).map Grid.toRows)
private def box27654_7_gram86_left : Option (Grid 12) := box27654_7_gram86_leftRows.map Grid.ofRows
private theorem box27654_7_gram86_left_eq : splitChild? row27654Orientation.signs box27654_7_gram85_left 0 0 1 7 (-63267622587515) false = box27654_7_gram86_left := by decide +kernel

private def box27654_7_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram85_left 0 0 1 7 (-63267622587515) true).map Grid.toRows)
private def box27654_7_gram86_right : Option (Grid 12) := box27654_7_gram86_rightRows.map Grid.ofRows
private theorem box27654_7_gram86_right_eq : splitChild? row27654Orientation.signs box27654_7_gram85_left 0 0 1 7 (-63267622587515) true = box27654_7_gram86_right := by decide +kernel

private def box27654_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram86_left.bind (run row27654Orientation.signs 7 0x9540905343509540a47554715071))).map Grid.toRows)
private def box27654_7_gram87_run0 : Option (Grid 12) := box27654_7_gram87_run0Rows.map Grid.ofRows
private theorem box27654_7_gram87_run0_eq : (box27654_7_gram86_left.bind (run row27654Orientation.signs 7 0x9540905343509540a47554715071)) = box27654_7_gram87_run0 := by decide +kernel

private theorem box27654_7_gram87_run : box27654_7_gram86_left.bind (run row27654Orientation.signs 7 0x9540905343509540a47554715071) = box27654_7_gram87_run0 :=
  box27654_7_gram87_run0_eq

private def box27654_7_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram87_run0 0 0 0 7 (120785130766015) false).map Grid.toRows)
private def box27654_7_gram87_left : Option (Grid 12) := box27654_7_gram87_leftRows.map Grid.ofRows
private theorem box27654_7_gram87_left_eq : splitChild? row27654Orientation.signs box27654_7_gram87_run0 0 0 0 7 (120785130766015) false = box27654_7_gram87_left := by decide +kernel

private def box27654_7_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram87_run0 0 0 0 7 (120785130766015) true).map Grid.toRows)
private def box27654_7_gram87_right : Option (Grid 12) := box27654_7_gram87_rightRows.map Grid.ofRows
private theorem box27654_7_gram87_right_eq : splitChild? row27654Orientation.signs box27654_7_gram87_run0 0 0 0 7 (120785130766015) true = box27654_7_gram87_right := by decide +kernel

private theorem box27654_7_gram88_run : box27654_7_gram87_left.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram87_left :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram87_left

private def box27654_7_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram87_left 0 0 1 7 (-67479724698989) false).map Grid.toRows)
private def box27654_7_gram88_left : Option (Grid 12) := box27654_7_gram88_leftRows.map Grid.ofRows
private theorem box27654_7_gram88_left_eq : splitChild? row27654Orientation.signs box27654_7_gram87_left 0 0 1 7 (-67479724698989) false = box27654_7_gram88_left := by decide +kernel

private def box27654_7_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram87_left 0 0 1 7 (-67479724698989) true).map Grid.toRows)
private def box27654_7_gram88_right : Option (Grid 12) := box27654_7_gram88_rightRows.map Grid.ofRows
private theorem box27654_7_gram88_right_eq : splitChild? row27654Orientation.signs box27654_7_gram87_left 0 0 1 7 (-67479724698989) true = box27654_7_gram88_right := by decide +kernel

private def box27654_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram88_left.bind (run row27654Orientation.signs 14 0xa095a0b49053b072a052b2812170215095405310507450714071b170))).map Grid.toRows)
private def box27654_7_gram89_run0 : Option (Grid 12) := box27654_7_gram89_run0Rows.map Grid.ofRows
private theorem box27654_7_gram89_run0_eq : (box27654_7_gram88_left.bind (run row27654Orientation.signs 14 0xa095a0b49053b072a052b2812170215095405310507450714071b170)) = box27654_7_gram89_run0 := by decide +kernel

private theorem box27654_7_gram89_run : box27654_7_gram88_left.bind (run row27654Orientation.signs 14 0xa095a0b49053b072a052b2812170215095405310507450714071b170) = box27654_7_gram89_run0 :=
  box27654_7_gram89_run0_eq

def box27654_7_gram89 : Tree 12 := .close 14 0xa095a0b49053b072a052b2812170215095405310507450714071b170
private theorem box27654_7_gram89_checked : box27654_7_gram89.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram88_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram89_run (by decide +kernel)

private def box27654_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram88_right.bind (run row27654Orientation.signs 12 0x80b4b084b0748493b0738073985285328432437132707310))).map Grid.toRows)
private def box27654_7_gram90_run0 : Option (Grid 12) := box27654_7_gram90_run0Rows.map Grid.ofRows
private theorem box27654_7_gram90_run0_eq : (box27654_7_gram88_right.bind (run row27654Orientation.signs 12 0x80b4b084b0748493b0738073985285328432437132707310)) = box27654_7_gram90_run0 := by decide +kernel

private theorem box27654_7_gram90_run : box27654_7_gram88_right.bind (run row27654Orientation.signs 12 0x80b4b084b0748493b0738073985285328432437132707310) = box27654_7_gram90_run0 :=
  box27654_7_gram90_run0_eq

def box27654_7_gram90 : Tree 12 := .close 12 0x80b4b084b0748493b0738073985285328432437132707310
private theorem box27654_7_gram90_checked : box27654_7_gram90.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram88_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram90_run (by decide +kernel)

def box27654_7_gram88 : Tree 12 := .split 0 0x0 1 7 (-67479724698989) box27654_7_gram89 box27654_7_gram90
private theorem box27654_7_gram88_checked : box27654_7_gram88.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram87_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram88_run box27654_7_gram88_left_eq box27654_7_gram88_right_eq box27654_7_gram89_checked box27654_7_gram90_checked

private def box27654_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram87_right.bind (run row27654Orientation.signs 32 0x90b4b0a4b983b382a45198b0a490b2703250a150b940b930b310b0a950b7a095b175a175a7b4a0b4b0a4b9839053b382b07280729852b352b281a451a490b270b170a150b5409540b0a9a095b98390539852b352a0529540a29592539053b5a2853232509540b287a295b07490535071872132702170))).map Grid.toRows)
private def box27654_7_gram91_run0 : Option (Grid 12) := box27654_7_gram91_run0Rows.map Grid.ofRows
private theorem box27654_7_gram91_run0_eq : (box27654_7_gram87_right.bind (run row27654Orientation.signs 32 0x90b4b0a4b983b382a45198b0a490b2703250a150b940b930b310b0a950b7a095b175a175a7b4a0b4b0a4b9839053b382b07280729852b352b281a451a490b270b170a150b5409540b0a9a095b98390539852b352a0529540a29592539053b5a2853232509540b287a295b07490535071872132702170)) = box27654_7_gram91_run0 := by decide +kernel

private def box27654_7_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram91_run0.bind (run row27654Orientation.signs 27 0x90b4b0a4b983b382a45198b0a490b2703250a150b940b930b310b0a950b7a095b175a175a7b4a0b4b0a4b9839053b382b07280729852))).map Grid.toRows)
private def box27654_7_gram91_run32 : Option (Grid 12) := box27654_7_gram91_run32Rows.map Grid.ofRows
private theorem box27654_7_gram91_run32_eq : (box27654_7_gram91_run0.bind (run row27654Orientation.signs 27 0x90b4b0a4b983b382a45198b0a490b2703250a150b940b930b310b0a950b7a095b175a175a7b4a0b4b0a4b9839053b382b07280729852)) = box27654_7_gram91_run32 := by decide +kernel

private theorem box27654_7_gram91_run : box27654_7_gram87_right.bind (run row27654Orientation.signs 59 0x90b4b0a4b983b382a45198b0a490b2703250a150b940b930b310b0a950b7a095b175a175a7b4a0b4b0a4b9839053b382b07280729852b352b281a451a490b270b170a150b5409540b0a9a095b98390539852b352a0529540a29592539053b5a2853232509540b287a295b07490535071872132702170) = box27654_7_gram91_run32 :=
  run_from_eq row27654Orientation.signs 32 27 0x90b4b0a4b983b382a45198b0a490b2703250a150b940b930b310b0a950b7a095b175a175a7b4a0b4b0a4b9839053b382b07280729852b352b281a451a490b270b170a150b5409540b0a9a095b98390539852b352a0529540a29592539053b5a2853232509540b287a295b07490535071872132702170 box27654_7_gram91_run0_eq (box27654_7_gram91_run32_eq)

def box27654_7_gram91 : Tree 12 := .close 59 0x90b4b0a4b983b382a45198b0a490b2703250a150b940b930b310b0a950b7a095b175a175a7b4a0b4b0a4b9839053b382b07280729852b352b281a451a490b270b170a150b5409540b0a9a095b98390539852b352a0529540a29592539053b5a2853232509540b287a295b07490535071872132702170
private theorem box27654_7_gram91_checked : box27654_7_gram91.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram87_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram91_run (by decide +kernel)

def box27654_7_gram87 : Tree 12 := .split 7 0x9540905343509540a47554715071 0 7 (120785130766015) box27654_7_gram88 box27654_7_gram91
private theorem box27654_7_gram87_checked : box27654_7_gram87.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram86_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram87_run box27654_7_gram87_left_eq box27654_7_gram87_right_eq box27654_7_gram88_checked box27654_7_gram91_checked

private def box27654_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram86_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_7_gram92_run0 : Option (Grid 12) := box27654_7_gram92_run0Rows.map Grid.ofRows
private theorem box27654_7_gram92_run0_eq : (box27654_7_gram86_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_7_gram92_run0 := by decide +kernel

private theorem box27654_7_gram92_run : box27654_7_gram86_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_7_gram92_run0 :=
  box27654_7_gram92_run0_eq

def box27654_7_gram92 : Tree 12 := .close 1 0x5471
private theorem box27654_7_gram92_checked : box27654_7_gram92.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram86_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram92_run (by decide +kernel)

def box27654_7_gram86 : Tree 12 := .split 0 0x0 1 7 (-63267622587515) box27654_7_gram87 box27654_7_gram92
private theorem box27654_7_gram86_checked : box27654_7_gram86.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram85_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram86_run box27654_7_gram86_left_eq box27654_7_gram86_right_eq box27654_7_gram87_checked box27654_7_gram92_checked

private def box27654_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram85_right.bind (run row27654Orientation.signs 10 0xa0529540a495a295925390533250954050713270))).map Grid.toRows)
private def box27654_7_gram93_run0 : Option (Grid 12) := box27654_7_gram93_run0Rows.map Grid.ofRows
private theorem box27654_7_gram93_run0_eq : (box27654_7_gram85_right.bind (run row27654Orientation.signs 10 0xa0529540a495a295925390533250954050713270)) = box27654_7_gram93_run0 := by decide +kernel

private theorem box27654_7_gram93_run : box27654_7_gram85_right.bind (run row27654Orientation.signs 10 0xa0529540a495a295925390533250954050713270) = box27654_7_gram93_run0 :=
  box27654_7_gram93_run0_eq

private def box27654_7_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram93_run0 0 0 1 7 (-63267622587515) false).map Grid.toRows)
private def box27654_7_gram93_left : Option (Grid 12) := box27654_7_gram93_leftRows.map Grid.ofRows
private theorem box27654_7_gram93_left_eq : splitChild? row27654Orientation.signs box27654_7_gram93_run0 0 0 1 7 (-63267622587515) false = box27654_7_gram93_left := by decide +kernel

private def box27654_7_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram93_run0 0 0 1 7 (-63267622587515) true).map Grid.toRows)
private def box27654_7_gram93_right : Option (Grid 12) := box27654_7_gram93_rightRows.map Grid.ofRows
private theorem box27654_7_gram93_right_eq : splitChild? row27654Orientation.signs box27654_7_gram93_run0 0 0 1 7 (-63267622587515) true = box27654_7_gram93_right := by decide +kernel

private def box27654_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram93_left.bind (run row27654Orientation.signs 25 0xa451a490a15050a940a9a095a475a175a7b4a0b49053b072b281a751a451a490b170a1509540b0a9a0959053547150712170))).map Grid.toRows)
private def box27654_7_gram94_run0 : Option (Grid 12) := box27654_7_gram94_run0Rows.map Grid.ofRows
private theorem box27654_7_gram94_run0_eq : (box27654_7_gram93_left.bind (run row27654Orientation.signs 25 0xa451a490a15050a940a9a095a475a175a7b4a0b49053b072b281a751a451a490b170a1509540b0a9a0959053547150712170)) = box27654_7_gram94_run0 := by decide +kernel

private theorem box27654_7_gram94_run : box27654_7_gram93_left.bind (run row27654Orientation.signs 25 0xa451a490a15050a940a9a095a475a175a7b4a0b49053b072b281a751a451a490b170a1509540b0a9a0959053547150712170) = box27654_7_gram94_run0 :=
  box27654_7_gram94_run0_eq

def box27654_7_gram94 : Tree 12 := .close 25 0xa451a490a15050a940a9a095a475a175a7b4a0b49053b072b281a751a451a490b170a1509540b0a9a0959053547150712170
private theorem box27654_7_gram94_checked : box27654_7_gram94.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram93_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram94_run (by decide +kernel)

private def box27654_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram93_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_7_gram95_run0 : Option (Grid 12) := box27654_7_gram95_run0Rows.map Grid.ofRows
private theorem box27654_7_gram95_run0_eq : (box27654_7_gram93_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_7_gram95_run0 := by decide +kernel

private theorem box27654_7_gram95_run : box27654_7_gram93_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_7_gram95_run0 :=
  box27654_7_gram95_run0_eq

def box27654_7_gram95 : Tree 12 := .close 1 0x5471
private theorem box27654_7_gram95_checked : box27654_7_gram95.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram93_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram95_run (by decide +kernel)

def box27654_7_gram93 : Tree 12 := .split 10 0xa0529540a495a295925390533250954050713270 1 7 (-63267622587515) box27654_7_gram94 box27654_7_gram95
private theorem box27654_7_gram93_checked : box27654_7_gram93.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram85_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram93_run box27654_7_gram93_left_eq box27654_7_gram93_right_eq box27654_7_gram94_checked box27654_7_gram95_checked

def box27654_7_gram85 : Tree 12 := .split 3 0xb17454717351 0 7 (126414786561086) box27654_7_gram86 box27654_7_gram93
private theorem box27654_7_gram85_checked : box27654_7_gram85.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram73_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram85_run box27654_7_gram85_left_eq box27654_7_gram85_right_eq box27654_7_gram86_checked box27654_7_gram93_checked

def box27654_7_gram73 : Tree 12 := .split 0 0x0 1 7 (-71691826810462) box27654_7_gram74 box27654_7_gram85
private theorem box27654_7_gram73_checked : box27654_7_gram73.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram72_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram73_run box27654_7_gram73_left_eq box27654_7_gram73_right_eq box27654_7_gram74_checked box27654_7_gram85_checked

private def box27654_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram72_right.bind (run row27654Orientation.signs 1 0xb074))).map Grid.toRows)
private def box27654_7_gram96_run0 : Option (Grid 12) := box27654_7_gram96_run0Rows.map Grid.ofRows
private theorem box27654_7_gram96_run0_eq : (box27654_7_gram72_right.bind (run row27654Orientation.signs 1 0xb074)) = box27654_7_gram96_run0 := by decide +kernel

private theorem box27654_7_gram96_run : box27654_7_gram72_right.bind (run row27654Orientation.signs 1 0xb074) = box27654_7_gram96_run0 :=
  box27654_7_gram96_run0_eq

private def box27654_7_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram96_run0 0 0 1 7 (-71691826810462) false).map Grid.toRows)
private def box27654_7_gram96_left : Option (Grid 12) := box27654_7_gram96_leftRows.map Grid.ofRows
private theorem box27654_7_gram96_left_eq : splitChild? row27654Orientation.signs box27654_7_gram96_run0 0 0 1 7 (-71691826810462) false = box27654_7_gram96_left := by decide +kernel

private def box27654_7_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram96_run0 0 0 1 7 (-71691826810462) true).map Grid.toRows)
private def box27654_7_gram96_right : Option (Grid 12) := box27654_7_gram96_rightRows.map Grid.ofRows
private theorem box27654_7_gram96_right_eq : splitChild? row27654Orientation.signs box27654_7_gram96_run0 0 0 1 7 (-71691826810462) true = box27654_7_gram96_right := by decide +kernel

private def box27654_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram96_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_7_gram97_run0 : Option (Grid 12) := box27654_7_gram97_run0Rows.map Grid.ofRows
private theorem box27654_7_gram97_run0_eq : (box27654_7_gram96_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_7_gram97_run0 := by decide +kernel

private theorem box27654_7_gram97_run : box27654_7_gram96_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_7_gram97_run0 :=
  box27654_7_gram97_run0_eq

def box27654_7_gram97 : Tree 12 := .close 1 0x7210
private theorem box27654_7_gram97_checked : box27654_7_gram97.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram96_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram97_run (by decide +kernel)

private def box27654_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram96_right.bind (run row27654Orientation.signs 6 0x10baa0959053954054715071))).map Grid.toRows)
private def box27654_7_gram98_run0 : Option (Grid 12) := box27654_7_gram98_run0Rows.map Grid.ofRows
private theorem box27654_7_gram98_run0_eq : (box27654_7_gram96_right.bind (run row27654Orientation.signs 6 0x10baa0959053954054715071)) = box27654_7_gram98_run0 := by decide +kernel

private theorem box27654_7_gram98_run : box27654_7_gram96_right.bind (run row27654Orientation.signs 6 0x10baa0959053954054715071) = box27654_7_gram98_run0 :=
  box27654_7_gram98_run0_eq

def box27654_7_gram98 : Tree 12 := .close 6 0x10baa0959053954054715071
private theorem box27654_7_gram98_checked : box27654_7_gram98.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram96_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram98_run (by decide +kernel)

def box27654_7_gram96 : Tree 12 := .split 1 0xb074 1 7 (-71691826810462) box27654_7_gram97 box27654_7_gram98
private theorem box27654_7_gram96_checked : box27654_7_gram96.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram72_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram96_run box27654_7_gram96_left_eq box27654_7_gram96_right_eq box27654_7_gram97_checked box27654_7_gram98_checked

def box27654_7_gram72 : Tree 12 := .split 0 0x0 0 7 (137674098151228) box27654_7_gram73 box27654_7_gram96
private theorem box27654_7_gram72_checked : box27654_7_gram72.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram71_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram72_run box27654_7_gram72_left_eq box27654_7_gram72_right_eq box27654_7_gram73_checked box27654_7_gram96_checked

private def box27654_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram71_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_7_gram99_run0 : Option (Grid 12) := box27654_7_gram99_run0Rows.map Grid.ofRows
private theorem box27654_7_gram99_run0_eq : (box27654_7_gram71_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_7_gram99_run0 := by decide +kernel

private theorem box27654_7_gram99_run : box27654_7_gram71_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_7_gram99_run0 :=
  box27654_7_gram99_run0_eq

def box27654_7_gram99 : Tree 12 := .close 1 0x5471
private theorem box27654_7_gram99_checked : box27654_7_gram99.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram71_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram99_run (by decide +kernel)

def box27654_7_gram71 : Tree 12 := .split 0 0x0 1 7 (-54843418364568) box27654_7_gram72 box27654_7_gram99
private theorem box27654_7_gram71_checked : box27654_7_gram71.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram70_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram71_run box27654_7_gram71_left_eq box27654_7_gram71_right_eq box27654_7_gram72_checked box27654_7_gram99_checked

private def box27654_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram70_right.bind (run row27654Orientation.signs 1 0x5470))).map Grid.toRows)
private def box27654_7_gram100_run0 : Option (Grid 12) := box27654_7_gram100_run0Rows.map Grid.ofRows
private theorem box27654_7_gram100_run0_eq : (box27654_7_gram70_right.bind (run row27654Orientation.signs 1 0x5470)) = box27654_7_gram100_run0 := by decide +kernel

private theorem box27654_7_gram100_run : box27654_7_gram70_right.bind (run row27654Orientation.signs 1 0x5470) = box27654_7_gram100_run0 :=
  box27654_7_gram100_run0_eq

def box27654_7_gram100 : Tree 12 := .close 1 0x5470
private theorem box27654_7_gram100_checked : box27654_7_gram100.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram70_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram100_run (by decide +kernel)

def box27654_7_gram70 : Tree 12 := .split 1 0xb174 0 7 (160192721331511) box27654_7_gram71 box27654_7_gram100
private theorem box27654_7_gram70_checked : box27654_7_gram70.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram60_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram70_run box27654_7_gram70_left_eq box27654_7_gram70_right_eq box27654_7_gram71_checked box27654_7_gram100_checked

def box27654_7_gram60 : Tree 12 := .split 0 0x0 1 7 (-88540235256356) box27654_7_gram61 box27654_7_gram70
theorem box27654_7_gram60_checked : box27654_7_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram60_run box27654_7_gram60_left_eq box27654_7_gram60_right_eq box27654_7_gram61_checked box27654_7_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
