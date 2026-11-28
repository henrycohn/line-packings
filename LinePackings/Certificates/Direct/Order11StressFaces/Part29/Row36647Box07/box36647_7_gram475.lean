module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram415_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_7_gram475_run0 : Option (Grid 11) := box36647_7_gram475_run0Rows.map Grid.ofRows
private theorem box36647_7_gram475_run0_eq : (box36647_7_gram415_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_7_gram475_run0 := by decide +kernel

private theorem box36647_7_gram475_run : box36647_7_gram415_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_7_gram475_run0 :=
  box36647_7_gram475_run0_eq

private def box36647_7_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram475_run0 0 0 5 6 (45600282120599) false).map Grid.toRows)
private def box36647_7_gram475_left : Option (Grid 11) := box36647_7_gram475_leftRows.map Grid.ofRows
private theorem box36647_7_gram475_left_eq : splitChild? row36647Orientation.signs box36647_7_gram475_run0 0 0 5 6 (45600282120599) false = box36647_7_gram475_left := by decide +kernel

private def box36647_7_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram475_run0 0 0 5 6 (45600282120599) true).map Grid.toRows)
private def box36647_7_gram475_right : Option (Grid 11) := box36647_7_gram475_rightRows.map Grid.ofRows
private theorem box36647_7_gram475_right_eq : splitChild? row36647Orientation.signs box36647_7_gram475_run0 0 0 5 6 (45600282120599) true = box36647_7_gram475_right := by decide +kernel

private def box36647_7_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram475_left.bind (run row36647Orientation.signs 8 0x619491646154546161949154546161946451654161a5))).map Grid.toRows)
private def box36647_7_gram476_run0 : Option (Grid 11) := box36647_7_gram476_run0Rows.map Grid.ofRows
private theorem box36647_7_gram476_run0_eq : (box36647_7_gram475_left.bind (run row36647Orientation.signs 8 0x619491646154546161949154546161946451654161a5)) = box36647_7_gram476_run0 := by decide +kernel

private def box36647_7_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram476_run0.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_7_gram476_run8 : Option (Grid 11) := box36647_7_gram476_run8Rows.map Grid.ofRows
private theorem box36647_7_gram476_run8_eq : (box36647_7_gram476_run0.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_7_gram476_run8 := by decide +kernel

private theorem box36647_7_gram476_run : box36647_7_gram475_left.bind (run row36647Orientation.signs 11 0x619491646154546161949154546161946451654161a5) = box36647_7_gram476_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x619491646154546161949154546161946451654161a5 box36647_7_gram476_run0_eq (box36647_7_gram476_run8_eq)

def box36647_7_gram476 : Tree 11 := .close 11 0x619491646154546161949154546161946451654161a5
private theorem box36647_7_gram476_checked : box36647_7_gram476.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram475_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram476_run (by decide +kernel)

private def box36647_7_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram475_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_7_gram477_run0 : Option (Grid 11) := box36647_7_gram477_run0Rows.map Grid.ofRows
private theorem box36647_7_gram477_run0_eq : (box36647_7_gram475_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_7_gram477_run0 := by decide +kernel

private theorem box36647_7_gram477_run : box36647_7_gram475_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_7_gram477_run0 :=
  box36647_7_gram477_run0_eq

private def box36647_7_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram477_run0 0 0 4 5 (121628468289456) false).map Grid.toRows)
private def box36647_7_gram477_left : Option (Grid 11) := box36647_7_gram477_leftRows.map Grid.ofRows
private theorem box36647_7_gram477_left_eq : splitChild? row36647Orientation.signs box36647_7_gram477_run0 0 0 4 5 (121628468289456) false = box36647_7_gram477_left := by decide +kernel

private def box36647_7_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram477_run0 0 0 4 5 (121628468289456) true).map Grid.toRows)
private def box36647_7_gram477_right : Option (Grid 11) := box36647_7_gram477_rightRows.map Grid.ofRows
private theorem box36647_7_gram477_right_eq : splitChild? row36647Orientation.signs box36647_7_gram477_run0 0 0 4 5 (121628468289456) true = box36647_7_gram477_right := by decide +kernel

private def box36647_7_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram477_left.bind (run row36647Orientation.signs 7 0x425121a6615242a621a661949154))).map Grid.toRows)
private def box36647_7_gram478_run0 : Option (Grid 11) := box36647_7_gram478_run0Rows.map Grid.ofRows
private theorem box36647_7_gram478_run0_eq : (box36647_7_gram477_left.bind (run row36647Orientation.signs 7 0x425121a6615242a621a661949154)) = box36647_7_gram478_run0 := by decide +kernel

private theorem box36647_7_gram478_run : box36647_7_gram477_left.bind (run row36647Orientation.signs 7 0x425121a6615242a621a661949154) = box36647_7_gram478_run0 :=
  box36647_7_gram478_run0_eq

private def box36647_7_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram478_run0 0 0 4 6 (-121628468289458) false).map Grid.toRows)
private def box36647_7_gram478_left : Option (Grid 11) := box36647_7_gram478_leftRows.map Grid.ofRows
private theorem box36647_7_gram478_left_eq : splitChild? row36647Orientation.signs box36647_7_gram478_run0 0 0 4 6 (-121628468289458) false = box36647_7_gram478_left := by decide +kernel

private def box36647_7_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram478_run0 0 0 4 6 (-121628468289458) true).map Grid.toRows)
private def box36647_7_gram478_right : Option (Grid 11) := box36647_7_gram478_rightRows.map Grid.ofRows
private theorem box36647_7_gram478_right_eq : splitChild? row36647Orientation.signs box36647_7_gram478_run0 0 0 4 6 (-121628468289458) true = box36647_7_gram478_right := by decide +kernel

private def box36647_7_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram478_left.bind (run row36647Orientation.signs 3 0x546265424265))).map Grid.toRows)
private def box36647_7_gram479_run0 : Option (Grid 11) := box36647_7_gram479_run0Rows.map Grid.ofRows
private theorem box36647_7_gram479_run0_eq : (box36647_7_gram478_left.bind (run row36647Orientation.signs 3 0x546265424265)) = box36647_7_gram479_run0 := by decide +kernel

private theorem box36647_7_gram479_run : box36647_7_gram478_left.bind (run row36647Orientation.signs 3 0x546265424265) = box36647_7_gram479_run0 :=
  box36647_7_gram479_run0_eq

def box36647_7_gram479 : Tree 11 := .close 3 0x546265424265
private theorem box36647_7_gram479_checked : box36647_7_gram479.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram478_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram479_run (by decide +kernel)

private def box36647_7_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram478_right.bind (run row36647Orientation.signs 3 0x546264526542))).map Grid.toRows)
private def box36647_7_gram480_run0 : Option (Grid 11) := box36647_7_gram480_run0Rows.map Grid.ofRows
private theorem box36647_7_gram480_run0_eq : (box36647_7_gram478_right.bind (run row36647Orientation.signs 3 0x546264526542)) = box36647_7_gram480_run0 := by decide +kernel

private theorem box36647_7_gram480_run : box36647_7_gram478_right.bind (run row36647Orientation.signs 3 0x546264526542) = box36647_7_gram480_run0 :=
  box36647_7_gram480_run0_eq

def box36647_7_gram480 : Tree 11 := .close 3 0x546264526542
private theorem box36647_7_gram480_checked : box36647_7_gram480.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram478_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram480_run (by decide +kernel)

def box36647_7_gram478 : Tree 11 := .split 7 0x425121a6615242a621a661949154 4 6 (-121628468289458) box36647_7_gram479 box36647_7_gram480
private theorem box36647_7_gram478_checked : box36647_7_gram478.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram477_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram478_run box36647_7_gram478_left_eq box36647_7_gram478_right_eq box36647_7_gram479_checked box36647_7_gram480_checked

private def box36647_7_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram477_right.bind (run row36647Orientation.signs 8 0x6452654242512154425121a6615242a621a661949154a451))).map Grid.toRows)
private def box36647_7_gram481_run0 : Option (Grid 11) := box36647_7_gram481_run0Rows.map Grid.ofRows
private theorem box36647_7_gram481_run0_eq : (box36647_7_gram477_right.bind (run row36647Orientation.signs 8 0x6452654242512154425121a6615242a621a661949154a451)) = box36647_7_gram481_run0 := by decide +kernel

private def box36647_7_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram481_run0.bind (run row36647Orientation.signs 4 0x6452654242512154))).map Grid.toRows)
private def box36647_7_gram481_run8 : Option (Grid 11) := box36647_7_gram481_run8Rows.map Grid.ofRows
private theorem box36647_7_gram481_run8_eq : (box36647_7_gram481_run0.bind (run row36647Orientation.signs 4 0x6452654242512154)) = box36647_7_gram481_run8 := by decide +kernel

private theorem box36647_7_gram481_run : box36647_7_gram477_right.bind (run row36647Orientation.signs 12 0x6452654242512154425121a6615242a621a661949154a451) = box36647_7_gram481_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x6452654242512154425121a6615242a621a661949154a451 box36647_7_gram481_run0_eq (box36647_7_gram481_run8_eq)

def box36647_7_gram481 : Tree 11 := .close 12 0x6452654242512154425121a6615242a621a661949154a451
private theorem box36647_7_gram481_checked : box36647_7_gram481.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram477_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram481_run (by decide +kernel)

def box36647_7_gram477 : Tree 11 := .split 1 0xa265 4 5 (121628468289456) box36647_7_gram478 box36647_7_gram481
private theorem box36647_7_gram477_checked : box36647_7_gram477.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram475_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram477_run box36647_7_gram477_left_eq box36647_7_gram477_right_eq box36647_7_gram478_checked box36647_7_gram481_checked

def box36647_7_gram475 : Tree 11 := .split 1 0x6194 5 6 (45600282120599) box36647_7_gram476 box36647_7_gram477
theorem box36647_7_gram475_checked : box36647_7_gram475.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram415_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram475_run box36647_7_gram475_left_eq box36647_7_gram475_right_eq box36647_7_gram476_checked box36647_7_gram477_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
