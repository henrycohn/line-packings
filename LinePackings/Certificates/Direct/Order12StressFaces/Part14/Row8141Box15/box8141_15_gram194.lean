module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram92_right.bind (run row8141Orientation.signs 3 0x76b951949174))).map Grid.toRows)
private def box8141_15_gram194_run0 : Option (Grid 12) := box8141_15_gram194_run0Rows.map Grid.ofRows
private theorem box8141_15_gram194_run0_eq : (box8141_15_gram92_right.bind (run row8141Orientation.signs 3 0x76b951949174)) = box8141_15_gram194_run0 := by decide +kernel

private theorem box8141_15_gram194_run : box8141_15_gram92_right.bind (run row8141Orientation.signs 3 0x76b951949174) = box8141_15_gram194_run0 :=
  box8141_15_gram194_run0_eq

private def box8141_15_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram194_run0 0 0 1 7 (97805180996683) false).map Grid.toRows)
private def box8141_15_gram194_left : Option (Grid 12) := box8141_15_gram194_leftRows.map Grid.ofRows
private theorem box8141_15_gram194_left_eq : splitChild? row8141Orientation.signs box8141_15_gram194_run0 0 0 1 7 (97805180996683) false = box8141_15_gram194_left := by decide +kernel

private def box8141_15_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram194_run0 0 0 1 7 (97805180996683) true).map Grid.toRows)
private def box8141_15_gram194_right : Option (Grid 12) := box8141_15_gram194_rightRows.map Grid.ofRows
private theorem box8141_15_gram194_right_eq : splitChild? row8141Orientation.signs box8141_15_gram194_run0 0 0 1 7 (97805180996683) true = box8141_15_gram194_right := by decide +kernel

private def box8141_15_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram194_left.bind (run row8141Orientation.signs 6 0x96b7b19751b891b7b1977031))).map Grid.toRows)
private def box8141_15_gram195_run0 : Option (Grid 12) := box8141_15_gram195_run0Rows.map Grid.ofRows
private theorem box8141_15_gram195_run0_eq : (box8141_15_gram194_left.bind (run row8141Orientation.signs 6 0x96b7b19751b891b7b1977031)) = box8141_15_gram195_run0 := by decide +kernel

private theorem box8141_15_gram195_run : box8141_15_gram194_left.bind (run row8141Orientation.signs 6 0x96b7b19751b891b7b1977031) = box8141_15_gram195_run0 :=
  box8141_15_gram195_run0_eq

private def box8141_15_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram195_run0 0 0 1 9 (140275924284363) false).map Grid.toRows)
private def box8141_15_gram195_left : Option (Grid 12) := box8141_15_gram195_leftRows.map Grid.ofRows
private theorem box8141_15_gram195_left_eq : splitChild? row8141Orientation.signs box8141_15_gram195_run0 0 0 1 9 (140275924284363) false = box8141_15_gram195_left := by decide +kernel

private def box8141_15_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram195_run0 0 0 1 9 (140275924284363) true).map Grid.toRows)
private def box8141_15_gram195_right : Option (Grid 12) := box8141_15_gram195_rightRows.map Grid.ofRows
private theorem box8141_15_gram195_right_eq : splitChild? row8141Orientation.signs box8141_15_gram195_run0 0 0 1 9 (140275924284363) true = box8141_15_gram195_right := by decide +kernel

private def box8141_15_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram195_left.bind (run row8141Orientation.signs 6 0x519050915190619496b19071))).map Grid.toRows)
private def box8141_15_gram196_run0 : Option (Grid 12) := box8141_15_gram196_run0Rows.map Grid.ofRows
private theorem box8141_15_gram196_run0_eq : (box8141_15_gram195_left.bind (run row8141Orientation.signs 6 0x519050915190619496b19071)) = box8141_15_gram196_run0 := by decide +kernel

private theorem box8141_15_gram196_run : box8141_15_gram195_left.bind (run row8141Orientation.signs 6 0x519050915190619496b19071) = box8141_15_gram196_run0 :=
  box8141_15_gram196_run0_eq

private def box8141_15_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram196_run0 0 0 1 7 (86556107797566) false).map Grid.toRows)
private def box8141_15_gram196_left : Option (Grid 12) := box8141_15_gram196_leftRows.map Grid.ofRows
private theorem box8141_15_gram196_left_eq : splitChild? row8141Orientation.signs box8141_15_gram196_run0 0 0 1 7 (86556107797566) false = box8141_15_gram196_left := by decide +kernel

private def box8141_15_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram196_run0 0 0 1 7 (86556107797566) true).map Grid.toRows)
private def box8141_15_gram196_right : Option (Grid 12) := box8141_15_gram196_rightRows.map Grid.ofRows
private theorem box8141_15_gram196_right_eq : splitChild? row8141Orientation.signs box8141_15_gram196_run0 0 0 1 7 (86556107797566) true = box8141_15_gram196_right := by decide +kernel

private def box8141_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram196_left.bind (run row8141Orientation.signs 24 0x605265b150916071519051baa1b88197a1b561948764506296b176b165b150916071519051b8b19776b1509190717031))).map Grid.toRows)
private def box8141_15_gram197_run0 : Option (Grid 12) := box8141_15_gram197_run0Rows.map Grid.ofRows
private theorem box8141_15_gram197_run0_eq : (box8141_15_gram196_left.bind (run row8141Orientation.signs 24 0x605265b150916071519051baa1b88197a1b561948764506296b176b165b150916071519051b8b19776b1509190717031)) = box8141_15_gram197_run0 := by decide +kernel

private theorem box8141_15_gram197_run : box8141_15_gram196_left.bind (run row8141Orientation.signs 24 0x605265b150916071519051baa1b88197a1b561948764506296b176b165b150916071519051b8b19776b1509190717031) = box8141_15_gram197_run0 :=
  box8141_15_gram197_run0_eq

def box8141_15_gram197 : Tree 12 := .close 24 0x605265b150916071519051baa1b88197a1b561948764506296b176b165b150916071519051b8b19776b1509190717031
private theorem box8141_15_gram197_checked : box8141_15_gram197.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram196_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram197_run (by decide +kernel)

private def box8141_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram196_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_15_gram198_run0 : Option (Grid 12) := box8141_15_gram198_run0Rows.map Grid.ofRows
private theorem box8141_15_gram198_run0_eq : (box8141_15_gram196_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_15_gram198_run0 := by decide +kernel

private theorem box8141_15_gram198_run : box8141_15_gram196_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_15_gram198_run0 :=
  box8141_15_gram198_run0_eq

def box8141_15_gram198 : Tree 12 := .close 1 0x9071
private theorem box8141_15_gram198_checked : box8141_15_gram198.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram196_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram198_run (by decide +kernel)

def box8141_15_gram196 : Tree 12 := .split 6 0x519050915190619496b19071 1 7 (86556107797566) box8141_15_gram197 box8141_15_gram198
private theorem box8141_15_gram196_checked : box8141_15_gram196.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram195_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram196_run box8141_15_gram196_left_eq box8141_15_gram196_right_eq box8141_15_gram197_checked box8141_15_gram198_checked

private def box8141_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram195_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_15_gram199_run0 : Option (Grid 12) := box8141_15_gram199_run0Rows.map Grid.ofRows
private theorem box8141_15_gram199_run0_eq : (box8141_15_gram195_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_15_gram199_run0 := by decide +kernel

private theorem box8141_15_gram199_run : box8141_15_gram195_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_15_gram199_run0 :=
  box8141_15_gram199_run0_eq

def box8141_15_gram199 : Tree 12 := .close 1 0x9071
private theorem box8141_15_gram199_checked : box8141_15_gram199.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram195_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram199_run (by decide +kernel)

def box8141_15_gram195 : Tree 12 := .split 6 0x96b7b19751b891b7b1977031 1 9 (140275924284363) box8141_15_gram196 box8141_15_gram199
private theorem box8141_15_gram195_checked : box8141_15_gram195.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram194_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram195_run box8141_15_gram195_left_eq box8141_15_gram195_right_eq box8141_15_gram196_checked box8141_15_gram199_checked

private def box8141_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram194_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_15_gram200_run0 : Option (Grid 12) := box8141_15_gram200_run0Rows.map Grid.ofRows
private theorem box8141_15_gram200_run0_eq : (box8141_15_gram194_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_15_gram200_run0 := by decide +kernel

private theorem box8141_15_gram200_run : box8141_15_gram194_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_15_gram200_run0 :=
  box8141_15_gram200_run0_eq

def box8141_15_gram200 : Tree 12 := .close 1 0x9071
private theorem box8141_15_gram200_checked : box8141_15_gram200.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram194_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram200_run (by decide +kernel)

def box8141_15_gram194 : Tree 12 := .split 3 0x76b951949174 1 7 (97805180996683) box8141_15_gram195 box8141_15_gram200
theorem box8141_15_gram194_checked : box8141_15_gram194.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram92_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram194_run box8141_15_gram194_left_eq box8141_15_gram194_right_eq box8141_15_gram195_checked box8141_15_gram200_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
