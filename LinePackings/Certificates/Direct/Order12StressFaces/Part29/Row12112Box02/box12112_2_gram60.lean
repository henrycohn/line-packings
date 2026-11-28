module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram59_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_2_gram60_run0 : Option (Grid 12) := box12112_2_gram60_run0Rows.map Grid.ofRows
private theorem box12112_2_gram60_run0_eq : (box12112_2_gram59_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_2_gram60_run0 := by decide +kernel

private theorem box12112_2_gram60_run : box12112_2_gram59_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_2_gram60_run0 :=
  box12112_2_gram60_run0_eq

private def box12112_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram60_run0 0 0 2 8 (-156926711306594) false).map Grid.toRows)
private def box12112_2_gram60_left : Option (Grid 12) := box12112_2_gram60_leftRows.map Grid.ofRows
private theorem box12112_2_gram60_left_eq : splitChild? row12112Orientation.signs box12112_2_gram60_run0 0 0 2 8 (-156926711306594) false = box12112_2_gram60_left := by decide +kernel

private def box12112_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram60_run0 0 0 2 8 (-156926711306594) true).map Grid.toRows)
private def box12112_2_gram60_right : Option (Grid 12) := box12112_2_gram60_rightRows.map Grid.ofRows
private theorem box12112_2_gram60_right_eq : splitChild? row12112Orientation.signs box12112_2_gram60_run0 0 0 2 8 (-156926711306594) true = box12112_2_gram60_right := by decide +kernel

private def box12112_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram60_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_2_gram61_run0 : Option (Grid 12) := box12112_2_gram61_run0Rows.map Grid.ofRows
private theorem box12112_2_gram61_run0_eq : (box12112_2_gram60_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_2_gram61_run0 := by decide +kernel

private theorem box12112_2_gram61_run : box12112_2_gram60_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_2_gram61_run0 :=
  box12112_2_gram61_run0_eq

private def box12112_2_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram61_run0 0 0 2 3 (46007444856263) false).map Grid.toRows)
private def box12112_2_gram61_left : Option (Grid 12) := box12112_2_gram61_leftRows.map Grid.ofRows
private theorem box12112_2_gram61_left_eq : splitChild? row12112Orientation.signs box12112_2_gram61_run0 0 0 2 3 (46007444856263) false = box12112_2_gram61_left := by decide +kernel

private def box12112_2_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram61_run0 0 0 2 3 (46007444856263) true).map Grid.toRows)
private def box12112_2_gram61_right : Option (Grid 12) := box12112_2_gram61_rightRows.map Grid.ofRows
private theorem box12112_2_gram61_right_eq : splitChild? row12112Orientation.signs box12112_2_gram61_run0 0 0 2 3 (46007444856263) true = box12112_2_gram61_right := by decide +kernel

private def box12112_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram61_left.bind (run row12112Orientation.signs 3 0x728386322130))).map Grid.toRows)
private def box12112_2_gram62_run0 : Option (Grid 12) := box12112_2_gram62_run0Rows.map Grid.ofRows
private theorem box12112_2_gram62_run0_eq : (box12112_2_gram61_left.bind (run row12112Orientation.signs 3 0x728386322130)) = box12112_2_gram62_run0 := by decide +kernel

private theorem box12112_2_gram62_run : box12112_2_gram61_left.bind (run row12112Orientation.signs 3 0x728386322130) = box12112_2_gram62_run0 :=
  box12112_2_gram62_run0_eq

private def box12112_2_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram62_run0 0 0 3 6 (-62523397284809) false).map Grid.toRows)
private def box12112_2_gram62_left : Option (Grid 12) := box12112_2_gram62_leftRows.map Grid.ofRows
private theorem box12112_2_gram62_left_eq : splitChild? row12112Orientation.signs box12112_2_gram62_run0 0 0 3 6 (-62523397284809) false = box12112_2_gram62_left := by decide +kernel

private def box12112_2_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram62_run0 0 0 3 6 (-62523397284809) true).map Grid.toRows)
private def box12112_2_gram62_right : Option (Grid 12) := box12112_2_gram62_rightRows.map Grid.ofRows
private theorem box12112_2_gram62_right_eq : splitChild? row12112Orientation.signs box12112_2_gram62_run0 0 0 3 6 (-62523397284809) true = box12112_2_gram62_right := by decide +kernel

private def box12112_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram62_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_2_gram63_run0 : Option (Grid 12) := box12112_2_gram63_run0Rows.map Grid.ofRows
private theorem box12112_2_gram63_run0_eq : (box12112_2_gram62_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_2_gram63_run0 := by decide +kernel

private theorem box12112_2_gram63_run : box12112_2_gram62_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_2_gram63_run0 :=
  box12112_2_gram63_run0_eq

private def box12112_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram63_run0 0 0 2 8 (-180634374152753) false).map Grid.toRows)
private def box12112_2_gram63_left : Option (Grid 12) := box12112_2_gram63_leftRows.map Grid.ofRows
private theorem box12112_2_gram63_left_eq : splitChild? row12112Orientation.signs box12112_2_gram63_run0 0 0 2 8 (-180634374152753) false = box12112_2_gram63_left := by decide +kernel

private def box12112_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram63_run0 0 0 2 8 (-180634374152753) true).map Grid.toRows)
private def box12112_2_gram63_right : Option (Grid 12) := box12112_2_gram63_rightRows.map Grid.ofRows
private theorem box12112_2_gram63_right_eq : splitChild? row12112Orientation.signs box12112_2_gram63_run0 0 0 2 8 (-180634374152753) true = box12112_2_gram63_right := by decide +kernel

private def box12112_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram63_left.bind (run row12112Orientation.signs 7 0x3296938692767683936286329271))).map Grid.toRows)
private def box12112_2_gram64_run0 : Option (Grid 12) := box12112_2_gram64_run0Rows.map Grid.ofRows
private theorem box12112_2_gram64_run0_eq : (box12112_2_gram63_left.bind (run row12112Orientation.signs 7 0x3296938692767683936286329271)) = box12112_2_gram64_run0 := by decide +kernel

private theorem box12112_2_gram64_run : box12112_2_gram63_left.bind (run row12112Orientation.signs 7 0x3296938692767683936286329271) = box12112_2_gram64_run0 :=
  box12112_2_gram64_run0_eq

def box12112_2_gram64 : Tree 12 := .close 7 0x3296938692767683936286329271
private theorem box12112_2_gram64_checked : box12112_2_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram63_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram64_run (by decide +kernel)

private theorem box12112_2_gram65_run : box12112_2_gram63_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram63_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram63_right

private def box12112_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram63_right 0 0 2 3 (30344089542951) false).map Grid.toRows)
private def box12112_2_gram65_left : Option (Grid 12) := box12112_2_gram65_leftRows.map Grid.ofRows
private theorem box12112_2_gram65_left_eq : splitChild? row12112Orientation.signs box12112_2_gram63_right 0 0 2 3 (30344089542951) false = box12112_2_gram65_left := by decide +kernel

private def box12112_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram63_right 0 0 2 3 (30344089542951) true).map Grid.toRows)
private def box12112_2_gram65_right : Option (Grid 12) := box12112_2_gram65_rightRows.map Grid.ofRows
private theorem box12112_2_gram65_right_eq : splitChild? row12112Orientation.signs box12112_2_gram63_right 0 0 2 3 (30344089542951) true = box12112_2_gram65_right := by decide +kernel

private def box12112_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram65_left.bind (run row12112Orientation.signs 7 0x9286869592859563958265329271))).map Grid.toRows)
private def box12112_2_gram66_run0 : Option (Grid 12) := box12112_2_gram66_run0Rows.map Grid.ofRows
private theorem box12112_2_gram66_run0_eq : (box12112_2_gram65_left.bind (run row12112Orientation.signs 7 0x9286869592859563958265329271)) = box12112_2_gram66_run0 := by decide +kernel

private theorem box12112_2_gram66_run : box12112_2_gram65_left.bind (run row12112Orientation.signs 7 0x9286869592859563958265329271) = box12112_2_gram66_run0 :=
  box12112_2_gram66_run0_eq

def box12112_2_gram66 : Tree 12 := .close 7 0x9286869592859563958265329271
private theorem box12112_2_gram66_checked : box12112_2_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram65_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram66_run (by decide +kernel)

private def box12112_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram65_right.bind (run row12112Orientation.signs 10 0x9285926565939563958295629362653292712130))).map Grid.toRows)
private def box12112_2_gram67_run0 : Option (Grid 12) := box12112_2_gram67_run0Rows.map Grid.ofRows
private theorem box12112_2_gram67_run0_eq : (box12112_2_gram65_right.bind (run row12112Orientation.signs 10 0x9285926565939563958295629362653292712130)) = box12112_2_gram67_run0 := by decide +kernel

private theorem box12112_2_gram67_run : box12112_2_gram65_right.bind (run row12112Orientation.signs 10 0x9285926565939563958295629362653292712130) = box12112_2_gram67_run0 :=
  box12112_2_gram67_run0_eq

def box12112_2_gram67 : Tree 12 := .close 10 0x9285926565939563958295629362653292712130
private theorem box12112_2_gram67_checked : box12112_2_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram65_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram67_run (by decide +kernel)

def box12112_2_gram65 : Tree 12 := .split 0 0x0 2 3 (30344089542951) box12112_2_gram66 box12112_2_gram67
private theorem box12112_2_gram65_checked : box12112_2_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram63_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram65_run box12112_2_gram65_left_eq box12112_2_gram65_right_eq box12112_2_gram66_checked box12112_2_gram67_checked

def box12112_2_gram63 : Tree 12 := .split 1 0x7263 2 8 (-180634374152753) box12112_2_gram64 box12112_2_gram65
private theorem box12112_2_gram63_checked : box12112_2_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram62_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram63_run box12112_2_gram63_left_eq box12112_2_gram63_right_eq box12112_2_gram64_checked box12112_2_gram65_checked

private def box12112_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram62_right.bind (run row12112Orientation.signs 4 0x7563768386736532))).map Grid.toRows)
private def box12112_2_gram68_run0 : Option (Grid 12) := box12112_2_gram68_run0Rows.map Grid.ofRows
private theorem box12112_2_gram68_run0_eq : (box12112_2_gram62_right.bind (run row12112Orientation.signs 4 0x7563768386736532)) = box12112_2_gram68_run0 := by decide +kernel

private theorem box12112_2_gram68_run : box12112_2_gram62_right.bind (run row12112Orientation.signs 4 0x7563768386736532) = box12112_2_gram68_run0 :=
  box12112_2_gram68_run0_eq

private def box12112_2_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram68_run0 0 0 2 8 (-180634374152753) false).map Grid.toRows)
private def box12112_2_gram68_left : Option (Grid 12) := box12112_2_gram68_leftRows.map Grid.ofRows
private theorem box12112_2_gram68_left_eq : splitChild? row12112Orientation.signs box12112_2_gram68_run0 0 0 2 8 (-180634374152753) false = box12112_2_gram68_left := by decide +kernel

private def box12112_2_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram68_run0 0 0 2 8 (-180634374152753) true).map Grid.toRows)
private def box12112_2_gram68_right : Option (Grid 12) := box12112_2_gram68_rightRows.map Grid.ofRows
private theorem box12112_2_gram68_right_eq : splitChild? row12112Orientation.signs box12112_2_gram68_run0 0 0 2 8 (-180634374152753) true = box12112_2_gram68_right := by decide +kernel

private def box12112_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram68_left.bind (run row12112Orientation.signs 11 0x80323296928593659582659892769285768372838632))).map Grid.toRows)
private def box12112_2_gram69_run0 : Option (Grid 12) := box12112_2_gram69_run0Rows.map Grid.ofRows
private theorem box12112_2_gram69_run0_eq : (box12112_2_gram68_left.bind (run row12112Orientation.signs 11 0x80323296928593659582659892769285768372838632)) = box12112_2_gram69_run0 := by decide +kernel

private theorem box12112_2_gram69_run : box12112_2_gram68_left.bind (run row12112Orientation.signs 11 0x80323296928593659582659892769285768372838632) = box12112_2_gram69_run0 :=
  box12112_2_gram69_run0_eq

def box12112_2_gram69 : Tree 12 := .close 11 0x80323296928593659582659892769285768372838632
private theorem box12112_2_gram69_checked : box12112_2_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram68_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram69_run (by decide +kernel)

private theorem box12112_2_gram70_run : box12112_2_gram68_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram68_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram68_right

private def box12112_2_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram68_right 0 0 2 3 (30344089542951) false).map Grid.toRows)
private def box12112_2_gram70_left : Option (Grid 12) := box12112_2_gram70_leftRows.map Grid.ofRows
private theorem box12112_2_gram70_left_eq : splitChild? row12112Orientation.signs box12112_2_gram68_right 0 0 2 3 (30344089542951) false = box12112_2_gram70_left := by decide +kernel

private def box12112_2_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram68_right 0 0 2 3 (30344089542951) true).map Grid.toRows)
private def box12112_2_gram70_right : Option (Grid 12) := box12112_2_gram70_rightRows.map Grid.ofRows
private theorem box12112_2_gram70_right_eq : splitChild? row12112Orientation.signs box12112_2_gram68_right 0 0 2 3 (30344089542951) true = box12112_2_gram70_right := by decide +kernel

private def box12112_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram70_left.bind (run row12112Orientation.signs 5 0x95829271728575322130))).map Grid.toRows)
private def box12112_2_gram71_run0 : Option (Grid 12) := box12112_2_gram71_run0Rows.map Grid.ofRows
private theorem box12112_2_gram71_run0_eq : (box12112_2_gram70_left.bind (run row12112Orientation.signs 5 0x95829271728575322130)) = box12112_2_gram71_run0 := by decide +kernel

private theorem box12112_2_gram71_run : box12112_2_gram70_left.bind (run row12112Orientation.signs 5 0x95829271728575322130) = box12112_2_gram71_run0 :=
  box12112_2_gram71_run0_eq

private def box12112_2_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram71_run0 0 0 3 6 (-50393150271913) false).map Grid.toRows)
private def box12112_2_gram71_left : Option (Grid 12) := box12112_2_gram71_leftRows.map Grid.ofRows
private theorem box12112_2_gram71_left_eq : splitChild? row12112Orientation.signs box12112_2_gram71_run0 0 0 3 6 (-50393150271913) false = box12112_2_gram71_left := by decide +kernel

private def box12112_2_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram71_run0 0 0 3 6 (-50393150271913) true).map Grid.toRows)
private def box12112_2_gram71_right : Option (Grid 12) := box12112_2_gram71_rightRows.map Grid.ofRows
private theorem box12112_2_gram71_right_eq : splitChild? row12112Orientation.signs box12112_2_gram71_run0 0 0 3 6 (-50393150271913) true = box12112_2_gram71_right := by decide +kernel

private def box12112_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram71_left.bind (run row12112Orientation.signs 5 0x92868695928595639362))).map Grid.toRows)
private def box12112_2_gram72_run0 : Option (Grid 12) := box12112_2_gram72_run0Rows.map Grid.ofRows
private theorem box12112_2_gram72_run0_eq : (box12112_2_gram71_left.bind (run row12112Orientation.signs 5 0x92868695928595639362)) = box12112_2_gram72_run0 := by decide +kernel

private theorem box12112_2_gram72_run : box12112_2_gram71_left.bind (run row12112Orientation.signs 5 0x92868695928595639362) = box12112_2_gram72_run0 :=
  box12112_2_gram72_run0_eq

def box12112_2_gram72 : Tree 12 := .close 5 0x92868695928595639362
private theorem box12112_2_gram72_checked : box12112_2_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram71_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram72_run (by decide +kernel)

private def box12112_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram71_right.bind (run row12112Orientation.signs 6 0x928686959285956393626532))).map Grid.toRows)
private def box12112_2_gram73_run0 : Option (Grid 12) := box12112_2_gram73_run0Rows.map Grid.ofRows
private theorem box12112_2_gram73_run0_eq : (box12112_2_gram71_right.bind (run row12112Orientation.signs 6 0x928686959285956393626532)) = box12112_2_gram73_run0 := by decide +kernel

private theorem box12112_2_gram73_run : box12112_2_gram71_right.bind (run row12112Orientation.signs 6 0x928686959285956393626532) = box12112_2_gram73_run0 :=
  box12112_2_gram73_run0_eq

def box12112_2_gram73 : Tree 12 := .close 6 0x928686959285956393626532
private theorem box12112_2_gram73_checked : box12112_2_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram71_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram73_run (by decide +kernel)

def box12112_2_gram71 : Tree 12 := .split 5 0x95829271728575322130 3 6 (-50393150271913) box12112_2_gram72 box12112_2_gram73
private theorem box12112_2_gram71_checked : box12112_2_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram70_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram71_run box12112_2_gram71_left_eq box12112_2_gram71_right_eq box12112_2_gram72_checked box12112_2_gram73_checked

private def box12112_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram70_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_2_gram74_run0 : Option (Grid 12) := box12112_2_gram74_run0Rows.map Grid.ofRows
private theorem box12112_2_gram74_run0_eq : (box12112_2_gram70_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_2_gram74_run0 := by decide +kernel

private theorem box12112_2_gram74_run : box12112_2_gram70_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_2_gram74_run0 :=
  box12112_2_gram74_run0_eq

def box12112_2_gram74 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_2_gram74_checked : box12112_2_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram70_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram74_run (by decide +kernel)

def box12112_2_gram70 : Tree 12 := .split 0 0x0 2 3 (30344089542951) box12112_2_gram71 box12112_2_gram74
private theorem box12112_2_gram70_checked : box12112_2_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram68_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram70_run box12112_2_gram70_left_eq box12112_2_gram70_right_eq box12112_2_gram71_checked box12112_2_gram74_checked

def box12112_2_gram68 : Tree 12 := .split 4 0x7563768386736532 2 8 (-180634374152753) box12112_2_gram69 box12112_2_gram70
private theorem box12112_2_gram68_checked : box12112_2_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram62_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram68_run box12112_2_gram68_left_eq box12112_2_gram68_right_eq box12112_2_gram69_checked box12112_2_gram70_checked

def box12112_2_gram62 : Tree 12 := .split 3 0x728386322130 3 6 (-62523397284809) box12112_2_gram63 box12112_2_gram68
private theorem box12112_2_gram62_checked : box12112_2_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram61_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram62_run box12112_2_gram62_left_eq box12112_2_gram62_right_eq box12112_2_gram63_checked box12112_2_gram68_checked

private def box12112_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram61_right.bind (run row12112Orientation.signs 5 0x82968632927182312130))).map Grid.toRows)
private def box12112_2_gram75_run0 : Option (Grid 12) := box12112_2_gram75_run0Rows.map Grid.ofRows
private theorem box12112_2_gram75_run0_eq : (box12112_2_gram61_right.bind (run row12112Orientation.signs 5 0x82968632927182312130)) = box12112_2_gram75_run0 := by decide +kernel

private theorem box12112_2_gram75_run : box12112_2_gram61_right.bind (run row12112Orientation.signs 5 0x82968632927182312130) = box12112_2_gram75_run0 :=
  box12112_2_gram75_run0_eq

def box12112_2_gram75 : Tree 12 := .close 5 0x82968632927182312130
private theorem box12112_2_gram75_checked : box12112_2_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram61_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram75_run (by decide +kernel)

def box12112_2_gram61 : Tree 12 := .split 1 0x7283 2 3 (46007444856263) box12112_2_gram62 box12112_2_gram75
private theorem box12112_2_gram61_checked : box12112_2_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram60_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram61_run box12112_2_gram61_left_eq box12112_2_gram61_right_eq box12112_2_gram62_checked box12112_2_gram75_checked

private theorem box12112_2_gram76_run : box12112_2_gram60_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram60_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram60_right

private def box12112_2_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram60_right 0 0 2 3 (46007444856263) false).map Grid.toRows)
private def box12112_2_gram76_left : Option (Grid 12) := box12112_2_gram76_leftRows.map Grid.ofRows
private theorem box12112_2_gram76_left_eq : splitChild? row12112Orientation.signs box12112_2_gram60_right 0 0 2 3 (46007444856263) false = box12112_2_gram76_left := by decide +kernel

private def box12112_2_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram60_right 0 0 2 3 (46007444856263) true).map Grid.toRows)
private def box12112_2_gram76_right : Option (Grid 12) := box12112_2_gram76_rightRows.map Grid.ofRows
private theorem box12112_2_gram76_right_eq : splitChild? row12112Orientation.signs box12112_2_gram60_right 0 0 2 3 (46007444856263) true = box12112_2_gram76_right := by decide +kernel

private theorem box12112_2_gram77_run : box12112_2_gram76_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram76_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram76_left

private def box12112_2_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram76_left 0 0 3 6 (-62523397284809) false).map Grid.toRows)
private def box12112_2_gram77_left : Option (Grid 12) := box12112_2_gram77_leftRows.map Grid.ofRows
private theorem box12112_2_gram77_left_eq : splitChild? row12112Orientation.signs box12112_2_gram76_left 0 0 3 6 (-62523397284809) false = box12112_2_gram77_left := by decide +kernel

private def box12112_2_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram76_left 0 0 3 6 (-62523397284809) true).map Grid.toRows)
private def box12112_2_gram77_right : Option (Grid 12) := box12112_2_gram77_rightRows.map Grid.ofRows
private theorem box12112_2_gram77_right_eq : splitChild? row12112Orientation.signs box12112_2_gram76_left 0 0 3 6 (-62523397284809) true = box12112_2_gram77_right := by decide +kernel

private def box12112_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram77_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_2_gram78_run0 : Option (Grid 12) := box12112_2_gram78_run0Rows.map Grid.ofRows
private theorem box12112_2_gram78_run0_eq : (box12112_2_gram77_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_2_gram78_run0 := by decide +kernel

private theorem box12112_2_gram78_run : box12112_2_gram77_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_2_gram78_run0 :=
  box12112_2_gram78_run0_eq

private def box12112_2_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram78_run0 0 0 2 8 (-133219048460435) false).map Grid.toRows)
private def box12112_2_gram78_left : Option (Grid 12) := box12112_2_gram78_leftRows.map Grid.ofRows
private theorem box12112_2_gram78_left_eq : splitChild? row12112Orientation.signs box12112_2_gram78_run0 0 0 2 8 (-133219048460435) false = box12112_2_gram78_left := by decide +kernel

private def box12112_2_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram78_run0 0 0 2 8 (-133219048460435) true).map Grid.toRows)
private def box12112_2_gram78_right : Option (Grid 12) := box12112_2_gram78_rightRows.map Grid.ofRows
private theorem box12112_2_gram78_right_eq : splitChild? row12112Orientation.signs box12112_2_gram78_run0 0 0 2 8 (-133219048460435) true = box12112_2_gram78_right := by decide +kernel

private def box12112_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram78_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_2_gram79_run0 : Option (Grid 12) := box12112_2_gram79_run0Rows.map Grid.ofRows
private theorem box12112_2_gram79_run0_eq : (box12112_2_gram78_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_2_gram79_run0 := by decide +kernel

private theorem box12112_2_gram79_run : box12112_2_gram78_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_2_gram79_run0 :=
  box12112_2_gram79_run0_eq

private def box12112_2_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram79_run0 0 0 2 3 (30344089542951) false).map Grid.toRows)
private def box12112_2_gram79_left : Option (Grid 12) := box12112_2_gram79_leftRows.map Grid.ofRows
private theorem box12112_2_gram79_left_eq : splitChild? row12112Orientation.signs box12112_2_gram79_run0 0 0 2 3 (30344089542951) false = box12112_2_gram79_left := by decide +kernel

private def box12112_2_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram79_run0 0 0 2 3 (30344089542951) true).map Grid.toRows)
private def box12112_2_gram79_right : Option (Grid 12) := box12112_2_gram79_rightRows.map Grid.ofRows
private theorem box12112_2_gram79_right_eq : splitChild? row12112Orientation.signs box12112_2_gram79_run0 0 0 2 3 (30344089542951) true = box12112_2_gram79_right := by decide +kernel

private def box12112_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram79_left.bind (run row12112Orientation.signs 7 0x8296869592859563958286326532))).map Grid.toRows)
private def box12112_2_gram80_run0 : Option (Grid 12) := box12112_2_gram80_run0Rows.map Grid.ofRows
private theorem box12112_2_gram80_run0_eq : (box12112_2_gram79_left.bind (run row12112Orientation.signs 7 0x8296869592859563958286326532)) = box12112_2_gram80_run0 := by decide +kernel

private theorem box12112_2_gram80_run : box12112_2_gram79_left.bind (run row12112Orientation.signs 7 0x8296869592859563958286326532) = box12112_2_gram80_run0 :=
  box12112_2_gram80_run0_eq

def box12112_2_gram80 : Tree 12 := .close 7 0x8296869592859563958286326532
private theorem box12112_2_gram80_checked : box12112_2_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram79_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram80_run (by decide +kernel)

private def box12112_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram79_right.bind (run row12112Orientation.signs 10 0x9286869592859563958295628632653292712130))).map Grid.toRows)
private def box12112_2_gram81_run0 : Option (Grid 12) := box12112_2_gram81_run0Rows.map Grid.ofRows
private theorem box12112_2_gram81_run0_eq : (box12112_2_gram79_right.bind (run row12112Orientation.signs 10 0x9286869592859563958295628632653292712130)) = box12112_2_gram81_run0 := by decide +kernel

private theorem box12112_2_gram81_run : box12112_2_gram79_right.bind (run row12112Orientation.signs 10 0x9286869592859563958295628632653292712130) = box12112_2_gram81_run0 :=
  box12112_2_gram81_run0_eq

def box12112_2_gram81 : Tree 12 := .close 10 0x9286869592859563958295628632653292712130
private theorem box12112_2_gram81_checked : box12112_2_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram79_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram81_run (by decide +kernel)

def box12112_2_gram79 : Tree 12 := .split 1 0x7283 2 3 (30344089542951) box12112_2_gram80 box12112_2_gram81
private theorem box12112_2_gram79_checked : box12112_2_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram78_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram79_run box12112_2_gram79_left_eq box12112_2_gram79_right_eq box12112_2_gram80_checked box12112_2_gram81_checked

private def box12112_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram78_right.bind (run row12112Orientation.signs 2 0x72838652))).map Grid.toRows)
private def box12112_2_gram82_run0 : Option (Grid 12) := box12112_2_gram82_run0Rows.map Grid.ofRows
private theorem box12112_2_gram82_run0_eq : (box12112_2_gram78_right.bind (run row12112Orientation.signs 2 0x72838652)) = box12112_2_gram82_run0 := by decide +kernel

private theorem box12112_2_gram82_run : box12112_2_gram78_right.bind (run row12112Orientation.signs 2 0x72838652) = box12112_2_gram82_run0 :=
  box12112_2_gram82_run0_eq

private def box12112_2_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram82_run0 0 0 2 3 (30344089542951) false).map Grid.toRows)
private def box12112_2_gram82_left : Option (Grid 12) := box12112_2_gram82_leftRows.map Grid.ofRows
private theorem box12112_2_gram82_left_eq : splitChild? row12112Orientation.signs box12112_2_gram82_run0 0 0 2 3 (30344089542951) false = box12112_2_gram82_left := by decide +kernel

private def box12112_2_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram82_run0 0 0 2 3 (30344089542951) true).map Grid.toRows)
private def box12112_2_gram82_right : Option (Grid 12) := box12112_2_gram82_rightRows.map Grid.ofRows
private theorem box12112_2_gram82_right_eq : splitChild? row12112Orientation.signs box12112_2_gram82_run0 0 0 2 3 (30344089542951) true = box12112_2_gram82_right := by decide +kernel

private def box12112_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram82_left.bind (run row12112Orientation.signs 19 0x9862865265989286956386928652659853989285956395829362653292859563538286326532))).map Grid.toRows)
private def box12112_2_gram83_run0 : Option (Grid 12) := box12112_2_gram83_run0Rows.map Grid.ofRows
private theorem box12112_2_gram83_run0_eq : (box12112_2_gram82_left.bind (run row12112Orientation.signs 19 0x9862865265989286956386928652659853989285956395829362653292859563538286326532)) = box12112_2_gram83_run0 := by decide +kernel

private theorem box12112_2_gram83_run : box12112_2_gram82_left.bind (run row12112Orientation.signs 19 0x9862865265989286956386928652659853989285956395829362653292859563538286326532) = box12112_2_gram83_run0 :=
  box12112_2_gram83_run0_eq

def box12112_2_gram83 : Tree 12 := .close 19 0x9862865265989286956386928652659853989285956395829362653292859563538286326532
private theorem box12112_2_gram83_checked : box12112_2_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram82_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram83_run (by decide +kernel)

private def box12112_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram82_right.bind (run row12112Orientation.signs 11 0x82969286928595635382956293628632653292712130))).map Grid.toRows)
private def box12112_2_gram84_run0 : Option (Grid 12) := box12112_2_gram84_run0Rows.map Grid.ofRows
private theorem box12112_2_gram84_run0_eq : (box12112_2_gram82_right.bind (run row12112Orientation.signs 11 0x82969286928595635382956293628632653292712130)) = box12112_2_gram84_run0 := by decide +kernel

private theorem box12112_2_gram84_run : box12112_2_gram82_right.bind (run row12112Orientation.signs 11 0x82969286928595635382956293628632653292712130) = box12112_2_gram84_run0 :=
  box12112_2_gram84_run0_eq

def box12112_2_gram84 : Tree 12 := .close 11 0x82969286928595635382956293628632653292712130
private theorem box12112_2_gram84_checked : box12112_2_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram82_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram84_run (by decide +kernel)

def box12112_2_gram82 : Tree 12 := .split 2 0x72838652 2 3 (30344089542951) box12112_2_gram83 box12112_2_gram84
private theorem box12112_2_gram82_checked : box12112_2_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram78_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram82_run box12112_2_gram82_left_eq box12112_2_gram82_right_eq box12112_2_gram83_checked box12112_2_gram84_checked

def box12112_2_gram78 : Tree 12 := .split 1 0x6532 2 8 (-133219048460435) box12112_2_gram79 box12112_2_gram82
private theorem box12112_2_gram78_checked : box12112_2_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram77_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram78_run box12112_2_gram78_left_eq box12112_2_gram78_right_eq box12112_2_gram79_checked box12112_2_gram82_checked

private def box12112_2_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram77_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_2_gram85_run0 : Option (Grid 12) := box12112_2_gram85_run0Rows.map Grid.ofRows
private theorem box12112_2_gram85_run0_eq : (box12112_2_gram77_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_2_gram85_run0 := by decide +kernel

private theorem box12112_2_gram85_run : box12112_2_gram77_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_2_gram85_run0 :=
  box12112_2_gram85_run0_eq

private def box12112_2_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram85_run0 0 0 2 8 (-133219048460435) false).map Grid.toRows)
private def box12112_2_gram85_left : Option (Grid 12) := box12112_2_gram85_leftRows.map Grid.ofRows
private theorem box12112_2_gram85_left_eq : splitChild? row12112Orientation.signs box12112_2_gram85_run0 0 0 2 8 (-133219048460435) false = box12112_2_gram85_left := by decide +kernel

private def box12112_2_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram85_run0 0 0 2 8 (-133219048460435) true).map Grid.toRows)
private def box12112_2_gram85_right : Option (Grid 12) := box12112_2_gram85_rightRows.map Grid.ofRows
private theorem box12112_2_gram85_right_eq : splitChild? row12112Orientation.signs box12112_2_gram85_run0 0 0 2 8 (-133219048460435) true = box12112_2_gram85_right := by decide +kernel

private def box12112_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram85_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_2_gram86_run0 : Option (Grid 12) := box12112_2_gram86_run0Rows.map Grid.ofRows
private theorem box12112_2_gram86_run0_eq : (box12112_2_gram85_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_2_gram86_run0 := by decide +kernel

private theorem box12112_2_gram86_run : box12112_2_gram85_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_2_gram86_run0 :=
  box12112_2_gram86_run0_eq

private def box12112_2_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram86_run0 0 0 2 3 (30344089542951) false).map Grid.toRows)
private def box12112_2_gram86_left : Option (Grid 12) := box12112_2_gram86_leftRows.map Grid.ofRows
private theorem box12112_2_gram86_left_eq : splitChild? row12112Orientation.signs box12112_2_gram86_run0 0 0 2 3 (30344089542951) false = box12112_2_gram86_left := by decide +kernel

private def box12112_2_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram86_run0 0 0 2 3 (30344089542951) true).map Grid.toRows)
private def box12112_2_gram86_right : Option (Grid 12) := box12112_2_gram86_rightRows.map Grid.ofRows
private theorem box12112_2_gram86_right_eq : splitChild? row12112Orientation.signs box12112_2_gram86_run0 0 0 2 3 (30344089542951) true = box12112_2_gram86_right := by decide +kernel

private def box12112_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram86_left.bind (run row12112Orientation.signs 4 0x7283958292712130))).map Grid.toRows)
private def box12112_2_gram87_run0 : Option (Grid 12) := box12112_2_gram87_run0Rows.map Grid.ofRows
private theorem box12112_2_gram87_run0_eq : (box12112_2_gram86_left.bind (run row12112Orientation.signs 4 0x7283958292712130)) = box12112_2_gram87_run0 := by decide +kernel

private theorem box12112_2_gram87_run : box12112_2_gram86_left.bind (run row12112Orientation.signs 4 0x7283958292712130) = box12112_2_gram87_run0 :=
  box12112_2_gram87_run0_eq

private def box12112_2_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram87_run0 0 0 3 6 (-50393150271913) false).map Grid.toRows)
private def box12112_2_gram87_left : Option (Grid 12) := box12112_2_gram87_leftRows.map Grid.ofRows
private theorem box12112_2_gram87_left_eq : splitChild? row12112Orientation.signs box12112_2_gram87_run0 0 0 3 6 (-50393150271913) false = box12112_2_gram87_left := by decide +kernel

private def box12112_2_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram87_run0 0 0 3 6 (-50393150271913) true).map Grid.toRows)
private def box12112_2_gram87_right : Option (Grid 12) := box12112_2_gram87_rightRows.map Grid.ofRows
private theorem box12112_2_gram87_right_eq : splitChild? row12112Orientation.signs box12112_2_gram87_run0 0 0 3 6 (-50393150271913) true = box12112_2_gram87_right := by decide +kernel

private def box12112_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram87_left.bind (run row12112Orientation.signs 5 0x65989563936286326532))).map Grid.toRows)
private def box12112_2_gram88_run0 : Option (Grid 12) := box12112_2_gram88_run0Rows.map Grid.ofRows
private theorem box12112_2_gram88_run0_eq : (box12112_2_gram87_left.bind (run row12112Orientation.signs 5 0x65989563936286326532)) = box12112_2_gram88_run0 := by decide +kernel

private theorem box12112_2_gram88_run : box12112_2_gram87_left.bind (run row12112Orientation.signs 5 0x65989563936286326532) = box12112_2_gram88_run0 :=
  box12112_2_gram88_run0_eq

def box12112_2_gram88 : Tree 12 := .close 5 0x65989563936286326532
private theorem box12112_2_gram88_checked : box12112_2_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram87_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram88_run (by decide +kernel)

private def box12112_2_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram87_right.bind (run row12112Orientation.signs 25 0x92869276928576b3869376838692b3729562865265989563b263b372936265325398b2769285768395639362863276326532))).map Grid.toRows)
private def box12112_2_gram89_run0 : Option (Grid 12) := box12112_2_gram89_run0Rows.map Grid.ofRows
private theorem box12112_2_gram89_run0_eq : (box12112_2_gram87_right.bind (run row12112Orientation.signs 25 0x92869276928576b3869376838692b3729562865265989563b263b372936265325398b2769285768395639362863276326532)) = box12112_2_gram89_run0 := by decide +kernel

private theorem box12112_2_gram89_run : box12112_2_gram87_right.bind (run row12112Orientation.signs 25 0x92869276928576b3869376838692b3729562865265989563b263b372936265325398b2769285768395639362863276326532) = box12112_2_gram89_run0 :=
  box12112_2_gram89_run0_eq

def box12112_2_gram89 : Tree 12 := .close 25 0x92869276928576b3869376838692b3729562865265989563b263b372936265325398b2769285768395639362863276326532
private theorem box12112_2_gram89_checked : box12112_2_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram87_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram89_run (by decide +kernel)

def box12112_2_gram87 : Tree 12 := .split 4 0x7283958292712130 3 6 (-50393150271913) box12112_2_gram88 box12112_2_gram89
private theorem box12112_2_gram87_checked : box12112_2_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram86_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram87_run box12112_2_gram87_left_eq box12112_2_gram87_right_eq box12112_2_gram88_checked box12112_2_gram89_checked

private def box12112_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram86_right.bind (run row12112Orientation.signs 14 0x98628652659886959285956395829562926393628632653292712130))).map Grid.toRows)
private def box12112_2_gram90_run0 : Option (Grid 12) := box12112_2_gram90_run0Rows.map Grid.ofRows
private theorem box12112_2_gram90_run0_eq : (box12112_2_gram86_right.bind (run row12112Orientation.signs 14 0x98628652659886959285956395829562926393628632653292712130)) = box12112_2_gram90_run0 := by decide +kernel

private theorem box12112_2_gram90_run : box12112_2_gram86_right.bind (run row12112Orientation.signs 14 0x98628652659886959285956395829562926393628632653292712130) = box12112_2_gram90_run0 :=
  box12112_2_gram90_run0_eq

def box12112_2_gram90 : Tree 12 := .close 14 0x98628652659886959285956395829562926393628632653292712130
private theorem box12112_2_gram90_checked : box12112_2_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram86_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram90_run (by decide +kernel)

def box12112_2_gram86 : Tree 12 := .split 1 0x7283 2 3 (30344089542951) box12112_2_gram87 box12112_2_gram90
private theorem box12112_2_gram86_checked : box12112_2_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram85_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram86_run box12112_2_gram86_left_eq box12112_2_gram86_right_eq box12112_2_gram87_checked box12112_2_gram90_checked

private def box12112_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram85_right.bind (run row12112Orientation.signs 2 0x72838652))).map Grid.toRows)
private def box12112_2_gram91_run0 : Option (Grid 12) := box12112_2_gram91_run0Rows.map Grid.ofRows
private theorem box12112_2_gram91_run0_eq : (box12112_2_gram85_right.bind (run row12112Orientation.signs 2 0x72838652)) = box12112_2_gram91_run0 := by decide +kernel

private theorem box12112_2_gram91_run : box12112_2_gram85_right.bind (run row12112Orientation.signs 2 0x72838652) = box12112_2_gram91_run0 :=
  box12112_2_gram91_run0_eq

private def box12112_2_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram91_run0 0 0 2 3 (30344089542951) false).map Grid.toRows)
private def box12112_2_gram91_left : Option (Grid 12) := box12112_2_gram91_leftRows.map Grid.ofRows
private theorem box12112_2_gram91_left_eq : splitChild? row12112Orientation.signs box12112_2_gram91_run0 0 0 2 3 (30344089542951) false = box12112_2_gram91_left := by decide +kernel

private def box12112_2_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram91_run0 0 0 2 3 (30344089542951) true).map Grid.toRows)
private def box12112_2_gram91_right : Option (Grid 12) := box12112_2_gram91_rightRows.map Grid.ofRows
private theorem box12112_2_gram91_right_eq : splitChild? row12112Orientation.signs box12112_2_gram91_run0 0 0 2 3 (30344089542951) true = box12112_2_gram91_right := by decide +kernel

private def box12112_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram91_left.bind (run row12112Orientation.signs 27 0x82969286927686b376b37683b8738692b387927676b3b873b372b832b387b873b863b263b372b2767683928372839362863292712130))).map Grid.toRows)
private def box12112_2_gram92_run0 : Option (Grid 12) := box12112_2_gram92_run0Rows.map Grid.ofRows
private theorem box12112_2_gram92_run0_eq : (box12112_2_gram91_left.bind (run row12112Orientation.signs 27 0x82969286927686b376b37683b8738692b387927676b3b873b372b832b387b873b863b263b372b2767683928372839362863292712130)) = box12112_2_gram92_run0 := by decide +kernel

private theorem box12112_2_gram92_run : box12112_2_gram91_left.bind (run row12112Orientation.signs 27 0x82969286927686b376b37683b8738692b387927676b3b873b372b832b387b873b863b263b372b2767683928372839362863292712130) = box12112_2_gram92_run0 :=
  box12112_2_gram92_run0_eq

def box12112_2_gram92 : Tree 12 := .close 27 0x82969286927686b376b37683b8738692b387927676b3b873b372b832b387b873b863b263b372b2767683928372839362863292712130
private theorem box12112_2_gram92_checked : box12112_2_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram91_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram92_run (by decide +kernel)

private def box12112_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram91_right.bind (run row12112Orientation.signs 18 0x76b3b372b263b372b263b372b263b372b263b372b263b372b27676837283863292712130))).map Grid.toRows)
private def box12112_2_gram93_run0 : Option (Grid 12) := box12112_2_gram93_run0Rows.map Grid.ofRows
private theorem box12112_2_gram93_run0_eq : (box12112_2_gram91_right.bind (run row12112Orientation.signs 18 0x76b3b372b263b372b263b372b263b372b263b372b263b372b27676837283863292712130)) = box12112_2_gram93_run0 := by decide +kernel

private theorem box12112_2_gram93_run : box12112_2_gram91_right.bind (run row12112Orientation.signs 18 0x76b3b372b263b372b263b372b263b372b263b372b263b372b27676837283863292712130) = box12112_2_gram93_run0 :=
  box12112_2_gram93_run0_eq

private def box12112_2_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram93_run0 0 0 3 6 (-50393150271913) false).map Grid.toRows)
private def box12112_2_gram93_left : Option (Grid 12) := box12112_2_gram93_leftRows.map Grid.ofRows
private theorem box12112_2_gram93_left_eq : splitChild? row12112Orientation.signs box12112_2_gram93_run0 0 0 3 6 (-50393150271913) false = box12112_2_gram93_left := by decide +kernel

private def box12112_2_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram93_run0 0 0 3 6 (-50393150271913) true).map Grid.toRows)
private def box12112_2_gram93_right : Option (Grid 12) := box12112_2_gram93_rightRows.map Grid.ofRows
private theorem box12112_2_gram93_right_eq : splitChild? row12112Orientation.signs box12112_2_gram93_run0 0 0 3 6 (-50393150271913) true = box12112_2_gram93_right := by decide +kernel

private def box12112_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram93_left.bind (run row12112Orientation.signs 11 0x20878296729692869276928576b37683956393628632))).map Grid.toRows)
private def box12112_2_gram94_run0 : Option (Grid 12) := box12112_2_gram94_run0Rows.map Grid.ofRows
private theorem box12112_2_gram94_run0_eq : (box12112_2_gram93_left.bind (run row12112Orientation.signs 11 0x20878296729692869276928576b37683956393628632)) = box12112_2_gram94_run0 := by decide +kernel

private theorem box12112_2_gram94_run : box12112_2_gram93_left.bind (run row12112Orientation.signs 11 0x20878296729692869276928576b37683956393628632) = box12112_2_gram94_run0 :=
  box12112_2_gram94_run0_eq

def box12112_2_gram94 : Tree 12 := .close 11 0x20878296729692869276928576b37683956393628632
private theorem box12112_2_gram94_checked : box12112_2_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram93_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram94_run (by decide +kernel)

private def box12112_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram93_right.bind (run row12112Orientation.signs 12 0x2087829672969286927676b3768386739263726393628632))).map Grid.toRows)
private def box12112_2_gram95_run0 : Option (Grid 12) := box12112_2_gram95_run0Rows.map Grid.ofRows
private theorem box12112_2_gram95_run0_eq : (box12112_2_gram93_right.bind (run row12112Orientation.signs 12 0x2087829672969286927676b3768386739263726393628632)) = box12112_2_gram95_run0 := by decide +kernel

private theorem box12112_2_gram95_run : box12112_2_gram93_right.bind (run row12112Orientation.signs 12 0x2087829672969286927676b3768386739263726393628632) = box12112_2_gram95_run0 :=
  box12112_2_gram95_run0_eq

def box12112_2_gram95 : Tree 12 := .close 12 0x2087829672969286927676b3768386739263726393628632
private theorem box12112_2_gram95_checked : box12112_2_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram93_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram95_run (by decide +kernel)

def box12112_2_gram93 : Tree 12 := .split 18 0x76b3b372b263b372b263b372b263b372b263b372b263b372b27676837283863292712130 3 6 (-50393150271913) box12112_2_gram94 box12112_2_gram95
private theorem box12112_2_gram93_checked : box12112_2_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram91_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram93_run box12112_2_gram93_left_eq box12112_2_gram93_right_eq box12112_2_gram94_checked box12112_2_gram95_checked

def box12112_2_gram91 : Tree 12 := .split 2 0x72838652 2 3 (30344089542951) box12112_2_gram92 box12112_2_gram93
private theorem box12112_2_gram91_checked : box12112_2_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram85_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram91_run box12112_2_gram91_left_eq box12112_2_gram91_right_eq box12112_2_gram92_checked box12112_2_gram93_checked

def box12112_2_gram85 : Tree 12 := .split 1 0x6532 2 8 (-133219048460435) box12112_2_gram86 box12112_2_gram91
private theorem box12112_2_gram85_checked : box12112_2_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram77_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram85_run box12112_2_gram85_left_eq box12112_2_gram85_right_eq box12112_2_gram86_checked box12112_2_gram91_checked

def box12112_2_gram77 : Tree 12 := .split 0 0x0 3 6 (-62523397284809) box12112_2_gram78 box12112_2_gram85
private theorem box12112_2_gram77_checked : box12112_2_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram76_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram77_run box12112_2_gram77_left_eq box12112_2_gram77_right_eq box12112_2_gram78_checked box12112_2_gram85_checked

private def box12112_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram76_right.bind (run row12112Orientation.signs 4 0x9271917272832130))).map Grid.toRows)
private def box12112_2_gram96_run0 : Option (Grid 12) := box12112_2_gram96_run0Rows.map Grid.ofRows
private theorem box12112_2_gram96_run0_eq : (box12112_2_gram76_right.bind (run row12112Orientation.signs 4 0x9271917272832130)) = box12112_2_gram96_run0 := by decide +kernel

private theorem box12112_2_gram96_run : box12112_2_gram76_right.bind (run row12112Orientation.signs 4 0x9271917272832130) = box12112_2_gram96_run0 :=
  box12112_2_gram96_run0_eq

private def box12112_2_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram96_run0 0 0 3 6 (-62523397284809) false).map Grid.toRows)
private def box12112_2_gram96_left : Option (Grid 12) := box12112_2_gram96_leftRows.map Grid.ofRows
private theorem box12112_2_gram96_left_eq : splitChild? row12112Orientation.signs box12112_2_gram96_run0 0 0 3 6 (-62523397284809) false = box12112_2_gram96_left := by decide +kernel

private def box12112_2_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram96_run0 0 0 3 6 (-62523397284809) true).map Grid.toRows)
private def box12112_2_gram96_right : Option (Grid 12) := box12112_2_gram96_rightRows.map Grid.ofRows
private theorem box12112_2_gram96_right_eq : splitChild? row12112Orientation.signs box12112_2_gram96_run0 0 0 3 6 (-62523397284809) true = box12112_2_gram96_right := by decide +kernel

private def box12112_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram96_left.bind (run row12112Orientation.signs 13 0x8296928595628632927165988296728386328296956286326532))).map Grid.toRows)
private def box12112_2_gram97_run0 : Option (Grid 12) := box12112_2_gram97_run0Rows.map Grid.ofRows
private theorem box12112_2_gram97_run0_eq : (box12112_2_gram96_left.bind (run row12112Orientation.signs 13 0x8296928595628632927165988296728386328296956286326532)) = box12112_2_gram97_run0 := by decide +kernel

private theorem box12112_2_gram97_run : box12112_2_gram96_left.bind (run row12112Orientation.signs 13 0x8296928595628632927165988296728386328296956286326532) = box12112_2_gram97_run0 :=
  box12112_2_gram97_run0_eq

def box12112_2_gram97 : Tree 12 := .close 13 0x8296928595628632927165988296728386328296956286326532
private theorem box12112_2_gram97_checked : box12112_2_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram96_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram97_run (by decide +kernel)

private def box12112_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram96_right.bind (run row12112Orientation.signs 3 0x726350636032))).map Grid.toRows)
private def box12112_2_gram98_run0 : Option (Grid 12) := box12112_2_gram98_run0Rows.map Grid.ofRows
private theorem box12112_2_gram98_run0_eq : (box12112_2_gram96_right.bind (run row12112Orientation.signs 3 0x726350636032)) = box12112_2_gram98_run0 := by decide +kernel

private theorem box12112_2_gram98_run : box12112_2_gram96_right.bind (run row12112Orientation.signs 3 0x726350636032) = box12112_2_gram98_run0 :=
  box12112_2_gram98_run0_eq

private def box12112_2_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram98_run0 0 0 2 8 (-133219048460435) false).map Grid.toRows)
private def box12112_2_gram98_left : Option (Grid 12) := box12112_2_gram98_leftRows.map Grid.ofRows
private theorem box12112_2_gram98_left_eq : splitChild? row12112Orientation.signs box12112_2_gram98_run0 0 0 2 8 (-133219048460435) false = box12112_2_gram98_left := by decide +kernel

private def box12112_2_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram98_run0 0 0 2 8 (-133219048460435) true).map Grid.toRows)
private def box12112_2_gram98_right : Option (Grid 12) := box12112_2_gram98_rightRows.map Grid.ofRows
private theorem box12112_2_gram98_right_eq : splitChild? row12112Orientation.signs box12112_2_gram98_run0 0 0 2 8 (-133219048460435) true = box12112_2_gram98_right := by decide +kernel

private def box12112_2_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram98_left.bind (run row12112Orientation.signs 6 0x829692868692863292717283))).map Grid.toRows)
private def box12112_2_gram99_run0 : Option (Grid 12) := box12112_2_gram99_run0Rows.map Grid.ofRows
private theorem box12112_2_gram99_run0_eq : (box12112_2_gram98_left.bind (run row12112Orientation.signs 6 0x829692868692863292717283)) = box12112_2_gram99_run0 := by decide +kernel

private theorem box12112_2_gram99_run : box12112_2_gram98_left.bind (run row12112Orientation.signs 6 0x829692868692863292717283) = box12112_2_gram99_run0 :=
  box12112_2_gram99_run0_eq

def box12112_2_gram99 : Tree 12 := .close 6 0x829692868692863292717283
private theorem box12112_2_gram99_checked : box12112_2_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram98_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram99_run (by decide +kernel)

private theorem box12112_2_gram100_run : box12112_2_gram98_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram98_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram98_right

private def box12112_2_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram98_right 0 0 2 3 (61670800169574) false).map Grid.toRows)
private def box12112_2_gram100_left : Option (Grid 12) := box12112_2_gram100_leftRows.map Grid.ofRows
private theorem box12112_2_gram100_left_eq : splitChild? row12112Orientation.signs box12112_2_gram98_right 0 0 2 3 (61670800169574) false = box12112_2_gram100_left := by decide +kernel

private def box12112_2_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram98_right 0 0 2 3 (61670800169574) true).map Grid.toRows)
private def box12112_2_gram100_right : Option (Grid 12) := box12112_2_gram100_rightRows.map Grid.ofRows
private theorem box12112_2_gram100_right_eq : splitChild? row12112Orientation.signs box12112_2_gram98_right 0 0 2 3 (61670800169574) true = box12112_2_gram100_right := by decide +kernel

private def box12112_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram100_left.bind (run row12112Orientation.signs 32 0x8652869065988296928692859065956395829362865290526598539895869286956380636582503286906598539895638692958265329071902153989285907395639582956271327032927172839183936286326532813260322130))).map Grid.toRows)
private def box12112_2_gram101_run0 : Option (Grid 12) := box12112_2_gram101_run0Rows.map Grid.ofRows
private theorem box12112_2_gram101_run0_eq : (box12112_2_gram100_left.bind (run row12112Orientation.signs 32 0x8652869065988296928692859065956395829362865290526598539895869286956380636582503286906598539895638692958265329071902153989285907395639582956271327032927172839183936286326532813260322130)) = box12112_2_gram101_run0 := by decide +kernel

private def box12112_2_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram101_run0.bind (run row12112Orientation.signs 14 0x86528690659882969286928590659563958293628652905265985398))).map Grid.toRows)
private def box12112_2_gram101_run32 : Option (Grid 12) := box12112_2_gram101_run32Rows.map Grid.ofRows
private theorem box12112_2_gram101_run32_eq : (box12112_2_gram101_run0.bind (run row12112Orientation.signs 14 0x86528690659882969286928590659563958293628652905265985398)) = box12112_2_gram101_run32 := by decide +kernel

private theorem box12112_2_gram101_run : box12112_2_gram100_left.bind (run row12112Orientation.signs 46 0x8652869065988296928692859065956395829362865290526598539895869286956380636582503286906598539895638692958265329071902153989285907395639582956271327032927172839183936286326532813260322130) = box12112_2_gram101_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x8652869065988296928692859065956395829362865290526598539895869286956380636582503286906598539895638692958265329071902153989285907395639582956271327032927172839183936286326532813260322130 box12112_2_gram101_run0_eq (box12112_2_gram101_run32_eq)

def box12112_2_gram101 : Tree 12 := .close 46 0x8652869065988296928692859065956395829362865290526598539895869286956380636582503286906598539895638692958265329071902153989285907395639582956271327032927172839183936286326532813260322130
private theorem box12112_2_gram101_checked : box12112_2_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram100_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram101_run (by decide +kernel)

private def box12112_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram100_right.bind (run row12112Orientation.signs 9 0x829692859563956293628632653292712130))).map Grid.toRows)
private def box12112_2_gram102_run0 : Option (Grid 12) := box12112_2_gram102_run0Rows.map Grid.ofRows
private theorem box12112_2_gram102_run0_eq : (box12112_2_gram100_right.bind (run row12112Orientation.signs 9 0x829692859563956293628632653292712130)) = box12112_2_gram102_run0 := by decide +kernel

private theorem box12112_2_gram102_run : box12112_2_gram100_right.bind (run row12112Orientation.signs 9 0x829692859563956293628632653292712130) = box12112_2_gram102_run0 :=
  box12112_2_gram102_run0_eq

def box12112_2_gram102 : Tree 12 := .close 9 0x829692859563956293628632653292712130
private theorem box12112_2_gram102_checked : box12112_2_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram100_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram102_run (by decide +kernel)

def box12112_2_gram100 : Tree 12 := .split 0 0x0 2 3 (61670800169574) box12112_2_gram101 box12112_2_gram102
private theorem box12112_2_gram100_checked : box12112_2_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram98_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram100_run box12112_2_gram100_left_eq box12112_2_gram100_right_eq box12112_2_gram101_checked box12112_2_gram102_checked

def box12112_2_gram98 : Tree 12 := .split 3 0x726350636032 2 8 (-133219048460435) box12112_2_gram99 box12112_2_gram100
private theorem box12112_2_gram98_checked : box12112_2_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram96_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram98_run box12112_2_gram98_left_eq box12112_2_gram98_right_eq box12112_2_gram99_checked box12112_2_gram100_checked

def box12112_2_gram96 : Tree 12 := .split 4 0x9271917272832130 3 6 (-62523397284809) box12112_2_gram97 box12112_2_gram98
private theorem box12112_2_gram96_checked : box12112_2_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram76_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram96_run box12112_2_gram96_left_eq box12112_2_gram96_right_eq box12112_2_gram97_checked box12112_2_gram98_checked

def box12112_2_gram76 : Tree 12 := .split 0 0x0 2 3 (46007444856263) box12112_2_gram77 box12112_2_gram96
private theorem box12112_2_gram76_checked : box12112_2_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram60_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram76_run box12112_2_gram76_left_eq box12112_2_gram76_right_eq box12112_2_gram77_checked box12112_2_gram96_checked

def box12112_2_gram60 : Tree 12 := .split 1 0x7263 2 8 (-156926711306594) box12112_2_gram61 box12112_2_gram76
theorem box12112_2_gram60_checked : box12112_2_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram59_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram60_run box12112_2_gram60_left_eq box12112_2_gram60_right_eq box12112_2_gram61_checked box12112_2_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
