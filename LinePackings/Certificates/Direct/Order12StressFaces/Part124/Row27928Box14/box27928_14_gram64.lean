module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.Bounds

/-! # Gram checks for row 27928 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_14_gram64_run : box27928_14_gram0_right.bind (run row27928Orientation.signs 0 0x0) = box27928_14_gram0_right :=
  run_from_zero row27928Orientation.signs 0 box27928_14_gram0_right

private def box27928_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram0_right 0 0 1 6 (75324775451479) false).map Grid.toRows)
private def box27928_14_gram64_left : Option (Grid 12) := box27928_14_gram64_leftRows.map Grid.ofRows
private theorem box27928_14_gram64_left_eq : splitChild? row27928Orientation.signs box27928_14_gram0_right 0 0 1 6 (75324775451479) false = box27928_14_gram64_left := by decide +kernel

private def box27928_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram0_right 0 0 1 6 (75324775451479) true).map Grid.toRows)
private def box27928_14_gram64_right : Option (Grid 12) := box27928_14_gram64_rightRows.map Grid.ofRows
private theorem box27928_14_gram64_right_eq : splitChild? row27928Orientation.signs box27928_14_gram0_right 0 0 1 6 (75324775451479) true = box27928_14_gram64_right := by decide +kernel

private def box27928_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram64_left.bind (run row27928Orientation.signs 1 0x6031))).map Grid.toRows)
private def box27928_14_gram65_run0 : Option (Grid 12) := box27928_14_gram65_run0Rows.map Grid.ofRows
private theorem box27928_14_gram65_run0_eq : (box27928_14_gram64_left.bind (run row27928Orientation.signs 1 0x6031)) = box27928_14_gram65_run0 := by decide +kernel

private theorem box27928_14_gram65_run : box27928_14_gram64_left.bind (run row27928Orientation.signs 1 0x6031) = box27928_14_gram65_run0 :=
  box27928_14_gram65_run0_eq

private def box27928_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram65_run0 0 0 1 9 (157431861912468) false).map Grid.toRows)
private def box27928_14_gram65_left : Option (Grid 12) := box27928_14_gram65_leftRows.map Grid.ofRows
private theorem box27928_14_gram65_left_eq : splitChild? row27928Orientation.signs box27928_14_gram65_run0 0 0 1 9 (157431861912468) false = box27928_14_gram65_left := by decide +kernel

private def box27928_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram65_run0 0 0 1 9 (157431861912468) true).map Grid.toRows)
private def box27928_14_gram65_right : Option (Grid 12) := box27928_14_gram65_rightRows.map Grid.ofRows
private theorem box27928_14_gram65_right_eq : splitChild? row27928Orientation.signs box27928_14_gram65_run0 0 0 1 9 (157431861912468) true = box27928_14_gram65_right := by decide +kernel

private def box27928_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram65_left.bind (run row27928Orientation.signs 1 0x9031))).map Grid.toRows)
private def box27928_14_gram66_run0 : Option (Grid 12) := box27928_14_gram66_run0Rows.map Grid.ofRows
private theorem box27928_14_gram66_run0_eq : (box27928_14_gram65_left.bind (run row27928Orientation.signs 1 0x9031)) = box27928_14_gram66_run0 := by decide +kernel

private theorem box27928_14_gram66_run : box27928_14_gram65_left.bind (run row27928Orientation.signs 1 0x9031) = box27928_14_gram66_run0 :=
  box27928_14_gram66_run0_eq

private def box27928_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram66_run0 0 0 1 6 (52051568855094) false).map Grid.toRows)
private def box27928_14_gram66_left : Option (Grid 12) := box27928_14_gram66_leftRows.map Grid.ofRows
private theorem box27928_14_gram66_left_eq : splitChild? row27928Orientation.signs box27928_14_gram66_run0 0 0 1 6 (52051568855094) false = box27928_14_gram66_left := by decide +kernel

private def box27928_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram66_run0 0 0 1 6 (52051568855094) true).map Grid.toRows)
private def box27928_14_gram66_right : Option (Grid 12) := box27928_14_gram66_rightRows.map Grid.ofRows
private theorem box27928_14_gram66_right_eq : splitChild? row27928Orientation.signs box27928_14_gram66_run0 0 0 1 6 (52051568855094) true = box27928_14_gram66_right := by decide +kernel

private def box27928_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram66_left.bind (run row27928Orientation.signs 3 0x329121902160))).map Grid.toRows)
private def box27928_14_gram67_run0 : Option (Grid 12) := box27928_14_gram67_run0Rows.map Grid.ofRows
private theorem box27928_14_gram67_run0_eq : (box27928_14_gram66_left.bind (run row27928Orientation.signs 3 0x329121902160)) = box27928_14_gram67_run0 := by decide +kernel

private theorem box27928_14_gram67_run : box27928_14_gram66_left.bind (run row27928Orientation.signs 3 0x329121902160) = box27928_14_gram67_run0 :=
  box27928_14_gram67_run0_eq

private def box27928_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram67_run0 0 0 1 9 (136646138065502) false).map Grid.toRows)
private def box27928_14_gram67_left : Option (Grid 12) := box27928_14_gram67_leftRows.map Grid.ofRows
private theorem box27928_14_gram67_left_eq : splitChild? row27928Orientation.signs box27928_14_gram67_run0 0 0 1 9 (136646138065502) false = box27928_14_gram67_left := by decide +kernel

private def box27928_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram67_run0 0 0 1 9 (136646138065502) true).map Grid.toRows)
private def box27928_14_gram67_right : Option (Grid 12) := box27928_14_gram67_rightRows.map Grid.ofRows
private theorem box27928_14_gram67_right_eq : splitChild? row27928Orientation.signs box27928_14_gram67_run0 0 0 1 9 (136646138065502) true = box27928_14_gram67_right := by decide +kernel

private def box27928_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram67_left.bind (run row27928Orientation.signs 21 0x329121303210329121303210329121303210329121303291213032103291219081939261823190312190))).map Grid.toRows)
private def box27928_14_gram68_run0 : Option (Grid 12) := box27928_14_gram68_run0Rows.map Grid.ofRows
private theorem box27928_14_gram68_run0_eq : (box27928_14_gram67_left.bind (run row27928Orientation.signs 21 0x329121303210329121303210329121303210329121303291213032103291219081939261823190312190)) = box27928_14_gram68_run0 := by decide +kernel

private theorem box27928_14_gram68_run : box27928_14_gram67_left.bind (run row27928Orientation.signs 21 0x329121303210329121303210329121303210329121303291213032103291219081939261823190312190) = box27928_14_gram68_run0 :=
  box27928_14_gram68_run0_eq

private def box27928_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram68_run0 0 0 1 6 (40414965556902) false).map Grid.toRows)
private def box27928_14_gram68_left : Option (Grid 12) := box27928_14_gram68_leftRows.map Grid.ofRows
private theorem box27928_14_gram68_left_eq : splitChild? row27928Orientation.signs box27928_14_gram68_run0 0 0 1 6 (40414965556902) false = box27928_14_gram68_left := by decide +kernel

private def box27928_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram68_run0 0 0 1 6 (40414965556902) true).map Grid.toRows)
private def box27928_14_gram68_right : Option (Grid 12) := box27928_14_gram68_rightRows.map Grid.ofRows
private theorem box27928_14_gram68_right_eq : splitChild? row27928Orientation.signs box27928_14_gram68_run0 0 0 1 6 (40414965556902) true = box27928_14_gram68_right := by decide +kernel

private def box27928_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram68_left.bind (run row27928Orientation.signs 13 0x31203298219882a6a89686938691639182919261635121303210))).map Grid.toRows)
private def box27928_14_gram69_run0 : Option (Grid 12) := box27928_14_gram69_run0Rows.map Grid.ofRows
private theorem box27928_14_gram69_run0_eq : (box27928_14_gram68_left.bind (run row27928Orientation.signs 13 0x31203298219882a6a89686938691639182919261635121303210)) = box27928_14_gram69_run0 := by decide +kernel

private theorem box27928_14_gram69_run : box27928_14_gram68_left.bind (run row27928Orientation.signs 13 0x31203298219882a6a89686938691639182919261635121303210) = box27928_14_gram69_run0 :=
  box27928_14_gram69_run0_eq

def box27928_14_gram69 : Tree 12 := .close 13 0x31203298219882a6a89686938691639182919261635121303210
private theorem box27928_14_gram69_checked : box27928_14_gram69.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram69_run (by decide +kernel)

private def box27928_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram68_right.bind (run row27928Orientation.signs 3 0x219332102196))).map Grid.toRows)
private def box27928_14_gram70_run0 : Option (Grid 12) := box27928_14_gram70_run0Rows.map Grid.ofRows
private theorem box27928_14_gram70_run0_eq : (box27928_14_gram68_right.bind (run row27928Orientation.signs 3 0x219332102196)) = box27928_14_gram70_run0 := by decide +kernel

private theorem box27928_14_gram70_run : box27928_14_gram68_right.bind (run row27928Orientation.signs 3 0x219332102196) = box27928_14_gram70_run0 :=
  box27928_14_gram70_run0_eq

def box27928_14_gram70 : Tree 12 := .close 3 0x219332102196
private theorem box27928_14_gram70_checked : box27928_14_gram70.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram70_run (by decide +kernel)

def box27928_14_gram68 : Tree 12 := .split 21 0x329121303210329121303210329121303210329121303291213032103291219081939261823190312190 1 6 (40414965556902) box27928_14_gram69 box27928_14_gram70
private theorem box27928_14_gram68_checked : box27928_14_gram68.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram67_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram68_run box27928_14_gram68_left_eq box27928_14_gram68_right_eq box27928_14_gram69_checked box27928_14_gram70_checked

private def box27928_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram67_right.bind (run row27928Orientation.signs 4 0x3120219632912190))).map Grid.toRows)
private def box27928_14_gram71_run0 : Option (Grid 12) := box27928_14_gram71_run0Rows.map Grid.ofRows
private theorem box27928_14_gram71_run0_eq : (box27928_14_gram67_right.bind (run row27928Orientation.signs 4 0x3120219632912190)) = box27928_14_gram71_run0 := by decide +kernel

private theorem box27928_14_gram71_run : box27928_14_gram67_right.bind (run row27928Orientation.signs 4 0x3120219632912190) = box27928_14_gram71_run0 :=
  box27928_14_gram71_run0_eq

def box27928_14_gram71 : Tree 12 := .close 4 0x3120219632912190
private theorem box27928_14_gram71_checked : box27928_14_gram71.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram71_run (by decide +kernel)

def box27928_14_gram67 : Tree 12 := .split 3 0x329121902160 1 9 (136646138065502) box27928_14_gram68 box27928_14_gram71
private theorem box27928_14_gram67_checked : box27928_14_gram67.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram67_run box27928_14_gram67_left_eq box27928_14_gram67_right_eq box27928_14_gram68_checked box27928_14_gram71_checked

private def box27928_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram66_right.bind (run row27928Orientation.signs 6 0x913232912190213032102196))).map Grid.toRows)
private def box27928_14_gram72_run0 : Option (Grid 12) := box27928_14_gram72_run0Rows.map Grid.ofRows
private theorem box27928_14_gram72_run0_eq : (box27928_14_gram66_right.bind (run row27928Orientation.signs 6 0x913232912190213032102196)) = box27928_14_gram72_run0 := by decide +kernel

private theorem box27928_14_gram72_run : box27928_14_gram66_right.bind (run row27928Orientation.signs 6 0x913232912190213032102196) = box27928_14_gram72_run0 :=
  box27928_14_gram72_run0_eq

def box27928_14_gram72 : Tree 12 := .close 6 0x913232912190213032102196
private theorem box27928_14_gram72_checked : box27928_14_gram72.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram72_run (by decide +kernel)

def box27928_14_gram66 : Tree 12 := .split 1 0x9031 1 6 (52051568855094) box27928_14_gram67 box27928_14_gram72
private theorem box27928_14_gram66_checked : box27928_14_gram66.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram66_run box27928_14_gram66_left_eq box27928_14_gram66_right_eq box27928_14_gram67_checked box27928_14_gram72_checked

private def box27928_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram65_right.bind (run row27928Orientation.signs 8 0x6031602121306120321061a92196a193))).map Grid.toRows)
private def box27928_14_gram73_run0 : Option (Grid 12) := box27928_14_gram73_run0Rows.map Grid.ofRows
private theorem box27928_14_gram73_run0_eq : (box27928_14_gram65_right.bind (run row27928Orientation.signs 8 0x6031602121306120321061a92196a193)) = box27928_14_gram73_run0 := by decide +kernel

private theorem box27928_14_gram73_run : box27928_14_gram65_right.bind (run row27928Orientation.signs 8 0x6031602121306120321061a92196a193) = box27928_14_gram73_run0 :=
  box27928_14_gram73_run0_eq

def box27928_14_gram73 : Tree 12 := .close 8 0x6031602121306120321061a92196a193
private theorem box27928_14_gram73_checked : box27928_14_gram73.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram73_run (by decide +kernel)

def box27928_14_gram65 : Tree 12 := .split 1 0x6031 1 9 (157431861912468) box27928_14_gram66 box27928_14_gram73
private theorem box27928_14_gram65_checked : box27928_14_gram65.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram64_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram65_run box27928_14_gram65_left_eq box27928_14_gram65_right_eq box27928_14_gram66_checked box27928_14_gram73_checked

private def box27928_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram64_right.bind (run row27928Orientation.signs 2 0x31202196))).map Grid.toRows)
private def box27928_14_gram74_run0 : Option (Grid 12) := box27928_14_gram74_run0Rows.map Grid.ofRows
private theorem box27928_14_gram74_run0_eq : (box27928_14_gram64_right.bind (run row27928Orientation.signs 2 0x31202196)) = box27928_14_gram74_run0 := by decide +kernel

private theorem box27928_14_gram74_run : box27928_14_gram64_right.bind (run row27928Orientation.signs 2 0x31202196) = box27928_14_gram74_run0 :=
  box27928_14_gram74_run0_eq

def box27928_14_gram74 : Tree 12 := .close 2 0x31202196
private theorem box27928_14_gram74_checked : box27928_14_gram74.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram74_run (by decide +kernel)

def box27928_14_gram64 : Tree 12 := .split 0 0x0 1 6 (75324775451479) box27928_14_gram65 box27928_14_gram74
theorem box27928_14_gram64_checked : box27928_14_gram64.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27928_14_gram64_run box27928_14_gram64_left_eq box27928_14_gram64_right_eq box27928_14_gram65_checked box27928_14_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
