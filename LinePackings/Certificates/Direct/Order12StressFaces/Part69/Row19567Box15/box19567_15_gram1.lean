module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box15.Bounds

/-! # Gram checks for row 19567 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19567_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram0_left.bind (run row19567Orientation.signs 1 0x43a9))).map Grid.toRows)
private def box19567_15_gram1_run0 : Option (Grid 12) := box19567_15_gram1_run0Rows.map Grid.ofRows
private theorem box19567_15_gram1_run0_eq : (box19567_15_gram0_left.bind (run row19567Orientation.signs 1 0x43a9)) = box19567_15_gram1_run0 := by decide +kernel

private theorem box19567_15_gram1_run : box19567_15_gram0_left.bind (run row19567Orientation.signs 1 0x43a9) = box19567_15_gram1_run0 :=
  box19567_15_gram1_run0_eq

private def box19567_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram1_run0 0 0 3 4 (100799661547660) false).map Grid.toRows)
private def box19567_15_gram1_left : Option (Grid 12) := box19567_15_gram1_leftRows.map Grid.ofRows
private theorem box19567_15_gram1_left_eq : splitChild? row19567Orientation.signs box19567_15_gram1_run0 0 0 3 4 (100799661547660) false = box19567_15_gram1_left := by decide +kernel

private def box19567_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram1_run0 0 0 3 4 (100799661547660) true).map Grid.toRows)
private def box19567_15_gram1_right : Option (Grid 12) := box19567_15_gram1_rightRows.map Grid.ofRows
private theorem box19567_15_gram1_right_eq : splitChild? row19567Orientation.signs box19567_15_gram1_run0 0 0 3 4 (100799661547660) true = box19567_15_gram1_right := by decide +kernel

private def box19567_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram1_left.bind (run row19567Orientation.signs 8 0x92433210215350212130321053616394))).map Grid.toRows)
private def box19567_15_gram2_run0 : Option (Grid 12) := box19567_15_gram2_run0Rows.map Grid.ofRows
private theorem box19567_15_gram2_run0_eq : (box19567_15_gram1_left.bind (run row19567Orientation.signs 8 0x92433210215350212130321053616394)) = box19567_15_gram2_run0 := by decide +kernel

private theorem box19567_15_gram2_run : box19567_15_gram1_left.bind (run row19567Orientation.signs 8 0x92433210215350212130321053616394) = box19567_15_gram2_run0 :=
  box19567_15_gram2_run0_eq

private def box19567_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram2_run0 0 0 3 9 (74831993377561) false).map Grid.toRows)
private def box19567_15_gram2_left : Option (Grid 12) := box19567_15_gram2_leftRows.map Grid.ofRows
private theorem box19567_15_gram2_left_eq : splitChild? row19567Orientation.signs box19567_15_gram2_run0 0 0 3 9 (74831993377561) false = box19567_15_gram2_left := by decide +kernel

private def box19567_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram2_run0 0 0 3 9 (74831993377561) true).map Grid.toRows)
private def box19567_15_gram2_right : Option (Grid 12) := box19567_15_gram2_rightRows.map Grid.ofRows
private theorem box19567_15_gram2_right_eq : splitChild? row19567Orientation.signs box19567_15_gram2_run0 0 0 3 9 (74831993377561) true = box19567_15_gram2_right := by decide +kernel

private def box19567_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram2_left.bind (run row19567Orientation.signs 6 0x659395639562953265329531))).map Grid.toRows)
private def box19567_15_gram3_run0 : Option (Grid 12) := box19567_15_gram3_run0Rows.map Grid.ofRows
private theorem box19567_15_gram3_run0_eq : (box19567_15_gram2_left.bind (run row19567Orientation.signs 6 0x659395639562953265329531)) = box19567_15_gram3_run0 := by decide +kernel

private theorem box19567_15_gram3_run : box19567_15_gram2_left.bind (run row19567Orientation.signs 6 0x659395639562953265329531) = box19567_15_gram3_run0 :=
  box19567_15_gram3_run0_eq

def box19567_15_gram3 : Tree 12 := .close 6 0x659395639562953265329531
private theorem box19567_15_gram3_checked : box19567_15_gram3.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box19567_15_gram3_run (by decide +kernel)

private def box19567_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram2_right.bind (run row19567Orientation.signs 7 0x5496956292433210215365322130))).map Grid.toRows)
private def box19567_15_gram4_run0 : Option (Grid 12) := box19567_15_gram4_run0Rows.map Grid.ofRows
private theorem box19567_15_gram4_run0_eq : (box19567_15_gram2_right.bind (run row19567Orientation.signs 7 0x5496956292433210215365322130)) = box19567_15_gram4_run0 := by decide +kernel

private theorem box19567_15_gram4_run : box19567_15_gram2_right.bind (run row19567Orientation.signs 7 0x5496956292433210215365322130) = box19567_15_gram4_run0 :=
  box19567_15_gram4_run0_eq

private def box19567_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram4_run0 0 0 3 4 (67276772562276) false).map Grid.toRows)
private def box19567_15_gram4_left : Option (Grid 12) := box19567_15_gram4_leftRows.map Grid.ofRows
private theorem box19567_15_gram4_left_eq : splitChild? row19567Orientation.signs box19567_15_gram4_run0 0 0 3 4 (67276772562276) false = box19567_15_gram4_left := by decide +kernel

private def box19567_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram4_run0 0 0 3 4 (67276772562276) true).map Grid.toRows)
private def box19567_15_gram4_right : Option (Grid 12) := box19567_15_gram4_rightRows.map Grid.ofRows
private theorem box19567_15_gram4_right_eq : splitChild? row19567Orientation.signs box19567_15_gram4_run0 0 0 3 4 (67276772562276) true = box19567_15_gram4_right := by decide +kernel

private def box19567_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram4_left.bind (run row19567Orientation.signs 13 0x61535362536132404296926595a46394a5649243653240515431))).map Grid.toRows)
private def box19567_15_gram5_run0 : Option (Grid 12) := box19567_15_gram5_run0Rows.map Grid.ofRows
private theorem box19567_15_gram5_run0_eq : (box19567_15_gram4_left.bind (run row19567Orientation.signs 13 0x61535362536132404296926595a46394a5649243653240515431)) = box19567_15_gram5_run0 := by decide +kernel

private theorem box19567_15_gram5_run : box19567_15_gram4_left.bind (run row19567Orientation.signs 13 0x61535362536132404296926595a46394a5649243653240515431) = box19567_15_gram5_run0 :=
  box19567_15_gram5_run0_eq

def box19567_15_gram5 : Tree 12 := .close 13 0x61535362536132404296926595a46394a5649243653240515431
private theorem box19567_15_gram5_checked : box19567_15_gram5.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box19567_15_gram5_run (by decide +kernel)

private def box19567_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram4_right.bind (run row19567Orientation.signs 7 0x5362321021535362324063944031))).map Grid.toRows)
private def box19567_15_gram6_run0 : Option (Grid 12) := box19567_15_gram6_run0Rows.map Grid.ofRows
private theorem box19567_15_gram6_run0_eq : (box19567_15_gram4_right.bind (run row19567Orientation.signs 7 0x5362321021535362324063944031)) = box19567_15_gram6_run0 := by decide +kernel

private theorem box19567_15_gram6_run : box19567_15_gram4_right.bind (run row19567Orientation.signs 7 0x5362321021535362324063944031) = box19567_15_gram6_run0 :=
  box19567_15_gram6_run0_eq

def box19567_15_gram6 : Tree 12 := .close 7 0x5362321021535362324063944031
private theorem box19567_15_gram6_checked : box19567_15_gram6.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box19567_15_gram6_run (by decide +kernel)

def box19567_15_gram4 : Tree 12 := .split 7 0x5496956292433210215365322130 3 4 (67276772562276) box19567_15_gram5 box19567_15_gram6
private theorem box19567_15_gram4_checked : box19567_15_gram4.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box19567_15_gram4_run box19567_15_gram4_left_eq box19567_15_gram4_right_eq box19567_15_gram5_checked box19567_15_gram6_checked

def box19567_15_gram2 : Tree 12 := .split 8 0x92433210215350212130321053616394 3 9 (74831993377561) box19567_15_gram3 box19567_15_gram4
private theorem box19567_15_gram2_checked : box19567_15_gram2.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box19567_15_gram2_run box19567_15_gram2_left_eq box19567_15_gram2_right_eq box19567_15_gram3_checked box19567_15_gram4_checked

private def box19567_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram1_right.bind (run row19567Orientation.signs 11 0x43212130321032a9a29692a3a26363a9a39463949341))).map Grid.toRows)
private def box19567_15_gram7_run0 : Option (Grid 12) := box19567_15_gram7_run0Rows.map Grid.ofRows
private theorem box19567_15_gram7_run0_eq : (box19567_15_gram1_right.bind (run row19567Orientation.signs 11 0x43212130321032a9a29692a3a26363a9a39463949341)) = box19567_15_gram7_run0 := by decide +kernel

private theorem box19567_15_gram7_run : box19567_15_gram1_right.bind (run row19567Orientation.signs 11 0x43212130321032a9a29692a3a26363a9a39463949341) = box19567_15_gram7_run0 :=
  box19567_15_gram7_run0_eq

def box19567_15_gram7 : Tree 12 := .close 11 0x43212130321032a9a29692a3a26363a9a39463949341
private theorem box19567_15_gram7_checked : box19567_15_gram7.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box19567_15_gram7_run (by decide +kernel)

def box19567_15_gram1 : Tree 12 := .split 1 0x43a9 3 4 (100799661547660) box19567_15_gram2 box19567_15_gram7
theorem box19567_15_gram1_checked : box19567_15_gram1.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box19567_15_gram1_run box19567_15_gram1_left_eq box19567_15_gram1_right_eq box19567_15_gram2_checked box19567_15_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
