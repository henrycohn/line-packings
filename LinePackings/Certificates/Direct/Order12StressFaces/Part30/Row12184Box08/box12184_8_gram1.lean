module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box08.Bounds

/-! # Gram checks for row 12184 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram0_left.bind (run row12184Orientation.signs 2 0x85a35320))).map Grid.toRows)
private def box12184_8_gram1_run0 : Option (Grid 12) := box12184_8_gram1_run0Rows.map Grid.ofRows
private theorem box12184_8_gram1_run0_eq : (box12184_8_gram0_left.bind (run row12184Orientation.signs 2 0x85a35320)) = box12184_8_gram1_run0 := by decide +kernel

private theorem box12184_8_gram1_run : box12184_8_gram0_left.bind (run row12184Orientation.signs 2 0x85a35320) = box12184_8_gram1_run0 :=
  box12184_8_gram1_run0_eq

private def box12184_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram1_run0 0 0 0 7 (116833522949415) false).map Grid.toRows)
private def box12184_8_gram1_left : Option (Grid 12) := box12184_8_gram1_leftRows.map Grid.ofRows
private theorem box12184_8_gram1_left_eq : splitChild? row12184Orientation.signs box12184_8_gram1_run0 0 0 0 7 (116833522949415) false = box12184_8_gram1_left := by decide +kernel

private def box12184_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram1_run0 0 0 0 7 (116833522949415) true).map Grid.toRows)
private def box12184_8_gram1_right : Option (Grid 12) := box12184_8_gram1_rightRows.map Grid.ofRows
private theorem box12184_8_gram1_right_eq : splitChild? row12184Orientation.signs box12184_8_gram1_run0 0 0 0 7 (116833522949415) true = box12184_8_gram1_right := by decide +kernel

private def box12184_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram1_left.bind (run row12184Orientation.signs 7 0x875085b787b587a5857087a58570))).map Grid.toRows)
private def box12184_8_gram2_run0 : Option (Grid 12) := box12184_8_gram2_run0Rows.map Grid.ofRows
private theorem box12184_8_gram2_run0_eq : (box12184_8_gram1_left.bind (run row12184Orientation.signs 7 0x875085b787b587a5857087a58570)) = box12184_8_gram2_run0 := by decide +kernel

private theorem box12184_8_gram2_run : box12184_8_gram1_left.bind (run row12184Orientation.signs 7 0x875085b787b587a5857087a58570) = box12184_8_gram2_run0 :=
  box12184_8_gram2_run0_eq

def box12184_8_gram2 : Tree 12 := .close 7 0x875085b787b587a5857087a58570
private theorem box12184_8_gram2_checked : box12184_8_gram2.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram2_run (by decide +kernel)

private theorem box12184_8_gram3_run : box12184_8_gram1_right.bind (run row12184Orientation.signs 0 0x0) = box12184_8_gram1_right :=
  run_from_zero row12184Orientation.signs 0 box12184_8_gram1_right

private def box12184_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram1_right 0 0 0 5 (73585361648590) false).map Grid.toRows)
private def box12184_8_gram3_left : Option (Grid 12) := box12184_8_gram3_leftRows.map Grid.ofRows
private theorem box12184_8_gram3_left_eq : splitChild? row12184Orientation.signs box12184_8_gram1_right 0 0 0 5 (73585361648590) false = box12184_8_gram3_left := by decide +kernel

private def box12184_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram1_right 0 0 0 5 (73585361648590) true).map Grid.toRows)
private def box12184_8_gram3_right : Option (Grid 12) := box12184_8_gram3_rightRows.map Grid.ofRows
private theorem box12184_8_gram3_right_eq : splitChild? row12184Orientation.signs box12184_8_gram1_right 0 0 0 5 (73585361648590) true = box12184_8_gram3_right := by decide +kernel

private def box12184_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram3_left.bind (run row12184Orientation.signs 3 0x307570535320))).map Grid.toRows)
private def box12184_8_gram4_run0 : Option (Grid 12) := box12184_8_gram4_run0Rows.map Grid.ofRows
private theorem box12184_8_gram4_run0_eq : (box12184_8_gram3_left.bind (run row12184Orientation.signs 3 0x307570535320)) = box12184_8_gram4_run0 := by decide +kernel

private theorem box12184_8_gram4_run : box12184_8_gram3_left.bind (run row12184Orientation.signs 3 0x307570535320) = box12184_8_gram4_run0 :=
  box12184_8_gram4_run0_eq

def box12184_8_gram4 : Tree 12 := .close 3 0x307570535320
private theorem box12184_8_gram4_checked : box12184_8_gram4.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram4_run (by decide +kernel)

private def box12184_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram3_right.bind (run row12184Orientation.signs 2 0x70535320))).map Grid.toRows)
private def box12184_8_gram5_run0 : Option (Grid 12) := box12184_8_gram5_run0Rows.map Grid.ofRows
private theorem box12184_8_gram5_run0_eq : (box12184_8_gram3_right.bind (run row12184Orientation.signs 2 0x70535320)) = box12184_8_gram5_run0 := by decide +kernel

private theorem box12184_8_gram5_run : box12184_8_gram3_right.bind (run row12184Orientation.signs 2 0x70535320) = box12184_8_gram5_run0 :=
  box12184_8_gram5_run0_eq

private def box12184_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram5_run0 0 0 0 7 (172872681348783) false).map Grid.toRows)
private def box12184_8_gram5_left : Option (Grid 12) := box12184_8_gram5_leftRows.map Grid.ofRows
private theorem box12184_8_gram5_left_eq : splitChild? row12184Orientation.signs box12184_8_gram5_run0 0 0 0 7 (172872681348783) false = box12184_8_gram5_left := by decide +kernel

private def box12184_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram5_run0 0 0 0 7 (172872681348783) true).map Grid.toRows)
private def box12184_8_gram5_right : Option (Grid 12) := box12184_8_gram5_rightRows.map Grid.ofRows
private theorem box12184_8_gram5_right_eq : splitChild? row12184Orientation.signs box12184_8_gram5_run0 0 0 0 7 (172872681348783) true = box12184_8_gram5_right := by decide +kernel

private def box12184_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram5_left.bind (run row12184Orientation.signs 5 0x53705073705353203270))).map Grid.toRows)
private def box12184_8_gram6_run0 : Option (Grid 12) := box12184_8_gram6_run0Rows.map Grid.ofRows
private theorem box12184_8_gram6_run0_eq : (box12184_8_gram5_left.bind (run row12184Orientation.signs 5 0x53705073705353203270)) = box12184_8_gram6_run0 := by decide +kernel

private theorem box12184_8_gram6_run : box12184_8_gram5_left.bind (run row12184Orientation.signs 5 0x53705073705353203270) = box12184_8_gram6_run0 :=
  box12184_8_gram6_run0_eq

def box12184_8_gram6 : Tree 12 := .close 5 0x53705073705353203270
private theorem box12184_8_gram6_checked : box12184_8_gram6.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram6_run (by decide +kernel)

private def box12184_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram5_right.bind (run row12184Orientation.signs 5 0x21305320327051707230))).map Grid.toRows)
private def box12184_8_gram7_run0 : Option (Grid 12) := box12184_8_gram7_run0Rows.map Grid.ofRows
private theorem box12184_8_gram7_run0_eq : (box12184_8_gram5_right.bind (run row12184Orientation.signs 5 0x21305320327051707230)) = box12184_8_gram7_run0 := by decide +kernel

private theorem box12184_8_gram7_run : box12184_8_gram5_right.bind (run row12184Orientation.signs 5 0x21305320327051707230) = box12184_8_gram7_run0 :=
  box12184_8_gram7_run0_eq

private def box12184_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram7_run0 0 0 0 5 (94128640999045) false).map Grid.toRows)
private def box12184_8_gram7_left : Option (Grid 12) := box12184_8_gram7_leftRows.map Grid.ofRows
private theorem box12184_8_gram7_left_eq : splitChild? row12184Orientation.signs box12184_8_gram7_run0 0 0 0 5 (94128640999045) false = box12184_8_gram7_left := by decide +kernel

private def box12184_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram7_run0 0 0 0 5 (94128640999045) true).map Grid.toRows)
private def box12184_8_gram7_right : Option (Grid 12) := box12184_8_gram7_rightRows.map Grid.ofRows
private theorem box12184_8_gram7_right_eq : splitChild? row12184Orientation.signs box12184_8_gram7_run0 0 0 0 5 (94128640999045) true = box12184_8_gram7_right := by decide +kernel

private def box12184_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram7_left.bind (run row12184Orientation.signs 4 0x1053537053205120))).map Grid.toRows)
private def box12184_8_gram8_run0 : Option (Grid 12) := box12184_8_gram8_run0Rows.map Grid.ofRows
private theorem box12184_8_gram8_run0_eq : (box12184_8_gram7_left.bind (run row12184Orientation.signs 4 0x1053537053205120)) = box12184_8_gram8_run0 := by decide +kernel

private theorem box12184_8_gram8_run : box12184_8_gram7_left.bind (run row12184Orientation.signs 4 0x1053537053205120) = box12184_8_gram8_run0 :=
  box12184_8_gram8_run0_eq

def box12184_8_gram8 : Tree 12 := .close 4 0x1053537053205120
private theorem box12184_8_gram8_checked : box12184_8_gram8.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram8_run (by decide +kernel)

private def box12184_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram7_right.bind (run row12184Orientation.signs 5 0x30757053537053203250))).map Grid.toRows)
private def box12184_8_gram9_run0 : Option (Grid 12) := box12184_8_gram9_run0Rows.map Grid.ofRows
private theorem box12184_8_gram9_run0_eq : (box12184_8_gram7_right.bind (run row12184Orientation.signs 5 0x30757053537053203250)) = box12184_8_gram9_run0 := by decide +kernel

private theorem box12184_8_gram9_run : box12184_8_gram7_right.bind (run row12184Orientation.signs 5 0x30757053537053203250) = box12184_8_gram9_run0 :=
  box12184_8_gram9_run0_eq

def box12184_8_gram9 : Tree 12 := .close 5 0x30757053537053203250
private theorem box12184_8_gram9_checked : box12184_8_gram9.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box12184_8_gram9_run (by decide +kernel)

def box12184_8_gram7 : Tree 12 := .split 5 0x21305320327051707230 0 5 (94128640999045) box12184_8_gram8 box12184_8_gram9
private theorem box12184_8_gram7_checked : box12184_8_gram7.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram7_run box12184_8_gram7_left_eq box12184_8_gram7_right_eq box12184_8_gram8_checked box12184_8_gram9_checked

def box12184_8_gram5 : Tree 12 := .split 2 0x70535320 0 7 (172872681348783) box12184_8_gram6 box12184_8_gram7
private theorem box12184_8_gram5_checked : box12184_8_gram5.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram5_run box12184_8_gram5_left_eq box12184_8_gram5_right_eq box12184_8_gram6_checked box12184_8_gram7_checked

def box12184_8_gram3 : Tree 12 := .split 0 0x0 0 5 (73585361648590) box12184_8_gram4 box12184_8_gram5
private theorem box12184_8_gram3_checked : box12184_8_gram3.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram3_run box12184_8_gram3_left_eq box12184_8_gram3_right_eq box12184_8_gram4_checked box12184_8_gram5_checked

def box12184_8_gram1 : Tree 12 := .split 2 0x85a35320 0 7 (116833522949415) box12184_8_gram2 box12184_8_gram3
theorem box12184_8_gram1_checked : box12184_8_gram1.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12184_8_gram1_run box12184_8_gram1_left_eq box12184_8_gram1_right_eq box12184_8_gram2_checked box12184_8_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
