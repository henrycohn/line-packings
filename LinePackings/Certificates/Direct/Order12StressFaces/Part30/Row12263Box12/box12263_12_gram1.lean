module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box12.Bounds

/-! # Gram checks for row 12263 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12263_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram0_left.bind (run row12263Orientation.signs 19 0x3280829692712130328082969271213032808296927121303280829692712130328082966398))).map Grid.toRows)
private def box12263_12_gram1_run0 : Option (Grid 12) := box12263_12_gram1_run0Rows.map Grid.ofRows
private theorem box12263_12_gram1_run0_eq : (box12263_12_gram0_left.bind (run row12263Orientation.signs 19 0x3280829692712130328082969271213032808296927121303280829692712130328082966398)) = box12263_12_gram1_run0 := by decide +kernel

private theorem box12263_12_gram1_run : box12263_12_gram0_left.bind (run row12263Orientation.signs 19 0x3280829692712130328082969271213032808296927121303280829692712130328082966398) = box12263_12_gram1_run0 :=
  box12263_12_gram1_run0_eq

private def box12263_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram1_run0 0 0 8 11 (-117589355706549) false).map Grid.toRows)
private def box12263_12_gram1_left : Option (Grid 12) := box12263_12_gram1_leftRows.map Grid.ofRows
private theorem box12263_12_gram1_left_eq : splitChild? row12263Orientation.signs box12263_12_gram1_run0 0 0 8 11 (-117589355706549) false = box12263_12_gram1_left := by decide +kernel

private def box12263_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram1_run0 0 0 8 11 (-117589355706549) true).map Grid.toRows)
private def box12263_12_gram1_right : Option (Grid 12) := box12263_12_gram1_rightRows.map Grid.ofRows
private theorem box12263_12_gram1_right_eq : splitChild? row12263Orientation.signs box12263_12_gram1_run0 0 0 8 11 (-117589355706549) true = box12263_12_gram1_right := by decide +kernel

private def box12263_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram1_left.bind (run row12263Orientation.signs 18 0x803232b68296b285b362b85292713280213063b772b68296b285b3a2927172ba82b5b285))).map Grid.toRows)
private def box12263_12_gram2_run0 : Option (Grid 12) := box12263_12_gram2_run0Rows.map Grid.ofRows
private theorem box12263_12_gram2_run0_eq : (box12263_12_gram1_left.bind (run row12263Orientation.signs 18 0x803232b68296b285b362b85292713280213063b772b68296b285b3a2927172ba82b5b285)) = box12263_12_gram2_run0 := by decide +kernel

private theorem box12263_12_gram2_run : box12263_12_gram1_left.bind (run row12263Orientation.signs 18 0x803232b68296b285b362b85292713280213063b772b68296b285b3a2927172ba82b5b285) = box12263_12_gram2_run0 :=
  box12263_12_gram2_run0_eq

def box12263_12_gram2 : Tree 12 := .close 18 0x803232b68296b285b362b85292713280213063b772b68296b285b3a2927172ba82b5b285
private theorem box12263_12_gram2_checked : box12263_12_gram2.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box12263_12_gram2_run (by decide +kernel)

private def box12263_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram1_right.bind (run row12263Orientation.signs 32 0x829672839271328021308296728392713280213082967283927132802130829672839271328021308296728392713280213082967283927132802130829692713280213082969271328021308296927132802130829692713280213087b68296328086b7829692712130))).map Grid.toRows)
private def box12263_12_gram3_run0 : Option (Grid 12) := box12263_12_gram3_run0Rows.map Grid.ofRows
private theorem box12263_12_gram3_run0_eq : (box12263_12_gram1_right.bind (run row12263Orientation.signs 32 0x829672839271328021308296728392713280213082967283927132802130829672839271328021308296728392713280213082967283927132802130829692713280213082969271328021308296927132802130829692713280213087b68296328086b7829692712130)) = box12263_12_gram3_run0 := by decide +kernel

private def box12263_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram3_run0.bind (run row12263Orientation.signs 21 0x829672839271328021308296728392713280213082967283927132802130829672839271328021308296))).map Grid.toRows)
private def box12263_12_gram3_run32 : Option (Grid 12) := box12263_12_gram3_run32Rows.map Grid.ofRows
private theorem box12263_12_gram3_run32_eq : (box12263_12_gram3_run0.bind (run row12263Orientation.signs 21 0x829672839271328021308296728392713280213082967283927132802130829672839271328021308296)) = box12263_12_gram3_run32 := by decide +kernel

private theorem box12263_12_gram3_run : box12263_12_gram1_right.bind (run row12263Orientation.signs 53 0x829672839271328021308296728392713280213082967283927132802130829672839271328021308296728392713280213082967283927132802130829692713280213082969271328021308296927132802130829692713280213087b68296328086b7829692712130) = box12263_12_gram3_run32 :=
  run_from_eq row12263Orientation.signs 32 21 0x829672839271328021308296728392713280213082967283927132802130829672839271328021308296728392713280213082967283927132802130829692713280213082969271328021308296927132802130829692713280213087b68296328086b7829692712130 box12263_12_gram3_run0_eq (box12263_12_gram3_run32_eq)

private def box12263_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram3_run32 0 0 8 11 (-72088758595504) false).map Grid.toRows)
private def box12263_12_gram3_left : Option (Grid 12) := box12263_12_gram3_leftRows.map Grid.ofRows
private theorem box12263_12_gram3_left_eq : splitChild? row12263Orientation.signs box12263_12_gram3_run32 0 0 8 11 (-72088758595504) false = box12263_12_gram3_left := by decide +kernel

private def box12263_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram3_run32 0 0 8 11 (-72088758595504) true).map Grid.toRows)
private def box12263_12_gram3_right : Option (Grid 12) := box12263_12_gram3_rightRows.map Grid.ofRows
private theorem box12263_12_gram3_right_eq : splitChild? row12263Orientation.signs box12263_12_gram3_run32 0 0 8 11 (-72088758595504) true = box12263_12_gram3_right := by decide +kernel

private def box12263_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram3_left.bind (run row12263Orientation.signs 7 0xb29882b6b985b285958292712130))).map Grid.toRows)
private def box12263_12_gram4_run0 : Option (Grid 12) := box12263_12_gram4_run0Rows.map Grid.ofRows
private theorem box12263_12_gram4_run0_eq : (box12263_12_gram3_left.bind (run row12263Orientation.signs 7 0xb29882b6b985b285958292712130)) = box12263_12_gram4_run0 := by decide +kernel

private theorem box12263_12_gram4_run : box12263_12_gram3_left.bind (run row12263Orientation.signs 7 0xb29882b6b985b285958292712130) = box12263_12_gram4_run0 :=
  box12263_12_gram4_run0_eq

def box12263_12_gram4 : Tree 12 := .close 7 0xb29882b6b985b285958292712130
private theorem box12263_12_gram4_checked : box12263_12_gram4.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box12263_12_gram4_run (by decide +kernel)

private def box12263_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram3_right.bind (run row12263Orientation.signs 4 0xb896b986b9859582))).map Grid.toRows)
private def box12263_12_gram5_run0 : Option (Grid 12) := box12263_12_gram5_run0Rows.map Grid.ofRows
private theorem box12263_12_gram5_run0_eq : (box12263_12_gram3_right.bind (run row12263Orientation.signs 4 0xb896b986b9859582)) = box12263_12_gram5_run0 := by decide +kernel

private theorem box12263_12_gram5_run : box12263_12_gram3_right.bind (run row12263Orientation.signs 4 0xb896b986b9859582) = box12263_12_gram5_run0 :=
  box12263_12_gram5_run0_eq

def box12263_12_gram5 : Tree 12 := .close 4 0xb896b986b9859582
private theorem box12263_12_gram5_checked : box12263_12_gram5.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box12263_12_gram5_run (by decide +kernel)

def box12263_12_gram3 : Tree 12 := .split 53 0x829672839271328021308296728392713280213082967283927132802130829672839271328021308296728392713280213082967283927132802130829692713280213082969271328021308296927132802130829692713280213087b68296328086b7829692712130 8 11 (-72088758595504) box12263_12_gram4 box12263_12_gram5
private theorem box12263_12_gram3_checked : box12263_12_gram3.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box12263_12_gram3_run box12263_12_gram3_left_eq box12263_12_gram3_right_eq box12263_12_gram4_checked box12263_12_gram5_checked

def box12263_12_gram1 : Tree 12 := .split 19 0x3280829692712130328082969271213032808296927121303280829692712130328082966398 8 11 (-117589355706549) box12263_12_gram2 box12263_12_gram3
theorem box12263_12_gram1_checked : box12263_12_gram1.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12263_12_gram1_run box12263_12_gram1_left_eq box12263_12_gram1_right_eq box12263_12_gram2_checked box12263_12_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
