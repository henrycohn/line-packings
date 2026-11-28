module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18175 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18175_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18175Pattern row18175Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box18175_2_start : Option (Grid 12) := box18175_2_startRows.map Grid.ofRows
private theorem box18175_2_start_eq : (some (angleStart row18175Pattern row18175Cuts (204526754952379, 204896190859312))) = box18175_2_start := by decide +kernel

private def box18175_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_2_start.bind (run row18175Orientation.signs 26 0x2153a15221303210215321303210215321303210215332102153423154302130321021535021423021303210215387b121303210))).map Grid.toRows)
private def box18175_2_gram0_run0 : Option (Grid 12) := box18175_2_gram0_run0Rows.map Grid.ofRows
private theorem box18175_2_gram0_run0_eq : (box18175_2_start.bind (run row18175Orientation.signs 26 0x2153a15221303210215321303210215321303210215332102153423154302130321021535021423021303210215387b121303210)) = box18175_2_gram0_run0 := by decide +kernel

private theorem box18175_2_gram0_run : box18175_2_start.bind (run row18175Orientation.signs 26 0x2153a15221303210215321303210215321303210215332102153423154302130321021535021423021303210215387b121303210) = box18175_2_gram0_run0 :=
  box18175_2_gram0_run0_eq

private def box18175_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_2_gram0_run0 0 0 1 10 (126494649676577) false).map Grid.toRows)
private def box18175_2_gram0_left : Option (Grid 12) := box18175_2_gram0_leftRows.map Grid.ofRows
private theorem box18175_2_gram0_left_eq : splitChild? row18175Orientation.signs box18175_2_gram0_run0 0 0 1 10 (126494649676577) false = box18175_2_gram0_left := by decide +kernel

private def box18175_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_2_gram0_run0 0 0 1 10 (126494649676577) true).map Grid.toRows)
private def box18175_2_gram0_right : Option (Grid 12) := box18175_2_gram0_rightRows.map Grid.ofRows
private theorem box18175_2_gram0_right_eq : splitChild? row18175Orientation.signs box18175_2_gram0_run0 0 0 1 10 (126494649676577) true = box18175_2_gram0_right := by decide +kernel

private def box18175_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_2_gram0_left.bind (run row18175Orientation.signs 22 0x32baa3b7b3a7a2b5b2a3ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210))).map Grid.toRows)
private def box18175_2_gram1_run0 : Option (Grid 12) := box18175_2_gram1_run0Rows.map Grid.ofRows
private theorem box18175_2_gram1_run0_eq : (box18175_2_gram0_left.bind (run row18175Orientation.signs 22 0x32baa3b7b3a7a2b5b2a3ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210)) = box18175_2_gram1_run0 := by decide +kernel

private theorem box18175_2_gram1_run : box18175_2_gram0_left.bind (run row18175Orientation.signs 22 0x32baa3b7b3a7a2b5b2a3ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210) = box18175_2_gram1_run0 :=
  box18175_2_gram1_run0_eq

def box18175_2_gram1 : Tree 12 := .close 22 0x32baa3b7b3a7a2b5b2a3ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210
private theorem box18175_2_gram1_checked : box18175_2_gram1.checkToFrom row18175Orientation.signs (fun _ => false) box18175_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box18175_2_gram1_run (by decide +kernel)

private def box18175_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_2_gram0_right.bind (run row18175Orientation.signs 9 0x54104210321021536052ba71502121303210))).map Grid.toRows)
private def box18175_2_gram2_run0 : Option (Grid 12) := box18175_2_gram2_run0Rows.map Grid.ofRows
private theorem box18175_2_gram2_run0_eq : (box18175_2_gram0_right.bind (run row18175Orientation.signs 9 0x54104210321021536052ba71502121303210)) = box18175_2_gram2_run0 := by decide +kernel

private theorem box18175_2_gram2_run : box18175_2_gram0_right.bind (run row18175Orientation.signs 9 0x54104210321021536052ba71502121303210) = box18175_2_gram2_run0 :=
  box18175_2_gram2_run0_eq

private def box18175_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_2_gram2_run0 0 0 3 10 (-69125422202011) false).map Grid.toRows)
private def box18175_2_gram2_left : Option (Grid 12) := box18175_2_gram2_leftRows.map Grid.ofRows
private theorem box18175_2_gram2_left_eq : splitChild? row18175Orientation.signs box18175_2_gram2_run0 0 0 3 10 (-69125422202011) false = box18175_2_gram2_left := by decide +kernel

private def box18175_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_2_gram2_run0 0 0 3 10 (-69125422202011) true).map Grid.toRows)
private def box18175_2_gram2_right : Option (Grid 12) := box18175_2_gram2_rightRows.map Grid.ofRows
private theorem box18175_2_gram2_right_eq : splitChild? row18175Orientation.signs box18175_2_gram2_run0 0 0 3 10 (-69125422202011) true = box18175_2_gram2_right := by decide +kernel

private def box18175_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_2_gram2_left.bind (run row18175Orientation.signs 18 0x321032ba21b8a3b7b3a7a2b5b1a5b2a3ba73b352ba32a341b231823183b7b3a7b1a5a132))).map Grid.toRows)
private def box18175_2_gram3_run0 : Option (Grid 12) := box18175_2_gram3_run0Rows.map Grid.ofRows
private theorem box18175_2_gram3_run0_eq : (box18175_2_gram2_left.bind (run row18175Orientation.signs 18 0x321032ba21b8a3b7b3a7a2b5b1a5b2a3ba73b352ba32a341b231823183b7b3a7b1a5a132)) = box18175_2_gram3_run0 := by decide +kernel

private theorem box18175_2_gram3_run : box18175_2_gram2_left.bind (run row18175Orientation.signs 18 0x321032ba21b8a3b7b3a7a2b5b1a5b2a3ba73b352ba32a341b231823183b7b3a7b1a5a132) = box18175_2_gram3_run0 :=
  box18175_2_gram3_run0_eq

def box18175_2_gram3 : Tree 12 := .close 18 0x321032ba21b8a3b7b3a7a2b5b1a5b2a3ba73b352ba32a341b231823183b7b3a7b1a5a132
private theorem box18175_2_gram3_checked : box18175_2_gram3.checkToFrom row18175Orientation.signs (fun _ => false) box18175_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box18175_2_gram3_run (by decide +kernel)

private def box18175_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_2_gram2_right.bind (run row18175Orientation.signs 1 0x92a3))).map Grid.toRows)
private def box18175_2_gram4_run0 : Option (Grid 12) := box18175_2_gram4_run0Rows.map Grid.ofRows
private theorem box18175_2_gram4_run0_eq : (box18175_2_gram2_right.bind (run row18175Orientation.signs 1 0x92a3)) = box18175_2_gram4_run0 := by decide +kernel

private theorem box18175_2_gram4_run : box18175_2_gram2_right.bind (run row18175Orientation.signs 1 0x92a3) = box18175_2_gram4_run0 :=
  box18175_2_gram4_run0_eq

private def box18175_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_2_gram4_run0 0 0 1 10 (165695420267944) false).map Grid.toRows)
private def box18175_2_gram4_left : Option (Grid 12) := box18175_2_gram4_leftRows.map Grid.ofRows
private theorem box18175_2_gram4_left_eq : splitChild? row18175Orientation.signs box18175_2_gram4_run0 0 0 1 10 (165695420267944) false = box18175_2_gram4_left := by decide +kernel

private def box18175_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_2_gram4_run0 0 0 1 10 (165695420267944) true).map Grid.toRows)
private def box18175_2_gram4_right : Option (Grid 12) := box18175_2_gram4_rightRows.map Grid.ofRows
private theorem box18175_2_gram4_right_eq : splitChild? row18175Orientation.signs box18175_2_gram4_run0 0 0 1 10 (165695420267944) true = box18175_2_gram4_right := by decide +kernel

private def box18175_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_2_gram4_left.bind (run row18175Orientation.signs 7 0x92a6a69287b192a6b1a5a051ba21))).map Grid.toRows)
private def box18175_2_gram5_run0 : Option (Grid 12) := box18175_2_gram5_run0Rows.map Grid.ofRows
private theorem box18175_2_gram5_run0_eq : (box18175_2_gram4_left.bind (run row18175Orientation.signs 7 0x92a6a69287b192a6b1a5a051ba21)) = box18175_2_gram5_run0 := by decide +kernel

private theorem box18175_2_gram5_run : box18175_2_gram4_left.bind (run row18175Orientation.signs 7 0x92a6a69287b192a6b1a5a051ba21) = box18175_2_gram5_run0 :=
  box18175_2_gram5_run0_eq

private def box18175_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_2_gram5_run0 0 0 3 10 (-42439476062949) false).map Grid.toRows)
private def box18175_2_gram5_left : Option (Grid 12) := box18175_2_gram5_leftRows.map Grid.ofRows
private theorem box18175_2_gram5_left_eq : splitChild? row18175Orientation.signs box18175_2_gram5_run0 0 0 3 10 (-42439476062949) false = box18175_2_gram5_left := by decide +kernel

private def box18175_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_2_gram5_run0 0 0 3 10 (-42439476062949) true).map Grid.toRows)
private def box18175_2_gram5_right : Option (Grid 12) := box18175_2_gram5_rightRows.map Grid.ofRows
private theorem box18175_2_gram5_right_eq : splitChild? row18175Orientation.signs box18175_2_gram5_run0 0 0 3 10 (-42439476062949) true = box18175_2_gram5_right := by decide +kernel

private def box18175_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_2_gram5_left.bind (run row18175Orientation.signs 11 0x2187829672b5b2a37593987172a0b3a797a395a370a3))).map Grid.toRows)
private def box18175_2_gram6_run0 : Option (Grid 12) := box18175_2_gram6_run0Rows.map Grid.ofRows
private theorem box18175_2_gram6_run0_eq : (box18175_2_gram5_left.bind (run row18175Orientation.signs 11 0x2187829672b5b2a37593987172a0b3a797a395a370a3)) = box18175_2_gram6_run0 := by decide +kernel

private theorem box18175_2_gram6_run : box18175_2_gram5_left.bind (run row18175Orientation.signs 11 0x2187829672b5b2a37593987172a0b3a797a395a370a3) = box18175_2_gram6_run0 :=
  box18175_2_gram6_run0_eq

def box18175_2_gram6 : Tree 12 := .close 11 0x2187829672b5b2a37593987172a0b3a797a395a370a3
private theorem box18175_2_gram6_checked : box18175_2_gram6.checkToFrom row18175Orientation.signs (fun _ => false) box18175_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box18175_2_gram6_run (by decide +kernel)

private def box18175_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_2_gram5_right.bind (run row18175Orientation.signs 18 0xa286a894a693a87363a2a692839298628271639063a98296905495a392a372a390a3a253))).map Grid.toRows)
private def box18175_2_gram7_run0 : Option (Grid 12) := box18175_2_gram7_run0Rows.map Grid.ofRows
private theorem box18175_2_gram7_run0_eq : (box18175_2_gram5_right.bind (run row18175Orientation.signs 18 0xa286a894a693a87363a2a692839298628271639063a98296905495a392a372a390a3a253)) = box18175_2_gram7_run0 := by decide +kernel

private theorem box18175_2_gram7_run : box18175_2_gram5_right.bind (run row18175Orientation.signs 18 0xa286a894a693a87363a2a692839298628271639063a98296905495a392a372a390a3a253) = box18175_2_gram7_run0 :=
  box18175_2_gram7_run0_eq

def box18175_2_gram7 : Tree 12 := .close 18 0xa286a894a693a87363a2a692839298628271639063a98296905495a392a372a390a3a253
private theorem box18175_2_gram7_checked : box18175_2_gram7.checkToFrom row18175Orientation.signs (fun _ => false) box18175_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box18175_2_gram7_run (by decide +kernel)

def box18175_2_gram5 : Tree 12 := .split 7 0x92a6a69287b192a6b1a5a051ba21 3 10 (-42439476062949) box18175_2_gram6 box18175_2_gram7
private theorem box18175_2_gram5_checked : box18175_2_gram5.checkToFrom row18175Orientation.signs (fun _ => false) box18175_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box18175_2_gram5_run box18175_2_gram5_left_eq box18175_2_gram5_right_eq box18175_2_gram6_checked box18175_2_gram7_checked

private def box18175_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_2_gram4_right.bind (run row18175Orientation.signs 30 0x2140429664a0a692609292a69253a692953292a69253a692953292a6905495a392a3a253a692a341904192a692a391a390a3a043a451a351a041a431))).map Grid.toRows)
private def box18175_2_gram8_run0 : Option (Grid 12) := box18175_2_gram8_run0Rows.map Grid.ofRows
private theorem box18175_2_gram8_run0_eq : (box18175_2_gram4_right.bind (run row18175Orientation.signs 30 0x2140429664a0a692609292a69253a692953292a69253a692953292a6905495a392a3a253a692a341904192a692a391a390a3a043a451a351a041a431)) = box18175_2_gram8_run0 := by decide +kernel

private theorem box18175_2_gram8_run : box18175_2_gram4_right.bind (run row18175Orientation.signs 30 0x2140429664a0a692609292a69253a692953292a69253a692953292a6905495a392a3a253a692a341904192a692a391a390a3a043a451a351a041a431) = box18175_2_gram8_run0 :=
  box18175_2_gram8_run0_eq

def box18175_2_gram8 : Tree 12 := .close 30 0x2140429664a0a692609292a69253a692953292a69253a692953292a6905495a392a3a253a692a341904192a692a391a390a3a043a451a351a041a431
private theorem box18175_2_gram8_checked : box18175_2_gram8.checkToFrom row18175Orientation.signs (fun _ => false) box18175_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box18175_2_gram8_run (by decide +kernel)

def box18175_2_gram4 : Tree 12 := .split 1 0x92a3 1 10 (165695420267944) box18175_2_gram5 box18175_2_gram8
private theorem box18175_2_gram4_checked : box18175_2_gram4.checkToFrom row18175Orientation.signs (fun _ => false) box18175_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box18175_2_gram4_run box18175_2_gram4_left_eq box18175_2_gram4_right_eq box18175_2_gram5_checked box18175_2_gram8_checked

def box18175_2_gram2 : Tree 12 := .split 9 0x54104210321021536052ba71502121303210 3 10 (-69125422202011) box18175_2_gram3 box18175_2_gram4
private theorem box18175_2_gram2_checked : box18175_2_gram2.checkToFrom row18175Orientation.signs (fun _ => false) box18175_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box18175_2_gram2_run box18175_2_gram2_left_eq box18175_2_gram2_right_eq box18175_2_gram3_checked box18175_2_gram4_checked

def box18175_2_gram0 : Tree 12 := .split 26 0x2153a15221303210215321303210215321303210215332102153423154302130321021535021423021303210215387b121303210 1 10 (126494649676577) box18175_2_gram1 box18175_2_gram2
private theorem box18175_2_gram0_checked : box18175_2_gram0.checkToFrom row18175Orientation.signs (fun _ => false) box18175_2_start = true :=
  Tree.checkToFrom_split_eq box18175_2_gram0_run box18175_2_gram0_left_eq box18175_2_gram0_right_eq box18175_2_gram1_checked box18175_2_gram2_checked

def box18175_2 : CoherenceTree 12 := .box box18175_2_gram0

theorem box18175_2_checked : box18175_2.withAngles row18175Pattern row18175Orientation.signs row18175Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18175Pattern) (s := row18175Orientation.signs) (cuts := row18175Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box18175_2_gram0)
    box18175_2_start_eq box18175_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
