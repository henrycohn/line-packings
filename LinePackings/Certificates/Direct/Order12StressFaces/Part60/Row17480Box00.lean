module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17480 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17480_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17480Pattern row17480Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box17480_0_start : Option (Grid 12) := box17480_0_startRows.map Grid.ofRows
private theorem box17480_0_start_eq : (some (angleStart row17480Pattern row17480Cuts (203787883138514, 205265626766245))) = box17480_0_start := by decide +kernel

private def box17480_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_0_start.bind (run row17480Orientation.signs 6 0x51b884b5a5b4b574b5a7b287))).map Grid.toRows)
private def box17480_0_gram0_run0 : Option (Grid 12) := box17480_0_gram0_run0Rows.map Grid.ofRows
private theorem box17480_0_gram0_run0_eq : (box17480_0_start.bind (run row17480Orientation.signs 6 0x51b884b5a5b4b574b5a7b287)) = box17480_0_gram0_run0 := by decide +kernel

private theorem box17480_0_gram0_run : box17480_0_start.bind (run row17480Orientation.signs 6 0x51b884b5a5b4b574b5a7b287) = box17480_0_gram0_run0 :=
  box17480_0_gram0_run0_eq

private def box17480_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_0_gram0_run0 0 0 2 4 (102099521458283) false).map Grid.toRows)
private def box17480_0_gram0_left : Option (Grid 12) := box17480_0_gram0_leftRows.map Grid.ofRows
private theorem box17480_0_gram0_left_eq : splitChild? row17480Orientation.signs box17480_0_gram0_run0 0 0 2 4 (102099521458283) false = box17480_0_gram0_left := by decide +kernel

private def box17480_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_0_gram0_run0 0 0 2 4 (102099521458283) true).map Grid.toRows)
private def box17480_0_gram0_right : Option (Grid 12) := box17480_0_gram0_rightRows.map Grid.ofRows
private theorem box17480_0_gram0_right_eq : splitChild? row17480Orientation.signs box17480_0_gram0_run0 0 0 2 4 (102099521458283) true = box17480_0_gram0_right := by decide +kernel

private def box17480_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_0_gram0_left.bind (run row17480Orientation.signs 6 0x21303210b685a68586422130))).map Grid.toRows)
private def box17480_0_gram1_run0 : Option (Grid 12) := box17480_0_gram1_run0Rows.map Grid.ofRows
private theorem box17480_0_gram1_run0_eq : (box17480_0_gram0_left.bind (run row17480Orientation.signs 6 0x21303210b685a68586422130)) = box17480_0_gram1_run0 := by decide +kernel

private theorem box17480_0_gram1_run : box17480_0_gram0_left.bind (run row17480Orientation.signs 6 0x21303210b685a68586422130) = box17480_0_gram1_run0 :=
  box17480_0_gram1_run0_eq

private def box17480_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_0_gram1_run0 0 0 2 4 (60291803038884) false).map Grid.toRows)
private def box17480_0_gram1_left : Option (Grid 12) := box17480_0_gram1_leftRows.map Grid.ofRows
private theorem box17480_0_gram1_left_eq : splitChild? row17480Orientation.signs box17480_0_gram1_run0 0 0 2 4 (60291803038884) false = box17480_0_gram1_left := by decide +kernel

private def box17480_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_0_gram1_run0 0 0 2 4 (60291803038884) true).map Grid.toRows)
private def box17480_0_gram1_right : Option (Grid 12) := box17480_0_gram1_rightRows.map Grid.ofRows
private theorem box17480_0_gram1_right_eq : splitChild? row17480Orientation.signs box17480_0_gram1_run0 0 0 2 4 (60291803038884) true = box17480_0_gram1_right := by decide +kernel

private def box17480_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_0_gram1_left.bind (run row17480Orientation.signs 12 0x827676858675876587b476b482b4b274b254b67284527642))).map Grid.toRows)
private def box17480_0_gram2_run0 : Option (Grid 12) := box17480_0_gram2_run0Rows.map Grid.ofRows
private theorem box17480_0_gram2_run0_eq : (box17480_0_gram1_left.bind (run row17480Orientation.signs 12 0x827676858675876587b476b482b4b274b254b67284527642)) = box17480_0_gram2_run0 := by decide +kernel

private theorem box17480_0_gram2_run : box17480_0_gram1_left.bind (run row17480Orientation.signs 12 0x827676858675876587b476b482b4b274b254b67284527642) = box17480_0_gram2_run0 :=
  box17480_0_gram2_run0_eq

def box17480_0_gram2 : Tree 12 := .close 12 0x827676858675876587b476b482b4b274b254b67284527642
private theorem box17480_0_gram2_checked : box17480_0_gram2.checkToFrom row17480Orientation.signs (fun _ => false) box17480_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box17480_0_gram2_run (by decide +kernel)

private def box17480_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_0_gram1_right.bind (run row17480Orientation.signs 23 0xb0a7a096a075a674b054a043b072704260425042b2814031432121303210507640767064b254b154215464527642))).map Grid.toRows)
private def box17480_0_gram3_run0 : Option (Grid 12) := box17480_0_gram3_run0Rows.map Grid.ofRows
private theorem box17480_0_gram3_run0_eq : (box17480_0_gram1_right.bind (run row17480Orientation.signs 23 0xb0a7a096a075a674b054a043b072704260425042b2814031432121303210507640767064b254b154215464527642)) = box17480_0_gram3_run0 := by decide +kernel

private theorem box17480_0_gram3_run : box17480_0_gram1_right.bind (run row17480Orientation.signs 23 0xb0a7a096a075a674b054a043b072704260425042b2814031432121303210507640767064b254b154215464527642) = box17480_0_gram3_run0 :=
  box17480_0_gram3_run0_eq

def box17480_0_gram3 : Tree 12 := .close 23 0xb0a7a096a075a674b054a043b072704260425042b2814031432121303210507640767064b254b154215464527642
private theorem box17480_0_gram3_checked : box17480_0_gram3.checkToFrom row17480Orientation.signs (fun _ => false) box17480_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box17480_0_gram3_run (by decide +kernel)

def box17480_0_gram1 : Tree 12 := .split 6 0x21303210b685a68586422130 2 4 (60291803038884) box17480_0_gram2 box17480_0_gram3
private theorem box17480_0_gram1_checked : box17480_0_gram1.checkToFrom row17480Orientation.signs (fun _ => false) box17480_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box17480_0_gram1_run box17480_0_gram1_left_eq box17480_0_gram1_right_eq box17480_0_gram2_checked box17480_0_gram3_checked

private def box17480_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_0_gram0_right.bind (run row17480Orientation.signs 2 0x31202154))).map Grid.toRows)
private def box17480_0_gram4_run0 : Option (Grid 12) := box17480_0_gram4_run0Rows.map Grid.ofRows
private theorem box17480_0_gram4_run0_eq : (box17480_0_gram0_right.bind (run row17480Orientation.signs 2 0x31202154)) = box17480_0_gram4_run0 := by decide +kernel

private theorem box17480_0_gram4_run : box17480_0_gram0_right.bind (run row17480Orientation.signs 2 0x31202154) = box17480_0_gram4_run0 :=
  box17480_0_gram4_run0_eq

def box17480_0_gram4 : Tree 12 := .close 2 0x31202154
private theorem box17480_0_gram4_checked : box17480_0_gram4.checkToFrom row17480Orientation.signs (fun _ => false) box17480_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box17480_0_gram4_run (by decide +kernel)

def box17480_0_gram0 : Tree 12 := .split 6 0x51b884b5a5b4b574b5a7b287 2 4 (102099521458283) box17480_0_gram1 box17480_0_gram4
private theorem box17480_0_gram0_checked : box17480_0_gram0.checkToFrom row17480Orientation.signs (fun _ => false) box17480_0_start = true :=
  Tree.checkToFrom_split_eq box17480_0_gram0_run box17480_0_gram0_left_eq box17480_0_gram0_right_eq box17480_0_gram1_checked box17480_0_gram4_checked

def box17480_0 : CoherenceTree 12 := .box box17480_0_gram0

theorem box17480_0_checked : box17480_0.withAngles row17480Pattern row17480Orientation.signs row17480Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17480Pattern) (s := row17480Orientation.signs) (cuts := row17480Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box17480_0_gram0)
    box17480_0_start_eq box17480_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
