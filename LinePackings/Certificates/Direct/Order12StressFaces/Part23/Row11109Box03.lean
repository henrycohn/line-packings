module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11109 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11109_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11109Pattern row11109Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11109_3_start : Option (Grid 12) := box11109_3_startRows.map Grid.ofRows
private theorem box11109_3_start_eq : (some (angleStart row11109Pattern row11109Cuts (204896190859312, 205265626766245))) = box11109_3_start := by decide +kernel

private theorem box11109_3_gram0_run : box11109_3_start.bind (run row11109Orientation.signs 0 0x0) = box11109_3_start :=
  run_from_zero row11109Orientation.signs 0 box11109_3_start

private def box11109_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_3_start 0 0 4 5 (111046945961443) false).map Grid.toRows)
private def box11109_3_gram0_left : Option (Grid 12) := box11109_3_gram0_leftRows.map Grid.ofRows
private theorem box11109_3_gram0_left_eq : splitChild? row11109Orientation.signs box11109_3_start 0 0 4 5 (111046945961443) false = box11109_3_gram0_left := by decide +kernel

private def box11109_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_3_start 0 0 4 5 (111046945961443) true).map Grid.toRows)
private def box11109_3_gram0_right : Option (Grid 12) := box11109_3_gram0_rightRows.map Grid.ofRows
private theorem box11109_3_gram0_right_eq : splitChild? row11109Orientation.signs box11109_3_start 0 0 4 5 (111046945961443) true = box11109_3_gram0_right := by decide +kernel

private theorem box11109_3_gram1_run : box11109_3_gram0_left.bind (run row11109Orientation.signs 0 0x0) = box11109_3_gram0_left :=
  run_from_zero row11109Orientation.signs 0 box11109_3_gram0_left

private def box11109_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_3_gram0_left 0 0 5 9 (-111046945961444) false).map Grid.toRows)
private def box11109_3_gram1_left : Option (Grid 12) := box11109_3_gram1_leftRows.map Grid.ofRows
private theorem box11109_3_gram1_left_eq : splitChild? row11109Orientation.signs box11109_3_gram0_left 0 0 5 9 (-111046945961444) false = box11109_3_gram1_left := by decide +kernel

private def box11109_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_3_gram0_left 0 0 5 9 (-111046945961444) true).map Grid.toRows)
private def box11109_3_gram1_right : Option (Grid 12) := box11109_3_gram1_rightRows.map Grid.ofRows
private theorem box11109_3_gram1_right_eq : splitChild? row11109Orientation.signs box11109_3_gram0_left 0 0 5 9 (-111046945961444) true = box11109_3_gram1_right := by decide +kernel

private def box11109_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_3_gram1_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5))).map Grid.toRows)
private def box11109_3_gram2_run0 : Option (Grid 12) := box11109_3_gram2_run0Rows.map Grid.ofRows
private theorem box11109_3_gram2_run0_eq : (box11109_3_gram1_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5)) = box11109_3_gram2_run0 := by decide +kernel

private theorem box11109_3_gram2_run : box11109_3_gram1_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5) = box11109_3_gram2_run0 :=
  box11109_3_gram2_run0_eq

def box11109_3_gram2 : Tree 12 := .close 5 0x85b995b898b595b898b5
private theorem box11109_3_gram2_checked : box11109_3_gram2.checkToFrom row11109Orientation.signs (fun _ => false) box11109_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box11109_3_gram2_run (by decide +kernel)

private theorem box11109_3_gram3_run : box11109_3_gram1_right.bind (run row11109Orientation.signs 0 0x0) = box11109_3_gram1_right :=
  run_from_zero row11109Orientation.signs 0 box11109_3_gram1_right

private def box11109_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_3_gram1_right 0 0 5 9 (-63937605559043) false).map Grid.toRows)
private def box11109_3_gram3_left : Option (Grid 12) := box11109_3_gram3_leftRows.map Grid.ofRows
private theorem box11109_3_gram3_left_eq : splitChild? row11109Orientation.signs box11109_3_gram1_right 0 0 5 9 (-63937605559043) false = box11109_3_gram3_left := by decide +kernel

private def box11109_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_3_gram1_right 0 0 5 9 (-63937605559043) true).map Grid.toRows)
private def box11109_3_gram3_right : Option (Grid 12) := box11109_3_gram3_rightRows.map Grid.ofRows
private theorem box11109_3_gram3_right_eq : splitChild? row11109Orientation.signs box11109_3_gram1_right 0 0 5 9 (-63937605559043) true = box11109_3_gram3_right := by decide +kernel

private def box11109_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_3_gram3_left.bind (run row11109Orientation.signs 1 0x98b5))).map Grid.toRows)
private def box11109_3_gram4_run0 : Option (Grid 12) := box11109_3_gram4_run0Rows.map Grid.ofRows
private theorem box11109_3_gram4_run0_eq : (box11109_3_gram3_left.bind (run row11109Orientation.signs 1 0x98b5)) = box11109_3_gram4_run0 := by decide +kernel

private theorem box11109_3_gram4_run : box11109_3_gram3_left.bind (run row11109Orientation.signs 1 0x98b5) = box11109_3_gram4_run0 :=
  box11109_3_gram4_run0_eq

private def box11109_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_3_gram4_run0 0 0 4 5 (63937605559042) false).map Grid.toRows)
private def box11109_3_gram4_left : Option (Grid 12) := box11109_3_gram4_leftRows.map Grid.ofRows
private theorem box11109_3_gram4_left_eq : splitChild? row11109Orientation.signs box11109_3_gram4_run0 0 0 4 5 (63937605559042) false = box11109_3_gram4_left := by decide +kernel

private def box11109_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_3_gram4_run0 0 0 4 5 (63937605559042) true).map Grid.toRows)
private def box11109_3_gram4_right : Option (Grid 12) := box11109_3_gram4_rightRows.map Grid.ofRows
private theorem box11109_3_gram4_right_eq : splitChild? row11109Orientation.signs box11109_3_gram4_run0 0 0 4 5 (63937605559042) true = box11109_3_gram4_right := by decide +kernel

private def box11109_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_3_gram4_left.bind (run row11109Orientation.signs 7 0x98a5a8757598879575a975966594))).map Grid.toRows)
private def box11109_3_gram5_run0 : Option (Grid 12) := box11109_3_gram5_run0Rows.map Grid.ofRows
private theorem box11109_3_gram5_run0_eq : (box11109_3_gram4_left.bind (run row11109Orientation.signs 7 0x98a5a8757598879575a975966594)) = box11109_3_gram5_run0 := by decide +kernel

private theorem box11109_3_gram5_run : box11109_3_gram4_left.bind (run row11109Orientation.signs 7 0x98a5a8757598879575a975966594) = box11109_3_gram5_run0 :=
  box11109_3_gram5_run0_eq

def box11109_3_gram5 : Tree 12 := .close 7 0x98a5a8757598879575a975966594
private theorem box11109_3_gram5_checked : box11109_3_gram5.checkToFrom row11109Orientation.signs (fun _ => false) box11109_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box11109_3_gram5_run (by decide +kernel)

private def box11109_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_3_gram4_right.bind (run row11109Orientation.signs 31 0xa98798a5a8908790978070a9a0987098a097908490829052a0425042403143107098928440829052504290414021214084a54082a85292a884a5a2548452))).map Grid.toRows)
private def box11109_3_gram6_run0 : Option (Grid 12) := box11109_3_gram6_run0Rows.map Grid.ofRows
private theorem box11109_3_gram6_run0_eq : (box11109_3_gram4_right.bind (run row11109Orientation.signs 31 0xa98798a5a8908790978070a9a0987098a097908490829052a0425042403143107098928440829052504290414021214084a54082a85292a884a5a2548452)) = box11109_3_gram6_run0 := by decide +kernel

private theorem box11109_3_gram6_run : box11109_3_gram4_right.bind (run row11109Orientation.signs 31 0xa98798a5a8908790978070a9a0987098a097908490829052a0425042403143107098928440829052504290414021214084a54082a85292a884a5a2548452) = box11109_3_gram6_run0 :=
  box11109_3_gram6_run0_eq

def box11109_3_gram6 : Tree 12 := .close 31 0xa98798a5a8908790978070a9a0987098a097908490829052a0425042403143107098928440829052504290414021214084a54082a85292a884a5a2548452
private theorem box11109_3_gram6_checked : box11109_3_gram6.checkToFrom row11109Orientation.signs (fun _ => false) box11109_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box11109_3_gram6_run (by decide +kernel)

def box11109_3_gram4 : Tree 12 := .split 1 0x98b5 4 5 (63937605559042) box11109_3_gram5 box11109_3_gram6
private theorem box11109_3_gram4_checked : box11109_3_gram4.checkToFrom row11109Orientation.signs (fun _ => false) box11109_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box11109_3_gram4_run box11109_3_gram4_left_eq box11109_3_gram4_right_eq box11109_3_gram5_checked box11109_3_gram6_checked

private def box11109_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_3_gram3_right.bind (run row11109Orientation.signs 9 0x85b995a898a5a895a985a875879575a998b5))).map Grid.toRows)
private def box11109_3_gram7_run0 : Option (Grid 12) := box11109_3_gram7_run0Rows.map Grid.ofRows
private theorem box11109_3_gram7_run0_eq : (box11109_3_gram3_right.bind (run row11109Orientation.signs 9 0x85b995a898a5a895a985a875879575a998b5)) = box11109_3_gram7_run0 := by decide +kernel

private theorem box11109_3_gram7_run : box11109_3_gram3_right.bind (run row11109Orientation.signs 9 0x85b995a898a5a895a985a875879575a998b5) = box11109_3_gram7_run0 :=
  box11109_3_gram7_run0_eq

def box11109_3_gram7 : Tree 12 := .close 9 0x85b995a898a5a895a985a875879575a998b5
private theorem box11109_3_gram7_checked : box11109_3_gram7.checkToFrom row11109Orientation.signs (fun _ => false) box11109_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box11109_3_gram7_run (by decide +kernel)

def box11109_3_gram3 : Tree 12 := .split 0 0x0 5 9 (-63937605559043) box11109_3_gram4 box11109_3_gram7
private theorem box11109_3_gram3_checked : box11109_3_gram3.checkToFrom row11109Orientation.signs (fun _ => false) box11109_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11109_3_gram3_run box11109_3_gram3_left_eq box11109_3_gram3_right_eq box11109_3_gram4_checked box11109_3_gram7_checked

def box11109_3_gram1 : Tree 12 := .split 0 0x0 5 9 (-111046945961444) box11109_3_gram2 box11109_3_gram3
private theorem box11109_3_gram1_checked : box11109_3_gram1.checkToFrom row11109Orientation.signs (fun _ => false) box11109_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11109_3_gram1_run box11109_3_gram1_left_eq box11109_3_gram1_right_eq box11109_3_gram2_checked box11109_3_gram3_checked

private def box11109_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_3_gram0_right.bind (run row11109Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11109_3_gram8_run0 : Option (Grid 12) := box11109_3_gram8_run0Rows.map Grid.ofRows
private theorem box11109_3_gram8_run0_eq : (box11109_3_gram0_right.bind (run row11109Orientation.signs 1 0x42a5)) = box11109_3_gram8_run0 := by decide +kernel

private theorem box11109_3_gram8_run : box11109_3_gram0_right.bind (run row11109Orientation.signs 1 0x42a5) = box11109_3_gram8_run0 :=
  box11109_3_gram8_run0_eq

def box11109_3_gram8 : Tree 12 := .close 1 0x42a5
private theorem box11109_3_gram8_checked : box11109_3_gram8.checkToFrom row11109Orientation.signs (fun _ => false) box11109_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box11109_3_gram8_run (by decide +kernel)

def box11109_3_gram0 : Tree 12 := .split 0 0x0 4 5 (111046945961443) box11109_3_gram1 box11109_3_gram8
private theorem box11109_3_gram0_checked : box11109_3_gram0.checkToFrom row11109Orientation.signs (fun _ => false) box11109_3_start = true :=
  Tree.checkToFrom_split_eq box11109_3_gram0_run box11109_3_gram0_left_eq box11109_3_gram0_right_eq box11109_3_gram1_checked box11109_3_gram8_checked

def box11109_3 : CoherenceTree 12 := .box box11109_3_gram0

theorem box11109_3_checked : box11109_3.withAngles row11109Pattern row11109Orientation.signs row11109Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11109Pattern) (s := row11109Orientation.signs) (cuts := row11109Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11109_3_gram0)
    box11109_3_start_eq box11109_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
